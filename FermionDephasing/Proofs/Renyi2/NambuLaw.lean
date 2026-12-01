import FermionDephasing.Proofs.Renyi2.NambuEstimates
import FermionDephasing.Proofs.Renyi2.FiniteExterior

/-! Finite auxiliary-field laws. The gap survives averaging, while the
squared exterior of the averaged matrix is bounded by the averaged exterior. -/

noncomputable section
open Matrix Renyi2 Renyi2.Slater
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace FermionDephasing.Proofs.Renyi2.Nambu

variable {V : ℕ} {Ω : Type*} [Fintype Ω]

def meanGram (law : Ω → ℝ) (field : Ω → Fin V → ℝ) (ψ : Config V → ℂ) :=
  ∑ s, law s • inverseGram (field s) ψ

def meanExterior (dist : Mode V → Mode V → ℕ) (R : ℕ) (law : Ω → ℝ)
    (field : Ω → Fin V → ℝ) (ψ : Config V → ℂ) :=
  ∑ s, law s * tailNorm dist R (filteredCovariance (field s) ψ)^2

theorem meanGram_support (law : Ω → ℝ) (field : Ω → Fin V → ℝ) (ψ : Config V → ℂ)
    (hp : IsPureGaussian ψ) :
    covariance ψ * meanGram law field ψ = meanGram law field ψ ∧
      meanGram law field ψ * covariance ψ = meanGram law field ψ := by
  have hr (s : Ω) : inverseGram (field s) ψ * covariance ψ = inverseGram (field s) ψ := by
    simpa only [conjTranspose_mul,(covariance_psd ψ).isHermitian.eq,(inverseGram_psd _ _).isHermitian.eq]
      using congrArg Matrix.conjTranspose (inverseGram_support (field s) ψ hp)
  simp only [meanGram,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    inverseGram_support _ _ hp,hr,and_self]

theorem meanGram_bounds (H : ℝ) (law : Ω → ℝ) (field : Ω → Fin V → ℝ) (ψ : Config V → ℂ)
    (hn : mass ψ = 1) (hp : IsPureGaussian ψ) (hb : ∀ s i, |field s i| ≤ H)
    (hw : ∀ s, 0 ≤ law s) (h1 : ∑ s, law s = 1) :
    Real.exp (-H) • covariance ψ ≤ meanGram law field ψ ∧
      meanGram law field ψ ≤ Real.exp H • covariance ψ := by
  have he (A : Matrix (Mode V) (Mode V) ℂ) : ∑ s, law s • A = A := by
    rw [← Finset.sum_smul,h1,one_smul]
  constructor
  · rw [← he (Real.exp (-H) • covariance ψ)]
    exact Finset.sum_le_sum fun s _ =>
      smul_le_smul_of_nonneg_left (inverseGram_bounds _ _ _ hn hp (hb s)).1 (hw s)
  · rw [← he (Real.exp H • covariance ψ)]
    exact Finset.sum_le_sum fun s _ =>
      smul_le_smul_of_nonneg_left (inverseGram_bounds _ _ _ hn hp (hb s)).2 (hw s)

private theorem scaled_weight_le (H : ℝ) (h : Fin V → ℝ) (hb : ∀ i, |h i| ≤ H) (a b : Mode V) :
    Real.exp (-H) * (fieldWeight h a * fieldWeight h b) ≤ 1 := by
  have hsg (i : Mode V) : signedField h i ≤ H := by
    rcases i with ⟨i,_ | _⟩ <;> simp only [signedField,Bool.false_eq_true,ite_false,ite_true]
    · exact (abs_le.mp (hb i)).2
    · linarith [(abs_le.mp (hb i)).1]
  change Real.exp (-H) * (Real.exp (signedField h a/2) * Real.exp (signedField h b/2)) ≤ 1
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
  linarith [hsg a,hsg b]

private theorem inverseGram_norm (h : Fin V → ℝ) (ψ : Config V → ℂ) (a b : Mode V) :
    ‖inverseGram h ψ a b‖ =
      fieldWeight (-h) a * fieldWeight (-h) b * ‖filteredCovariance h ψ a b‖ := by
  simp only [inverseGram,weight,mul_diagonal,diagonal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    fieldWeight,abs_of_pos (Real.exp_pos _)]
  ring

private theorem filteredCovariance_norm (h : Fin V → ℝ) (ψ : Config V → ℂ) (a b : Mode V) :
    ‖filteredCovariance h ψ a b‖ = fieldWeight h a * fieldWeight h b * ‖inverseGram h ψ a b‖ := by
  have he : weight h * inverseGram h ψ * weight h = filteredCovariance h ψ := by
    simp only [inverseGram,← Matrix.mul_assoc,weight_mul_inv,Matrix.one_mul]
    rw [Matrix.mul_assoc,weight_inv,Matrix.mul_one]
  calc ‖filteredCovariance h ψ a b‖ = ‖(weight h * inverseGram h ψ * weight h) a b‖ :=
         congrArg (fun A : Matrix (Mode V) (Mode V) ℂ => ‖A a b‖) he.symm
       _ = _ := by
         simp only [weight,mul_diagonal,diagonal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
           fieldWeight,abs_of_pos (Real.exp_pos _)]
         ring

private theorem weighted_sq (w x : Ω → ℝ) (hw : ∀ s, 0 ≤ w s) (h1 : ∑ s, w s = 1) :
    (∑ s, w s * x s)^2 ≤ ∑ s, w s * (x s)^2 := by
  let m := ∑ s, w s * x s
  have he (s : Ω) : w s * (x s-m)^2 = w s * (x s)^2 - (2*m) * (w s * x s) + w s * m^2 := by ring
  have hv := Finset.sum_nonneg (s := Finset.univ) (fun s _ => mul_nonneg (hw s) (sq_nonneg (x s-m)))
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,h1,
    one_mul] at hv
  change m^2 ≤ _
  change 0 ≤ _ - (2*m)*m + m^2 at hv
  nlinarith

theorem meanExterior_lower (H : ℝ) (dist : Mode V → Mode V → ℕ) (R : ℕ)
    (law : Ω → ℝ) (field : Ω → Fin V → ℝ) (ψ : Config V → ℂ)
    (hb : ∀ s i, |field s i| ≤ H) (hw : ∀ s, 0 ≤ law s) (h1 : ∑ s, law s = 1) :
    tailNorm dist R (Real.exp (-H) • meanGram law field ψ)^2 ≤ meanExterior dist R law field ψ := by
  simp only [meanExterior,tailNorm_sq_exterior]
  rw [← finiteExterior_sum]
  apply finiteExterior_mono
  intro a b
  let x (s : Ω) := ‖filteredCovariance (field s) ψ a b‖
  have he : ‖(Real.exp (-H) • meanGram law field ψ) a b‖ ≤ ∑ s, law s * x s := by
    simp only [meanGram,Finset.smul_sum,Matrix.sum_apply,Matrix.smul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),abs_of_nonneg (hw s)]
    rw [inverseGram_norm]
    have hc := scaled_weight_le H (-field s) (fun i => by simpa using hb s i) a b
    change _ ≤ law s * ‖filteredCovariance (field s) ψ a b‖
    calc _ = (Real.exp (-H)*(fieldWeight (-field s) a * fieldWeight (-field s) b)) *
               (law s * ‖filteredCovariance (field s) ψ a b‖) := by ring
         _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (hw s) (norm_nonneg _)) hc
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (weighted_sq law x hw h1)

theorem meanExterior_upper (H : ℝ) (dist : Mode V → Mode V → ℕ) (R : ℕ)
    (law : Ω → ℝ) (field : Ω → Fin V → ℝ) (ψ : Config V → ℂ)
    (hb : ∀ s i, |field s i| ≤ H) (hw : ∀ s, 0 ≤ law s) (h1 : ∑ s, law s = 1)
    {b : ℝ} (hbound : ∀ s, tailNorm dist R (transfer H (field s) ψ) ≤ b) :
    meanExterior dist R law field ψ ≤ b^2 := by
  have hs (s : Ω) : tailNorm dist R (filteredCovariance (field s) ψ)^2 ≤ b^2 := by
    apply LE.le.trans _ (pow_le_pow_left₀ (hsNorm_nonneg _) (hbound s) 2)
    change tailNorm dist R (filteredCovariance (field s) ψ)^2 ≤ tailNorm dist R (transfer H (field s) ψ)^2
    simp only [tailNorm_sq_exterior]
    apply finiteExterior_mono
    intro a b
    apply pow_le_pow_left₀ (norm_nonneg _)
    simp only [transfer,Matrix.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    rw [filteredCovariance_norm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hc := scaled_weight_le H (field s) (hb s) a b
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one] at hc
    exact hc
  calc meanExterior dist R law field ψ ≤ ∑ s, law s * b^2 :=
         Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) (hw s)
       _ = b^2 := by rw [← Finset.sum_mul,h1,one_mul]

end FermionDephasing.Proofs.Renyi2.Nambu
