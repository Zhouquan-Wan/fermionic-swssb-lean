import FermionDephasing.Proofs.Renyi2.NambuFilter

/-! Uniform field bounds for the weighted Nambu projection. -/

noncomputable section
open Matrix Renyi2 Renyi2.Slater
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace FermionDephasing.Proofs.Renyi2.Nambu

variable {V : ℕ}

def signedField (h : Fin V → ℝ) (a : Mode V) := if a.2 then -h a.1 else h a.1

theorem weight_sq (h : Fin V → ℝ) :
    weight h * weight h = diagonal (fun a => (Real.exp (signedField h a) : ℂ)) := by
  simp only [weight,diagonal_mul_diagonal,fieldWeight,signedField,← Complex.ofReal_mul,
    ← Real.exp_add,add_halves]

private theorem abs_signedField (h : Fin V → ℝ) (a : Mode V) :
    |signedField h a| = |h a.1| := by simp [signedField,apply_ite abs]

theorem error_diagonal (H : ℝ) (h : Fin V → ℝ) :
    error H h = diagonal (fun a => ((1 - Real.exp (signedField h a-H) : ℝ) : ℂ)) := by
  ext a b
  by_cases he : a = b
  · subst b
    simp only [error,weight_sq,Matrix.sub_apply,Matrix.one_apply_eq,Matrix.smul_apply,
      diagonal_apply_eq,Complex.real_smul,sub_eq_add_neg,Real.exp_add,Complex.ofReal_add,
      Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_mul,mul_comm]
  · simp [error,weight_sq,he]

theorem error_range (H : ℝ) (h : Fin V → ℝ) (dist : Mode V → Mode V → ℕ)
    (hd : ∀ a, dist a a = 0) : ∀ a b, 0 < dist a b → error H h a b = 0 := by
  intro a b hab
  have hn : a ≠ b := fun he => by simp [he,hd] at hab
  simp [error_diagonal,hn]

theorem error_norm (H : ℝ) (h : Fin V → ℝ) (hH : 0 ≤ H) (hb : ∀ i, |h i| ≤ H) :
    ‖error H h‖ ≤ 1 - Real.exp (-(2*H)) := by
  rw [error_diagonal,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))).mpr
  intro a
  have hb' := abs_le.mp ((abs_signedField h a).trans_le (hb a.1))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (by linarith)))]
  exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _

private theorem weight_sq_le (H : ℝ) (h : Fin V → ℝ) (hb : ∀ i, |h i| ≤ H) :
    weight h * weight h ≤ Real.exp H • 1 := by
  rw [le_iff,weight_sq,← Matrix.diagonal_one,← Matrix.diagonal_smul,Matrix.diagonal_sub]
  apply PosSemidef.diagonal
  intro a
  simp only [Pi.zero_apply,Pi.smul_apply,Complex.real_smul,mul_one]
  apply sub_nonneg.mpr
  exact_mod_cast Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_signedField h a).trans_le (hb a.1)))

private theorem sandwich_mono {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hab : A ≤ B) (W : Matrix ι ι ℂ) : W * A * Wᴴ ≤ W * B * Wᴴ := by
  simpa only [le_iff,Matrix.mul_sub,Matrix.sub_mul] using
    (le_iff.mp hab).mul_mul_conjTranspose_same W

theorem inverseGram_bounds (H : ℝ) (h : Fin V → ℝ) (ψ : Config V → ℂ)
    (hn : mass ψ = 1) (hp : IsPureGaussian ψ) (hb : ∀ i, |h i| ≤ H) :
    Real.exp (-H) • covariance ψ ≤ inverseGram h ψ ∧
      inverseGram h ψ ≤ Real.exp H • covariance ψ := by
  let P := covariance ψ
  let Q := filteredCovariance h ψ
  let W := weight h
  let U := weight (-h)
  let R := inverseGram h ψ
  have hP : Pᴴ = P := (covariance_psd ψ).isHermitian.eq
  have hQ : Qᴴ = Q := (filteredCovariance_psd h ψ).isHermitian.eq
  have hW : Wᴴ = W := weight_star h
  have hU : Uᴴ = U := weight_star (-h)
  have hR : Rᴴ = R := (inverseGram_psd h ψ).isHermitian.eq
  have hPR : P * R = R := inverseGram_support _ _ hp
  have hRP : R * P = R := by simpa only [conjTranspose_mul,hP,hR] using congrArg Matrix.conjTranspose hPR
  have hPP : P * P = P := hp
  have hQQ : Q * Q = Q := filteredCovariance_idem _ _ hn hp
  have hPle : P ≤ 1 := by simpa only [hn,one_smul] using covariance_le_mass ψ
  have hW2 : W * W ≤ Real.exp H • 1 := weight_sq_le _ _ hb
  have hU2 : U * U ≤ Real.exp H • 1 := weight_sq_le _ _ (fun i => by simpa using hb i)
  have hRle : R ≤ Real.exp H • 1 := by
    have he := sandwich_mono (filteredCovariance_le_one h ψ hn) U
    rw [hU,Matrix.mul_one] at he
    exact he.trans hU2
  constructor
  · have hw : W * P * W ≤ Real.exp H • 1 := by
      have he := sandwich_mono hPle W
      rw [hW,Matrix.mul_one] at he
      exact he.trans hW2
    let A := U * Q
    have ha : A * (W * P) = P := by
      rw [show A = U * Q from rfl,Matrix.mul_assoc,filtered_occupied _ _ hn hp,
        ← Matrix.mul_assoc,weight_inv,Matrix.one_mul]
    have ha' : P * (W * Aᴴ) = P := by
      simpa only [conjTranspose_mul,hP,hW,Matrix.mul_assoc] using congrArg Matrix.conjTranspose ha
    have hs : A * (W * P * W) * Aᴴ = P := by
      calc A * (W * P * W) * Aᴴ = (A * (W * P)) * (W * Aᴴ) := by simp only [Matrix.mul_assoc]
           _ = P := by rw [ha,ha']
    have hr : A * Aᴴ = R := by
      dsimp only [A,R,inverseGram]
      rw [conjTranspose_mul,hQ,hU]
      change U * Q * (Q * U) = U * Q * U
      rw [Matrix.mul_assoc U Q,← Matrix.mul_assoc Q Q,hQQ,Matrix.mul_assoc]
    have he := sandwich_mono hw A
    rw [hs,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hr] at he
    have hd := smul_le_smul_of_nonneg_left he (Real.exp_pos (-H)).le
    simpa only [smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul] using hd
  · have he := sandwich_mono hRle P
    simpa only [hP,hPR,hRP,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hPP] using he

end FermionDephasing.Proofs.Renyi2.Nambu
