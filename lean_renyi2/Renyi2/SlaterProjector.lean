module

public import Renyi2.SlaterGap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic

/-! The one-field Slater transition matrix and the resolvent recurrence used
for the upper spatial tail. -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
namespace Renyi2.Slater
variable {V : ℕ}

def halfWeight (h : Fin V → ℝ) (i : Fin V) : ℝ := Real.exp (h i/2)

def siteDiag (w : Fin V → ℝ) : Matrix (Fin V) (Fin V) ℂ := Matrix.diagonal (fun i ↦ (w i : ℂ))

def sampleMass (h : Fin V → ℝ) (ψ : Config V → ℂ) : ℝ := mass (filterState (halfWeight h) ψ)

def sampleHoleGram (h : Fin V → ℝ) (ψ : Config V → ℂ) : Matrix (Fin V) (Fin V) ℂ :=
  fun i j ↦ ∑ Y, (Real.exp (fieldEnergy h Y) : ℂ) * holeCoeff ψ i j Y

def sampleHoleMatrix (h : Fin V → ℝ) (ψ : Config V → ℂ) : Matrix (Fin V) (Fin V) ℂ :=
  (sampleMass h ψ)⁻¹ • sampleHoleGram h ψ

def sampleHoleTransfer (H : ℝ) (h : Fin V → ℝ) (ψ : Config V → ℂ) : Matrix (Fin V) (Fin V) ℂ :=
  Real.exp H • sampleHoleMatrix h ψ

def fieldError (H : ℝ) (h : Fin V → ℝ) : Matrix (Fin V) (Fin V) ℂ :=
  1 - Real.exp (-H) • siteDiag (fun i ↦ Real.exp (h i))

theorem sampleMass_pos (h : Fin V → ℝ) (ψ : Config V → ℂ) (hψ : mass ψ = 1) :
    0 < sampleMass h ψ := by
  have hex : ∃ X, ψ X ≠ 0 := by
    by_contra! ha
    simp [mass, ha] at hψ
  obtain ⟨X, hX⟩ := hex
  change 0 < mass (filterState (fun i ↦ Real.exp (h i/2)) ψ)
  rw [mass_field]
  exact Finset.sum_pos' (fun Y _ ↦ mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _))
    ⟨X, Finset.mem_univ _, mul_pos (Real.exp_pos _) (Complex.normSq_pos.mpr hX)⟩

theorem sampleHoleGram_eq (h : Fin V → ℝ) (ψ : Config V → ℂ) (hψ : mass ψ = 1) :
    sampleHoleGram h ψ = sampleMass h ψ • sampleHoleMatrix h ψ := by
  rw [sampleHoleMatrix, smul_smul, mul_inv_cancel₀ (sampleMass_pos _ _ hψ).ne', one_smul]

private theorem sampleGram_sandwich (h : Fin V → ℝ) (ψ : Config V → ℂ) :
    sampleHoleGram h ψ = (occupiedColumns ψ)ᴴ *
      Matrix.diagonal (fun Y ↦ (Real.exp (fieldEnergy h Y) : ℂ)) * occupiedColumns ψ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [sampleHoleGram, holeCoeff, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    occupiedColumns_apply]
  apply Finset.sum_congr rfl
  intro Y _
  ring

private theorem halfWeight_filter (h : Fin V → ℝ) (ψ : Config V → ℂ) (X : Config V) :
    filterState (halfWeight h) ψ X = (Real.exp (fieldEnergy h X/2) : ℂ) * ψ X := by
  simp [filterState, halfWeight, fieldEnergy, Finset.sum_div, Real.exp_sum, Complex.ofReal_prod]

private theorem weighted_columns (h : Fin V → ℝ) (ψ : Config V → ℂ) :
    occupiedColumns (filterState (halfWeight h) ψ) =
      Matrix.diagonal (fun X ↦ (Real.exp (fieldEnergy h X / 2) : ℂ)) *
        occupiedColumns ψ * siteDiag (halfWeight h) := by
  ext X i
  simp only [siteDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, occupiedColumns_apply, lower]
  by_cases hi : i ∈ X
  · simp [hi]
  · simp [hi, halfWeight_filter, fieldEnergy, halfWeight, add_div, Real.exp_add]
    ring

private theorem siteDiag_star (w : Fin V → ℝ) : (siteDiag w)ᴴ = siteDiag w := by
  simp [siteDiag, Matrix.diagonal_conjTranspose]

private theorem weighted_oneBody (h : Fin V → ℝ) (ψ : Config V → ℂ) :
    oneBody (filterState (halfWeight h) ψ) = siteDiag (halfWeight h) *
      sampleHoleGram h ψ * siteDiag (halfWeight h) := by
  let S := Matrix.diagonal (fun X : Config V ↦ (Real.exp (fieldEnergy h X/2) : ℂ))
  have hSS : Sᴴ * S = Matrix.diagonal (fun X ↦ (Real.exp (fieldEnergy h X) : ℂ)) := by
    simp only [S, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add, add_halves]
  rw [oneBody, weighted_columns, sampleGram_sandwich, Matrix.conjTranspose_mul, siteDiag_star,
    Matrix.conjTranspose_mul, ← hSS]
  simp only [S, Matrix.mul_assoc]

private theorem unnormalized_car (ψ : Config V → ℂ) :
    oneBody ψ + (vacantColumns ψ)ᴴ * vacantColumns ψ = (mass ψ : ℂ) • 1 := by
  classical
  ext i j
  simp only [Matrix.add_apply, oneBody_eq_expect, vacantGram_eq_expect, hop]
  have hadd (A B : Matrix (Config V) (Config V) ℂ) :
      expect ψ (A+B) = expect ψ A + expect ψ B := by
    simp [expect, Matrix.mul_add, Matrix.add_mul]
  rw [← hadd, add_comm, mixedCAR]
  by_cases he : j = i
  · subst j
    simp [mass, expect_one]
  · simp [he, expect, Ne.symm he]

private theorem occupied_eigen (ψ : Config V → ℂ) (u : Fin V → ℂ)
    (ha : (annMode u)ᴴ *ᵥ ψ = 0) : oneBody ψ *ᵥ u = (mass ψ : ℂ) • u := by
  have hv : (vacantColumns ψ) *ᵥ u = 0 := by
    funext X
    have h := congrArg star (congrFun ha X)
    rw [mode_raise] at h
    simp only [star_sum, star_mul', star_star, Pi.zero_apply, star_zero] at h
    have hv (i : Fin V) : vacantColumns ψ X i = star (raise i ψ X) :=
      congrArg star (congrFun (adjoint_annih_mulVec i ψ) X)
    simpa [Matrix.mulVec, dotProduct, hv, mul_comm] using h
  have he := congrArg (fun M : Matrix (Fin V) (Fin V) ℂ ↦ M *ᵥ u) (unnormalized_car ψ)
  simpa [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.smul_mulVec] using he

private theorem normalized_support (h : Fin V → ℝ) (ψ : Config V → ℂ)
    (hp : oneBody ψ * oneBody ψ = oneBody ψ) : oneBody ψ * sampleHoleMatrix h ψ = sampleHoleMatrix h ψ := by
  have he := congrArg Matrix.conjTranspose (bare_support ψ hp)
  rw [Matrix.conjTranspose_mul, (oneBody_psd ψ).isHermitian.eq] at he
  simp only [sampleHoleMatrix, sampleGram_sandwich, Matrix.mul_smul, ← Matrix.mul_assoc, he]

private theorem sample_occupied_identity (h : Fin V → ℝ) (ψ : Config V → ℂ)
    (hn : mass ψ = 1) (hp : oneBody ψ * oneBody ψ = oneBody ψ) :
    sampleHoleMatrix h ψ * siteDiag (fun i ↦ Real.exp (h i)) * oneBody ψ = oneBody ψ := by
  let W := siteDiag (halfWeight h)
  have hW (u : Fin V → ℂ) (i : Fin V) : (W *ᵥ u) i = (halfWeight h i : ℂ) * u i :=
    Matrix.mulVec_diagonal _ _ _
  have hW2 : W * W = siteDiag (fun i ↦ Real.exp (h i)) := by
    simp only [W, siteDiag, halfWeight, Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul, ← Real.exp_add, add_halves]
  apply Matrix.ext_iff_mulVec.mpr
  intro u
  let v := oneBody ψ *ᵥ u
  have hocc := creator_zero_of_occupied ψ hn v (by simp [v, Matrix.mulVec_mulVec, hp])
  have hcre : (annMode (W *ᵥ v))ᴴ *ᵥ filterState (halfWeight h) ψ = 0 := by
    have he := filter_raise (halfWeight h) v ψ
    have heq : (fun i ↦ v i * (halfWeight h i : ℂ)) = W *ᵥ v := by funext i; rw [hW, mul_comm]
    rw [heq, hocc] at he
    rw [← he]
    funext X
    simp [filterState]
  have he := occupied_eigen _ _ hcre
  rw [weighted_oneBody] at he
  change (W * sampleHoleGram h ψ * W) *ᵥ (W *ᵥ v) = (sampleMass h ψ : ℂ) • (W *ᵥ v) at he
  simp only [← Matrix.mulVec_mulVec] at he
  have hwv : W *ᵥ (W *ᵥ v) = siteDiag (fun i ↦ Real.exp (h i)) *ᵥ v := by
    rw [Matrix.mulVec_mulVec, hW2]
  rw [hwv] at he
  funext i
  have hi := congrFun he i
  simp only [hW, Pi.smul_apply, smul_eq_mul] at hi
  have hw : (halfWeight h i : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hZ : (sampleMass h ψ : ℂ) ≠ 0 := by exact_mod_cast (sampleMass_pos h ψ hn).ne'
  simp only [sampleHoleMatrix, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply,
    Complex.real_smul, Complex.ofReal_inv]
  change (sampleMass h ψ : ℂ)⁻¹ * _ = v i
  apply (inv_mul_eq_iff_eq_mul₀ hZ).mpr
  apply mul_left_cancel₀ hw
  simpa only [mul_left_comm] using hi

/-- Uniform diagonal reweighting of the bare occupied projection satisfies
the resolvent recurrence, including singular bare projectors. -/
theorem sampleHoleTransfer_recurrence (H : ℝ) (h : Fin V → ℝ) (ψ : Config V → ℂ)
    (hn : mass ψ = 1) (hp : oneBody ψ * oneBody ψ = oneBody ψ) :
    sampleHoleTransfer H h ψ = oneBody ψ +
      (oneBody ψ * fieldError H h) * sampleHoleTransfer H h ψ := by
  have hh : (sampleHoleMatrix h ψ).IsHermitian := by
    apply IsSelfAdjoint.smul (IsSelfAdjoint.all _)
    rw [sampleGram_sandwich]
    apply Matrix.isHermitian_conjTranspose_mul_mul
    exact Matrix.isHermitian_diagonal_of_self_adjoint _ (by
      funext X
      exact Complex.conj_ofReal _)
  have he := congrArg Matrix.conjTranspose (sample_occupied_identity h ψ hn hp)
  simp only [Matrix.conjTranspose_mul, hh.eq, (oneBody_psd ψ).isHermitian.eq, siteDiag_star,
    ← Matrix.mul_assoc] at he
  simp only [fieldError, sampleHoleTransfer, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, normalized_support h ψ hp, he, smul_sub, smul_smul,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  abel

theorem fieldError_diagonal (H : ℝ) (h : Fin V → ℝ) : fieldError H h =
    siteDiag (fun i ↦ 1 - Real.exp (h i-H)) := by
  ext i j
  by_cases he : i = j
  · subst j
    simp only [fieldError, siteDiag, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      Matrix.diagonal_apply_eq, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one,
      sub_eq_add_neg, Real.exp_add, Complex.ofReal_mul, mul_comm]
  · simp [fieldError, siteDiag, he]

/-- Diagonal field errors have spatial range zero in every site metric. -/
theorem fieldError_range (H : ℝ) (h : Fin V → ℝ) (dist : Fin V → Fin V → ℕ)
    (hd : ∀ i, dist i i = 0) : ∀ i j, 0 < dist i j → fieldError H h i j = 0 := by
  intro i j hij
  have hne : i ≠ j := fun he ↦ by simp [he, hd] at hij
  simp [fieldError_diagonal, siteDiag, hne]

/-- Contraction of the error in the Neumann expansion, uniformly in sample
and volume. The case H=0 gives the zero error. -/
theorem fieldError_norm (H : ℝ) (h : Fin V → ℝ) (hH : 0 ≤ H) (hb : ∀ i, |h i| ≤ H) :
    ‖fieldError H h‖ ≤ 1 - Real.exp (-(2*H)) := by
  rw [fieldError_diagonal, siteDiag, Matrix.l2_opNorm_diagonal]
  have hq : 0 ≤ 1 - Real.exp (-(2*H)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  apply (pi_norm_le_iff_of_nonneg hq).mpr
  intro i
  have ha := abs_le.mp (hb i)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (by linarith)))]
  exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _

end Renyi2.Slater
