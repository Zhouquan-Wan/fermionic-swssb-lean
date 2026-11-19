import Renyi2.SlaterGap
import Renyi2.SlaterAverage
import Renyi2.SlaterKernel
import Renyi2.SlaterRate
import Renyi2.SlaterProjector

/-! Physical finite-volume comparisons for the exterior hopping sum. -/

open Matrix
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace Renyi2.Slater

variable {V : ℕ} {Ω : Type*} [Fintype Ω]

private theorem form_mono {A B : Matrix (Fin V) (Fin V) ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : ∀ x, (star x ⬝ᵥ (A *ᵥ x)).re ≤ (star x ⬝ᵥ (B *ᵥ x)).re) : A ≤ B := by
  apply Matrix.le_iff.mpr
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hb.sub ha) fun x => ?_
  apply Complex.nonneg_iff.mpr
  refine ⟨?_, ((hb.sub ha).im_star_dotProduct_mulVec_self x).symm⟩
  simpa [Matrix.sub_mulVec, dotProduct_sub] using sub_nonneg.mpr (h x)

/-- The occupied quadratic estimates imply the full Loewner and support
comparisons for the actual one-hole matrix, also in rank zero. -/
theorem oneHole_comparison (K : Matrix (Config V) (Config V) ℝ) (hk : ∀ X Y, 0 < K X Y)
    (α : Ω → ℝ) (up dn : Ω → Fin V → ℝ) (hα : ∀ s, 0 ≤ α s)
    (hexp : IsRealFieldExpansion K α up dn) {H : ℝ} (hH : ∀ s i, |dn s i| ≤ H)
    (ψ : Config V → ℂ) (hn : mass ψ = 1) (hP : oneBody ψ * oneBody ψ = oneBody ψ) :
    let P := oneBody ψ
    let A := oneHole K ψ
    P * A = A ∧ A * P = A ∧ Real.exp (-H) • P ≤ A ∧ A ≤ Real.exp H • P := by
  let P := oneBody ψ
  let A := oneHole K ψ
  let M := occupiedColumns ψ
  let D := diagonal fun Y => (holeWeight K ψ Y : ℂ)
  have hP' : P.IsHermitian := isHermitian_conjTranspose_mul_self M
  have hD : D.IsHermitian := by
    exact isHermitian_diagonal_of_self_adjoint _ (by ext; simp)
  have hA : A.IsHermitian := by
    rw [show A = Mᴴ*D*M from oneHole_gram _ _]
    exact isHermitian_conjTranspose_mul_mul _ hD
  have hr : A*P=A := by
    rw [show A = Mᴴ*D*M from oneHole_gram _ _, Matrix.mul_assoc, bare_support ψ hP]
  have hl : P*A=A := by
    simpa [hP'.eq, hA.eq] using congrArg Matrix.conjTranspose hr
  refine ⟨hl, hr, ?_⟩
  have hv (x : Fin V → ℂ) : P *ᵥ (P *ᵥ x) = P *ᵥ x := by rw [Matrix.mulVec_mulVec, show P*P=P from hP]
  have hq (B : Matrix (Fin V) (Fin V) ℂ) (h₁ : P*B=B) (h₂ : B*P=B) (x : Fin V → ℂ) :
      star (P *ᵥ x) ⬝ᵥ (B *ᵥ (P *ᵥ x)) = star x ⬝ᵥ (B *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, h₂, Matrix.star_mulVec, hP'.eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, h₁]
  have he (x : Fin V → ℂ) : (star x ⬝ᵥ (P *ᵥ x)).re = mass (P *ᵥ x) := by
    rw [← hq P hP hP, hv, ← real_mass_dot, Complex.ofReal_re]
  have hsc (c : ℝ) (x : Fin V → ℂ) :
      (star x ⬝ᵥ ((c • P) *ᵥ x)).re = c * mass (P *ᵥ x) := by
    simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re, he]
  have hgap (x : Fin V → ℂ) := physical_occupied_gap K hk α up dn hα hexp hH ψ hn (P *ᵥ x) (hv x)
  constructor
  · apply form_mono (hP'.smul (IsSelfAdjoint.all _)) hA
    intro x
    rw [hsc, ← hq A hl hr]
    exact (hgap x).1
  · apply form_mono hA (hP'.smul (IsSelfAdjoint.all _))
    intro x
    rw [hsc, ← hq A hl hr]
    exact (hgap x).2

/-- Uniform field bound in terms of the maximum number of nonzero entries
in a rate row and its absolute row sum. -/
def fieldBound (t J : ℝ) (z : ℕ) : ℝ :=
  4*z*(t*J/2 + Real.arcosh (Real.exp (t*J/2)))

theorem fieldBound_nonneg {t J : ℝ} (ht : 0 ≤ t) (hJ : 0 ≤ J) (z : ℕ) :
    0 ≤ fieldBound t J z := by
  unfold fieldBound
  have hh := Real.arcosh_nonneg (Real.one_le_exp (show 0 ≤ t*J/2 by positivity))
  positivity

theorem rate_oneHole (t : ℝ) (ht : 0 ≤ t) (Γ : Matrix (Fin V) (Fin V) ℝ) (hΓ : Γ.PosSemidef)
    {J : ℝ} (hJ : 0 ≤ J) (hrow : ∀ i, ∑ j, |Γ i j| ≤ J)
    {z : ℕ} (hz : ∀ i, (Finset.univ.filter (fun j ↦ Γ i j ≠ 0)).card ≤ z)
    (ψ : Config V → ℂ) (hn : mass ψ = 1) (hP : oneBody ψ * oneBody ψ = oneBody ψ) :
    let P := oneBody ψ
    let K : Matrix (Config V) (Config V) ℝ := dephasingKernel t Γ
    let A := oneHole K ψ
    let H := fieldBound t J z
    P * A = A ∧ A * P = A ∧ Real.exp (-H) • P ≤ A ∧ A ≤ Real.exp H • P ∧
      ∀ i j, ‖A i j‖^2 ≤ hopping K ψ i j := by
  let K : Matrix (Config V) (Config V) ℝ := dephasingKernel t Γ
  have hk : ∀ X Y, 0 < K X Y := fun _ _ => Real.exp_pos _
  have hp : 0 < purity K ψ := by rw [purity_eq_weightedMass K ψ]; exact weightedMass_pos _ hk _ hn
  have hsymm (i j : Fin V) : Γ i j = Γ j i := by simpa using hΓ.isHermitian.apply j i
  obtain ⟨ha, hb, hc, hd⟩ := oneHole_comparison K hk _ _ _
    (fun s => (fieldProb_pos _ s).le) (rate_field_expansion t Γ)
    (fun s i => replicaField_bound t ht Γ hsymm hJ hrow hz s false i) ψ hn hP
  exact ⟨ha, hb, hc, hd, oneHole_sq_le_hopping (dephasingKernel_psd hΓ ht) hp⟩

theorem rate_exterior_upper (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ)
    (ψ : Config V → ℂ) (hn : mass ψ = 1) {H : ℝ} (hH : 0 ≤ H)
    (dist : Fin V → Fin V → ℕ) (R : ℕ) {b : ℝ}
    (hb : ∀ s u, tailNorm dist R (sampleHoleTransfer H (replicaField t Γ s u) ψ) ≤ b) :
    finiteExterior dist R (hopping (dephasingKernel t Γ) ψ) ≤ b^2 := by
  have hpur : 0 < purity (dephasingKernel t Γ) ψ := by
    rw [purity_eq_weightedMass (dephasingKernel t Γ) ψ]
    exact weightedMass_pos _ (fun _ _ => Real.exp_pos _) _ hn
  have hnorm (s : Sample V) (u : Bool) :
      tailNorm dist R (sampleHoleMatrix (replicaField t Γ s u) ψ) ≤ b := by
    apply LE.le.trans _ (hb s u)
    apply hsNorm_mono
    intro i j
    by_cases he : R < dist i j
    · simp only [farPart, he, ite_true, sampleHoleTransfer, Matrix.smul_apply, norm_smul,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos H)]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp hH)
    · simp [farPart, he]
  apply exterior_hopping_fields _ _ _ _ (rate_field_expansion t Γ) _ hpur
    (fun s => (fieldProb_pos _ s).le) (fun h => sampleHoleMatrix h ψ) _ _ _ (fun s => hnorm s true) (fun s => hnorm s false)
  intro h i j
  change sampleHoleGram h ψ i j = _
  rw [sampleHoleGram_eq h ψ hn]
  rfl

end Renyi2.Slater
