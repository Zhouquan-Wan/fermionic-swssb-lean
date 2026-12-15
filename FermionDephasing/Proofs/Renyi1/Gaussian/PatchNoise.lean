import FermionDephasing.Proofs.Renyi1.Gaussian.FidelityChannel

/-! Patch labels and bath record overlaps for independent Gaussian phases.
Different configurations may share the same label. -/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace FermionDephasing.Proofs
variable {n p : Type*} {α : p → Type*} [Fintype p] [∀ a, Fintype (α a)] [∀ a, DecidableEq (α a)]

/-- The indicator vector of patch labels in the Gaussian characteristic function. -/
def patchCharges (label : (a : p) → n → α a) (x : n) (c : Sigma α) : ℝ :=
  if label c.1 x = c.2 then 1 else 0

omit [Fintype p] in
private theorem label_square (a : p) (u v : α a) :
    ∑ b : α a, ((if u = b then 1 else 0 : ℝ) - (if v = b then 1 else 0))^2 =
      if u = v then 0 else 2 := by
  classical
  by_cases h : u = v
  · simp [h]
  have term (b : α a) : ((if u = b then 1 else 0 : ℝ) - (if v = b then 1 else 0))^2 =
      (if u = b then 1 else 0) + (if v = b then 1 else 0) := by
    by_cases hu : u = b <;> by_cases hv : v = b <;> simp_all
  norm_num [term, h, Finset.sum_add_distrib]

/-- For independent label phases each mismatching patch contributes precisely
one factor `exp (-g)`, even when the underlying patch supports overlap. -/
theorem independentPatchKernel [DecidableEq p] (label : (a : p) → n → α a)
    (g : ℝ) (x y : n) :
    phaseKernel (patchCharges label) (g • 1) x y =
      ((∏ a, if label a x = label a y then 1 else Real.exp (-g) : ℝ) : ℂ) := by
  let z := patchCharges label x - patchCharges label y
  have hs : z ⬝ᵥ z = ∑ a : p, (if label a x = label a y then 0 else 2 : ℝ) := by
    simp only [dotProduct, ← sq, Fintype.sum_sigma, z, Pi.sub_apply, patchCharges, label_square]
  change (Real.exp (-(z ⬝ᵥ ((g • 1) *ᵥ z)) / 2) : ℂ) = _
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hs]
  have hscale : -(g * ∑ a : p, (if label a x = label a y then 0 else 2 : ℝ)) / 2 =
      ∑ a : p, if label a x = label a y then 0 else -g := by
    rw [← neg_mul, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    split <;> ring
  rw [hscale, Real.exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun a _ => by split <;> simp_all

omit [∀ a, Fintype (α a)] in
/-- The Gram matrix of one block has a uniform overlap depending only on its
number of patch registers and the maximal noise strength. -/
theorem independentPatch_overlap (label : (a : p) → n → α a) {g : ℝ} (hg : 0 ≤ g)
    (x y : n) : Real.exp (-g * Fintype.card p) ≤
      ∏ a, if label a x = label a y then 1 else Real.exp (-g) := by
  rw [mul_comm, Real.exp_nat_mul]
  calc
    _ = ∏ _ : p, Real.exp (-g) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun a _ => by
      split
      · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hg)
      · rfl

/-- A block with overlapping or repeated labels admits a normalized bath record
for every basis state. Pairwise overlaps have magnitude at least `exp (−g m)` for `m` patches. -/
theorem exists_patch_records [Fintype n] [DecidableEq n] [DecidableEq p]
    (label : (a : p) → n → α a) {g : ℝ} (hg : 0 ≤ g) :
    ∃ E : Matrix n n ℂ, (∀ x, (Eᴴ * E) x x = 1) ∧
      (∀ x y, (Eᴴ * E) x y = phaseKernel (patchCharges label) (g • 1) x y) ∧
      (∀ x y, Real.exp (-g * Fintype.card p) ≤ ‖(Eᴴ * E) x y‖) := by
  have hp := phaseKernel_psd (patchCharges label)
    ((Matrix.PosSemidef.one (n := Sigma α) (R := ℝ)).smul hg)
  obtain ⟨E, he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  change phaseKernel (patchCharges label) (g • 1) = Eᴴ * E at he
  refine ⟨E, fun x => he ▸ phaseKernel_diag _ _ x, fun x y => congrFun (congrFun he.symm x) y, ?_⟩
  intro x y
  rw [← he, independentPatchKernel, Complex.norm_real, Real.norm_eq_abs]
  exact (independentPatch_overlap label hg x y).trans (le_abs_self _)

end FermionDephasing.Proofs
