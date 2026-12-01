import FermionDephasing.Proofs.Renyi1.Gaussian.PatchNoise

/-! Group the patches meeting the anchor, each individual target and the
exterior. The Gaussian comparison still takes place in the original coordinates. -/
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace FermionDephasing.Proofs.Renyi1

variable {p n : Type} [Fintype p] [DecidableEq p] {α : p → Type}
  [∀ a, Fintype (α a)] [∀ a, DecidableEq (α a)] {M : ℕ}

/-- `none` is the exterior, `some none` the anchor, and `some (some j)` is target `j`. -/
abbrev PatchOwner (m : ℕ) := Option (Option (Fin m))

abbrev GroupLabel (owner : p → PatchOwner M) (c : PatchOwner M) :=
  (a : {i // owner i = c}) → α a.val

def groupLabel (owner : p → PatchOwner M) (label : (a : p) → n → α a)
    (c : PatchOwner M) (x : n) : GroupLabel (α := α) owner c := fun a => label a.val x

/-- An independent finite-dimensional group record with normalized vectors and
an overlap controlled by the number of patches in the group. -/
theorem patchGroupVectors (owner : p → PatchOwner M) (label : (a : p) → n → α a)
    {g : ℝ} (hg : 0 ≤ g) :
    ∃ e : (c : PatchOwner M) → GroupLabel (α := α) owner c → GroupLabel (α := α) owner c → ℂ,
      (∀ c x, ∑ t, star (e c x t) * e c x t = 1) ∧
      (∀ c x y, Real.exp (-g * Fintype.card {a // owner a = c}) ≤
        ‖∑ t, star (e c x t) * e c y t‖) ∧
      (∀ x y, groupLabel owner label none x = groupLabel owner label none y →
        phaseKernel (patchCharges label) (g • 1) x y =
        (∑ t, star (e (some none) (groupLabel owner label (some none) x) t) *
          e (some none) (groupLabel owner label (some none) y) t) *
          ∏ j, ∑ t, star (e (some (some j)) (groupLabel owner label (some (some j)) x) t) *
            e (some (some j)) (groupLabel owner label (some (some j)) y) t) := by
  classical
  let lab := fun (c : PatchOwner M) (a : {i // owner i = c}) (v : GroupLabel (α := α) owner c) => v a
  choose E hn he ho using fun c => exists_patch_records (lab c) hg
  let e := fun c (x y : GroupLabel (α := α) owner c) => E c y x
  refine ⟨e, fun c x => hn c x, fun c x y => ho c x y, ?_⟩
  intro x y hxy
  let f := fun a : p => if label a x = label a y then (1 : ℝ) else Real.exp (-g)
  have group (c) : (∑ t, star (e c (groupLabel owner label c x) t) * e c (groupLabel owner label c y) t) =
      ((∏ i : {a // owner a = c}, f i.val : ℝ) : ℂ) := by
    exact (he c _ _).trans (independentPatchKernel (lab c) g _ _)
  rw [independentPatchKernel]
  simp_rw [group]
  simp only [← Complex.ofReal_prod, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  change ∏ a, f a = _
  have hn : ∏ a : {a // owner a = none}, f a.val = 1 := by
    apply Finset.prod_eq_one
    intro a _
    exact ite_eq_left (congrFun hxy a)
  rw [← Fintype.prod_fiberwise owner f, Fintype.prod_option, Fintype.prod_option, hn, one_mul]

/-- Each component is either unchanged on the transition or has two fixed labels.
This supplies the covariance comparison without choosing coordinates for a subgroup. -/
theorem patch_fixed_shift (label : (a : p) → n → α a) (A : Matrix n n ℂ)
    (h : ∀ a, (∀ x y, A x y ≠ 0 → label a x = label a y) ∨
      ∃ l r, ∀ x y, A x y ≠ 0 → label a x = l ∧ label a y = r) :
    FixedChargeShift (patchCharges label) A := by
  classical
  by_cases hh : ∃ x y, A x y ≠ 0
  · obtain ⟨u,v,hu⟩ := hh
    refine ⟨patchCharges label u - patchCharges label v, ?_⟩
    intro x y hxy
    funext c
    obtain ⟨a,b⟩ := c
    rcases h a with hs | ⟨l,r,ht⟩
    · simp [patchCharges, hs x y hxy, hs u v hu]
    · simp [patchCharges, (ht x y hxy).1, (ht x y hxy).2, (ht u v hu).1, (ht u v hu).2]
  · exact ⟨0, fun x y hxy => (hh ⟨x,y,hxy⟩).elim⟩

end FermionDephasing.Proofs.Renyi1
