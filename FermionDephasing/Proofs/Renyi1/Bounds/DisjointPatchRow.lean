import FermionDephasing.Proofs.Renyi1.Local.PatchFamily
import FermionDephasing.Proofs.Renyi1.Bounds.PatchColor

/-! Physical support, endpoints and erasure probability in one disjoint color. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace FermionDephasing.Proofs.Renyi1

variable {n p site ι : Type} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  [DecidableEq site] {α : p → Type} [∀ a, Fintype (α a)] [∀ a, DecidableEq (α a)]
  {tag : p → site} {label : (a : p) → n → α a} {S : ι → Finset site} {O : ι → Matrix n n ℂ}
  {M C : ℕ}

/-- A dimension and noise dependent lower scale for the shared erasure mask. -/
def patchEpsilon (H L : ℕ) (g : ℝ) : ℝ := Real.exp (-g * L) / ((H : ℝ) + 1)^(2*L)

theorem patchEpsilon_pos (H L : ℕ) (g : ℝ) : 0 < patchEpsilon H L g := by
  dsimp [patchEpsilon]; positivity

theorem patchEpsilon_le_one (H L : ℕ) {g : ℝ} (hg : 0 ≤ g) : patchEpsilon H L g ≤ 1 := by
  apply (div_le_one (by positivity : 0 < ((H : ℝ) + 1)^(2*L))).mpr
  exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg) (Nat.cast_nonneg _))).trans
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) H] : 1 ≤ (H : ℝ) + 1))

/-- The cardinality of the group alphabet is the product of the patch cardinalities. -/
theorem patchEpsilon_scale (owner : p → PatchOwner M) (c : PatchOwner M) {H L : ℕ}
    (hH : ∀ a, Fintype.card (α a) ≤ H) (hL : Fintype.card {a // owner a = c} ≤ L)
    {g : ℝ} (hg : 0 ≤ g) :
    patchEpsilon H L g * (Fintype.card (GroupLabel (α := α) owner c) : ℝ)^2 ≤
      Real.exp (-g * Fintype.card {a // owner a = c}) := by
  let b := Fintype.card {a // owner a = c}
  have hcard : Fintype.card (GroupLabel (α := α) owner c) ≤ (H+1)^L := calc
    _ = ∏ i : {a // owner a = c}, Fintype.card (α i.val) := Fintype.card_pi
    _ ≤ ∏ _ : {a // owner a = c}, (H+1) := Finset.prod_le_prod fun (i : {a // owner a = c}) _ => (hH i.val).trans (Nat.le_succ _)
    _ = (H+1)^b := by simp [b]
    _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) hL
  have hdim : (Fintype.card (GroupLabel (α := α) owner c) : ℝ) ≤ ((H : ℝ)+1)^L := by exact_mod_cast hcard
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdim 2
  rw [← pow_mul, Nat.mul_comm] at h2
  calc
    _ ≤ patchEpsilon H L g * ((H : ℝ)+1)^(2*L) := mul_le_mul_of_nonneg_left h2 (patchEpsilon_pos ..).le
    _ = Real.exp (-g * L) := by dsimp [patchEpsilon]; field_simp
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast hL) (neg_nonpos.mpr hg))

/-- A fixed anchor and distinct targets in a single support color. -/
structure DisjointPatchRow (S : ι → Finset site) (i : ι) (j : Fin M → ι) : Prop where
  inj : Function.Injective j
  apart : ∀ k, j k ≠ i
  anchor : ∀ k, Disjoint (S i) (S (j k))
  targets : ∀ k l, k ≠ l → Disjoint (S (j k)) (S (j l))

namespace DisjointPatchRow
variable {i : ι} {j : Fin M → ι}
  (row : DisjointPatchRow S i j) (E : LocalExpansion tag label S O C)

include row in
/-- The two fixed group outcomes, and conservation of every other group. -/
theorem endpoints (t u : Fin C) (k : Fin M) (x y : n)
    (h : ((E.unit i t)ᴴ * E.unit (j k) u) x y ≠ 0) :
    let q := groupLabel (colorOwner tag S i j) label
    let an := some none
    let tar := fun v => some (some v)
    (q an x = q an (E.incoming i t) ∧ q an y = q an (E.outgoing i t)) ∧
    (q (tar k) x = q (tar k) (E.outgoing (j k) u) ∧ q (tar k) y = q (tar k) (E.incoming (j k) u)) ∧
    ∀ c, c ≠ an → c ≠ tar k → q c x = q c y := by
  obtain ⟨z,hz,hy⟩ := E.pair_entries i (j k) t u x y h
  dsimp only
  constructor
  · constructor <;> funext a
    all_goals have hm := (colorOwner_anchor i j a.val).mp a.property
    · exact (E.fixed i t z x hz a.val hm).2
    · exact (E.stable (j k) u z y hy a.val (disjoint_left.mp (row.anchor k) hm)).symm.trans
        (E.fixed i t z x hz a.val hm).1
  constructor
  · constructor <;> funext a
    all_goals have hm := (colorOwner_target i j row.anchor row.targets k a.val).mp a.property
    · exact (E.stable i t z x hz a.val (disjoint_left.mp (row.anchor k).symm hm)).symm.trans
        (E.fixed (j k) u z y hy a.val hm).1
    · exact (E.fixed (j k) u z y hy a.val hm).2
  intro c hca hct
  funext a
  have ha : tag a.val ∉ S i := fun hmem => hca (a.property.symm.trans ((colorOwner_anchor i j _).mpr hmem))
  have ht : tag a.val ∉ S (j k) := fun hmem => hct (a.property.symm.trans
    ((colorOwner_target i j row.anchor row.targets k _).mpr hmem))
  exact (E.stable i t z x hz a.val ha).symm.trans (E.stable (j k) u z y hy a.val ht)

end DisjointPatchRow
end FermionDephasing.Proofs.Renyi1
