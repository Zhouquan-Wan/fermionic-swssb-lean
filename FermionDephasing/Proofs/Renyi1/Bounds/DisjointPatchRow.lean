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

/-- For a block with at most `b` tags, the record overlap is at least `exp (-b * gMax)`.
Dividing this lower bound by the squared block dimension gives the erasure parameter. -/
def patchEpsilon (dBlk b : ℕ) (gMax : ℝ) : ℝ := Real.exp (-(b : ℝ) * gMax) / (dBlk : ℝ)^2

theorem patchEpsilon_pos {dBlk : ℕ} (b : ℕ) (hd : 0 < dBlk) (gMax : ℝ) :
    0 < patchEpsilon dBlk b gMax := by
  unfold patchEpsilon
  positivity

theorem patchEpsilon_le_one {dBlk : ℕ} (b : ℕ) (hd : 0 < dBlk) {gMax : ℝ} (hg : 0 ≤ gMax) :
    patchEpsilon dBlk b gMax ≤ 1 := by
  have h1 : 1 ≤ (dBlk : ℝ) := by exact_mod_cast hd
  apply (div_le_one (by positivity : 0 < (dBlk : ℝ)^2)).mpr
  exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg b)) hg)).trans
    (one_le_pow₀ h1)

/-- The common erasure scale works for the actual alphabet of every block. -/
theorem patchEpsilon_scale {dBlk b labels : ℕ} {gMax : ℝ} (hd : 0 < dBlk) (hLabels : labels ≤ dBlk) :
    patchEpsilon dBlk b gMax * (labels : ℝ)^2 ≤ Real.exp (-(b : ℝ) * gMax) := by
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg labels) (Nat.cast_le.mpr hLabels : (labels : ℝ) ≤ dBlk) 2
  calc
    _ ≤ patchEpsilon dBlk b gMax * (dBlk : ℝ)^2 :=
      mul_le_mul_of_nonneg_left h2 (patchEpsilon_pos b hd gMax).le
    _ = Real.exp (-(b : ℝ) * gMax) := div_mul_cancel₀ _ (by positivity)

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
