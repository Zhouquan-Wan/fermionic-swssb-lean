import FermionDephasing.Proofs.Renyi1.Gaussian.PatchGroups
import FermionDephasing.Proofs.Renyi1.Bounds.ChannelAssembly

/-! Local matrix-unit expansions in the parity eigenbasis. The data below
describe only entries, support and the graded algebra of local operators. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.Proofs.Renyi1

variable {n p site ι : Type} [Fintype n] [DecidableEq n] [DecidableEq site]
  {α : p → Type} {C : ℕ}

/-- An expansion of local odd probes into boundedly many elementary transitions.
An endpoint fixes every affected patch label and preserves the remaining labels. -/
structure LocalExpansion (tag : p → site) (label : (a : p) → n → α a)
    (S : ι → Finset site) (O : ι → Matrix n n ℂ) (C : ℕ) where
  unit : ι → Fin C → Matrix n n ℂ
  coeff : ι → Fin C → ℂ
  expansion : ∀ i, O i = ∑ t, coeff i t • unit i t
  coeffNorm : ∀ i t, ‖coeff i t‖ ≤ 1
  incoming : ι → Fin C → n
  outgoing : ι → Fin C → n
  fixed : ∀ i t x y, unit i t x y ≠ 0 → ∀ a, tag a ∈ S i →
    label a x = label a (outgoing i t) ∧ label a y = label a (incoming i t)
  stable : ∀ i t x y, unit i t x y ≠ 0 → ∀ a, tag a ∉ S i → label a x = label a y
  nilpotent : ∀ i t, unit i t * unit i t = 0
  selfCap : ∀ i t, (unit i t)ᴴ * unit i t + unit i t * (unit i t)ᴴ ≤ 1
  cross : ∀ i j, i ≠ j → Disjoint (S i) (S j) → ∀ t u,
    unit i t * unit j u = -(unit j u * unit i t) ∧
    (unit i t)ᴴ * unit j u = -(unit j u * (unit i t)ᴴ)

variable {M : ℕ} {tag : p → site} {label : (a : p) → n → α a}
  {S : ι → Finset site} {O : ι → Matrix n n ℂ}

/-- Assign each patch to its unique block in a disjoint color, or to the exterior. -/
def colorOwner (tag : p → site) (S : ι → Finset site) (i : ι) (j : Fin M → ι)
    (a : p) : PatchOwner M := by
  classical
  exact if tag a ∈ S i then some none else
    if h : ∃ t, tag a ∈ S (j t) then some (some h.choose) else none

theorem colorOwner_anchor (i : ι) (j : Fin M → ι) (a : p) :
    colorOwner tag S i j a = some none ↔ tag a ∈ S i := by
  classical
  simp only [colorOwner]
  split <;> rename_i h
  · simp [h]
  · split <;> simp [h]

theorem colorOwner_target (i : ι) (j : Fin M → ι) (ha : ∀ t, Disjoint (S i) (S (j t)))
    (ht : ∀ k l, k ≠ l → Disjoint (S (j k)) (S (j l))) (t : Fin M) (a : p) :
    colorOwner tag S i j a = some (some t) ↔ tag a ∈ S (j t) := by
  classical
  dsimp only [colorOwner]
  split
  next h => exact iff_of_false (by simp) (Finset.disjoint_left.mp (ha t) h)
  split
  next h =>
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro hm
      by_contra hn
      exact Finset.disjoint_left.mp (ht _ _ hn) h.choose_spec hm
  next h => exact iff_of_false (by simp) (fun ht => h ⟨t,ht⟩)

theorem colorOwner_card [Fintype p] {B : ℕ} (tagInj : Function.Injective tag)
    (i : ι) (j : Fin M → ι) (ha : ∀ t, Disjoint (S i) (S (j t)))
    (ht : ∀ k l, k ≠ l → Disjoint (S (j k)) (S (j l))) (t : Fin M)
    (hcard : (S (j t)).card ≤ B) :
    Fintype.card {a // colorOwner tag S i j a = some (some t)} ≤ B := by
  classical
  let f : {a // colorOwner tag S i j a = some (some t)} → {z // z ∈ S (j t)} :=
    fun a => ⟨tag a.val, (colorOwner_target i j ha ht t _).mp a.property⟩
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (tagInj (congrArg Subtype.val e))
  exact (Fintype.card_le_of_injective f hf).trans (by simpa using hcard)

namespace LocalExpansion
variable (E : LocalExpansion tag label S O C)

/-- Entrywise support of the product of two elementary probe channels. -/
theorem pair_entries (i j : ι) (t u : Fin C) (x y : n)
    (h : ((E.unit i t)ᴴ * E.unit j u) x y ≠ 0) :
    ∃ z, E.unit i t z x ≠ 0 ∧ E.unit j u z y ≠ 0 := by
  classical
  by_contra! hn
  apply h
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : E.unit i t z x = 0
  · simp [conjTranspose_apply, hz]
  · simp [hn z hz]

/-- On each patch the two-endpoint transition has a fixed charge shift. -/
theorem pair_shift [Fintype p] [DecidableEq p] [∀ a, Fintype (α a)] [∀ a, DecidableEq (α a)]
    (i j : ι) (hd : Disjoint (S i) (S j)) (t u : Fin C) :
    FixedChargeShift (patchCharges label) ((E.unit i t)ᴴ * E.unit j u) := by
  apply patch_fixed_shift
  intro a
  by_cases hi : tag a ∈ S i
  · refine Or.inr ⟨label a (E.incoming i t), label a (E.outgoing i t), ?_⟩
    intro x y h
    obtain ⟨z,hz,hy⟩ := E.pair_entries i j t u x y h
    have hfix := E.fixed i t z x hz a hi
    exact ⟨hfix.2, (E.stable j u z y hy a (disjoint_left.mp hd hi)).symm.trans hfix.1⟩
  by_cases hj : tag a ∈ S j
  · refine Or.inr ⟨label a (E.outgoing j u), label a (E.incoming j u), ?_⟩
    intro x y h
    obtain ⟨z,hz,hy⟩ := E.pair_entries i j t u x y h
    have hfix := E.fixed j u z y hy a hj
    exact ⟨(E.stable i t z x hz a hi).symm.trans hfix.1, hfix.2⟩
  · refine Or.inl fun x y h => ?_
    obtain ⟨z,hz,hy⟩ := E.pair_entries i j t u x y h
    exact (E.stable i t z x hz a hi).symm.trans (E.stable j u z y hy a hj)

end LocalExpansion
end FermionDephasing.Proofs.Renyi1
