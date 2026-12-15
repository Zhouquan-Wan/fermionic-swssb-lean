import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Uniform size and incidence bounds and disjoint color classes for dressed supports. -/

namespace FermionDephasing.S1

/-- A common bound on the size and incidence of dressed supports. -/
def ellTilde (ℓmax : ℕ) := ℓmax + ℓmax^2 + ℓmax^3

/-- Joint dimension bound for the physical cells and patch registers of a dressed block. -/
def dBlk (dCell ℓmax : ℕ) := dCell ^ (ℓmax + 2 * ℓmax^3)

end FermionDephasing.S1

namespace FermionDephasing.Proofs
open Finset
variable {ι κ ν : Type*}

/-- Union of the neighborhoods of the cells of a support, as in patch dressing. -/
def expandSupport [DecidableEq ν] (N : κ → Finset ν) (s : Finset κ) := s.biUnion N

theorem expandSupport_card [DecidableEq ν] (N : κ → Finset ν) (s : Finset κ)
    (b : ℕ) (h : ∀ k ∈ s, (N k).card ≤ b) : (expandSupport N s).card ≤ s.card * b :=
  Finset.card_biUnion_le.trans (by simpa using Finset.sum_le_sum h)

section
variable [Fintype ι] [DecidableEq ι] [DecidableEq κ]
/-- All probes meeting at least one of the cells in `s`. -/
def meeting (S : ι → Finset κ) (s : Finset κ) : Finset ι :=
  s.biUnion fun k => univ.filter fun i => k ∈ S i

theorem meeting_card (S : ι → Finset κ) (s : Finset κ) (m : ℕ)
    (h : ∀ k, (univ.filter fun i => k ∈ S i).card ≤ m) : (meeting S s).card ≤ s.card * m :=
  expandSupport_card _ s m (fun k _ => h k)

theorem mem_meeting (S : ι → Finset κ) (s : Finset κ) (i : ι) :
    i ∈ meeting S s ↔ ¬ Disjoint s (S i) := by
  classical
  simp [meeting, Finset.disjoint_left]

/-- Bounded support size and bounded incidence give a number of colors independent
of the number of probes. A nonempty support meets itself, so excluding the probe
being colored leaves strictly fewer than the square of the locality bound. -/
theorem disjointSupportColors (S : ι → Finset κ) (L : ℕ) (hL : 0 < L) (hsize : ∀ i, (S i).card ≤ L)
    (hcount : ∀ k, (univ.filter fun i => k ∈ S i).card ≤ L) :
    ∃ color : ι → Fin (L^2), ∀ i j, i ≠ j → color i = color j → Disjoint (S i) (S j) := by
  classical
  let : NeZero (L^2) := ⟨by positivity⟩
  suffices h : ∀ s : Finset ι, ∃ c : ι → Fin (L^2),
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i = c j → Disjoint (S i) (S j) by
    obtain ⟨c, hc⟩ := h univ
    exact ⟨c, fun i j => hc i (mem_univ _) j (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    let others := (meeting S (S a)).erase a
    let used := others.image c
    have hlt : used.card < Fintype.card (Fin (L^2)) := by
      rw [Fintype.card_fin]
      apply lt_of_le_of_lt Finset.card_image_le
      by_cases hs : (S a).Nonempty
      · have ha : a ∈ meeting S (S a) := (mem_meeting ..).2 (fun hd => by
          obtain ⟨k, hk⟩ := hs
          exact Finset.disjoint_left.mp hd hk hk)
        apply (card_erase_lt_of_mem ha).trans_le
        simpa only [pow_two] using (meeting_card S _ L hcount).trans (Nat.mul_le_mul_right _ (hsize a))
      · have hempty := not_nonempty_iff_eq_empty.mp hs
        simpa [others, meeting, hempty] using (show 0 < L^2 by positivity)
    have hmissing : ∃ c, c ∉ used := by
      by_contra! h
      have hall : used = univ := Finset.eq_univ_of_forall h
      simp [hall] at hlt
    obtain ⟨fresh, hf⟩ := hmissing
    let c' := Function.update c a fresh
    have hnew (j : ι) (hja : j ≠ a) (eq : c' a = c' j) : Disjoint (S a) (S j) := by
      by_contra h
      have heq : fresh = c j := by simpa [c', Function.update_of_ne hja] using eq
      exact hf (heq ▸ Finset.mem_image_of_mem c (Finset.mem_erase.mpr ⟨hja, (mem_meeting _ _ _).2 h⟩))
    refine ⟨c', ?_⟩
    intro i hi j hj hij heq
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hnew _ hij.symm heq
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (hnew _ hij heq.symm).symm
    have hia : i ≠ a := ne_of_mem_of_not_mem hi ha
    have hja : j ≠ a := ne_of_mem_of_not_mem hj ha
    exact hc i hi j hj hij (by simpa [c', Function.update_of_ne hia, Function.update_of_ne hja] using heq)
end
end FermionDephasing.Proofs

namespace FermionDephasing.Proofs
open Finset
variable {cell patch probe : Type*}
variable [Fintype cell] [DecidableEq cell] [Fintype patch] [DecidableEq patch]
variable [Fintype probe] [DecidableEq probe]

/-- The supports of all patches touching a physical cell, together with their
distinct tag registers. Only these registers can dress a probe at that cell. -/
def patchNeighborhood (S : patch → Finset cell) (x : cell) : Finset (cell ⊕ patch) :=
  {Sum.inl x} ∪ (univ.filter fun a => x ∈ S a).biUnion
    (fun a => insert (Sum.inr a) ((S a).image Sum.inl))

omit [Fintype cell] in
private theorem patchNeighborhood_cell (S : patch → Finset cell) (x y : cell) :
    Sum.inl y ∈ patchNeighborhood S x ↔ Sum.inl x ∈ patchNeighborhood S y := by
  simp only [patchNeighborhood, mem_union, mem_singleton, mem_biUnion, mem_filter,
    mem_univ, true_and, mem_insert, mem_image, Sum.inl.injEq, reduceCtorEq, false_or]
  aesop

omit [Fintype cell] in
private theorem patchNeighborhood_tag (S : patch → Finset cell) (x : cell) (a : patch) :
    Sum.inr a ∈ patchNeighborhood S x ↔ x ∈ S a := by simp [patchNeighborhood]

omit [Fintype cell] in
private theorem patchNeighborhood_card (S : patch → Finset cell) (ℓ : ℕ)
    (hs : ∀ a, (S a).card ≤ ℓ) (hm : ∀ x, (univ.filter fun a => x ∈ S a).card ≤ ℓ) (x : cell) :
    (patchNeighborhood S x).card ≤ 1 + ℓ*(ℓ+1) := by
  apply (card_union_le _ _).trans
  rw [card_singleton]
  apply Nat.add_le_add_left
  have h : ∀ a ∈ (univ.filter fun a => x ∈ S a),
      (insert (Sum.inr a : cell ⊕ patch) ((S a).image (Sum.inl : cell → cell ⊕ patch))).card ≤ ℓ+1 := by
    intro a _
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (hs a)))
  exact (expandSupport_card _ _ _ h).trans (Nat.mul_le_mul_right _ (hm x))

/-- The locality assumptions bound both dressed support size and incidence
by ℓ̃. Each probe meets at most ℓmax² patch tags. -/
theorem dressedSupportBounds (S : patch → Finset cell) (T : probe → Finset cell) (ℓmax : ℕ)
    (hs : ∀ a, (S a).card ≤ ℓmax) (ht : ∀ i, (T i).card ≤ ℓmax)
    (hinc : ∀ x, (univ.filter fun a => x ∈ S a).card + (univ.filter fun i => x ∈ T i).card ≤ ℓmax) :
    let U := fun i => expandSupport (patchNeighborhood S) (T i)
    (∀ i, (U i).card ≤ S1.ellTilde ℓmax) ∧
    (∀ z, (univ.filter fun i => z ∈ U i).card ≤ S1.ellTilde ℓmax) ∧
    (∀ i, (univ.filter fun a => Sum.inr a ∈ U i).card ≤ ℓmax^2) := by
  dsimp only
  have hp x := (Nat.le_add_right _ _).trans (hinc x)
  have hq x := (Nat.le_add_left _ _).trans (hinc x)
  have hn := patchNeighborhood_card S ℓmax hs hp
  have hd : ℓmax * (1 + ℓmax*(ℓmax+1)) = S1.ellTilde ℓmax := by unfold S1.ellTilde; ring
  refine ⟨fun i => ((expandSupport_card _ _ _ fun x _ => hn x).trans
    (Nat.mul_le_mul_right _ (ht i))).trans_eq hd, ?_, ?_⟩
  · intro z
    let I := univ.filter fun x => z ∈ patchNeighborhood S x
    have hback : I.card ≤ 1 + ℓmax*(ℓmax+1) := by
      cases z with
      | inl y =>
        have hsub : I.image Sum.inl ⊆ patchNeighborhood S y := by
          intro z hz
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
          exact (patchNeighborhood_cell S x y).mp (mem_filter.mp hx).2
        exact (card_image_of_injective I Sum.inl_injective).ge.trans ((card_le_card hsub).trans (hn y))
      | inr a =>
        simpa [I, patchNeighborhood_tag] using (hs a).trans (show ℓmax ≤ 1 + ℓmax*(ℓmax+1) by nlinarith)
    have hsub : (univ.filter fun i => z ∈ expandSupport (patchNeighborhood S) (T i)) ⊆ meeting T I := by
      intro i hi
      obtain ⟨x, hx, hxz⟩ := mem_biUnion.mp (mem_filter.mp hi).2
      exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hxz⟩, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    exact (card_le_card hsub).trans ((meeting_card T I ℓmax hq).trans
      ((Nat.mul_le_mul_right _ hback).trans_eq ((Nat.mul_comm ..).trans hd)))
  · intro i
    have heq : (univ.filter fun a => Sum.inr a ∈ expandSupport (patchNeighborhood S) (T i)) =
        meeting S (T i) := by ext a; simp [meeting, expandSupport, patchNeighborhood_tag]
    rw [heq, pow_two]
    exact (meeting_card S (T i) ℓmax hp).trans (Nat.mul_le_mul_right _ (ht i))

end FermionDephasing.Proofs
