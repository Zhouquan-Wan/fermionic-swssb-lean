import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Uniform counting and disjoint color classes for the supports in Step 2 of S1. -/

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
of the number of probes. Every two distinct probes of one color are disjoint. -/
theorem disjointSupportColors (S : ι → Finset κ) (l m : ℕ) (hsize : ∀ i, (S i).card ≤ l)
    (hcount : ∀ k, (univ.filter fun i => k ∈ S i).card ≤ m) :
    ∃ color : ι → Fin (l*m + 1), ∀ i j, i ≠ j → color i = color j → Disjoint (S i) (S j) := by
  classical
  suffices h : ∀ s : Finset ι, ∃ c : ι → Fin (l*m+1),
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i = c j → Disjoint (S i) (S j) by
    obtain ⟨c, hc⟩ := h univ
    exact ⟨c, fun i j => hc i (mem_univ _) j (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    let used := (meeting S (S a)).image c
    have hlt : used.card < Fintype.card (Fin (l*m + 1)) := by
      rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (Finset.card_image_le.trans
        ((meeting_card S _ m hcount).trans (Nat.mul_le_mul_right _ (hsize a))))
    have hmissing : ∃ c, c ∉ used := by
      by_contra! h
      have hall : used = univ := Finset.eq_univ_of_forall h
      simp [hall] at hlt
    obtain ⟨fresh, hf⟩ := hmissing
    let c' := Function.update c a fresh
    have hnew (j : ι) (hja : j ≠ a) (eq : c' a = c' j) : Disjoint (S a) (S j) := by
      by_contra h
      have heq : fresh = c j := by simpa [c', Function.update_of_ne hja] using eq
      exact hf (heq ▸ Finset.mem_image_of_mem c ((mem_meeting _ _ _).2 h))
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
theorem patchNeighborhood_card (S : patch → Finset cell) (l m : ℕ)
    (hs : ∀ a, (S a).card ≤ l) (hm : ∀ x, (univ.filter fun a => x ∈ S a).card ≤ m) (x : cell) :
    (patchNeighborhood S x).card ≤ 1 + m*(l+1) := by
  apply (card_union_le _ _).trans
  rw [card_singleton]
  apply Nat.add_le_add_left
  have h : ∀ a ∈ (univ.filter fun a => x ∈ S a),
      (insert (Sum.inr a : cell ⊕ patch) ((S a).image (Sum.inl : cell → cell ⊕ patch))).card ≤ l+1 := by
    intro a _
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (hs a)))
  exact (expandSupport_card _ _ _ h).trans (Nat.mul_le_mul_right _ (hm x))

/-- Explicit volume-independent bounds for the dressed support sizes, the
number of probes touching each new register, and the resulting disjoint colors. -/
theorem dressedSupportColors (S : patch → Finset cell) (T : probe → Finset cell)
    (l m a b : ℕ) (hs : ∀ k, (S k).card ≤ l)
    (hm : ∀ x, (univ.filter fun k => x ∈ S k).card ≤ m)
    (ht : ∀ i, (T i).card ≤ a) (hb : ∀ x, (univ.filter fun i => x ∈ T i).card ≤ b) :
    let U := fun i => expandSupport (patchNeighborhood S) (T i)
    let L := a * (1 + m*(l+1))
    let B := (max (1 + m*(l+1)) l) * b
    (∀ i, (U i).card ≤ L) ∧
    (∀ z, (univ.filter fun i => z ∈ U i).card ≤ B) ∧
    ∃ c : probe → Fin (L*B+1), ∀ i j, i ≠ j → c i = c j → Disjoint (U i) (U j) := by
  dsimp only
  have hn := patchNeighborhood_card S l m hs hm
  have hsize (i : probe) : (expandSupport (patchNeighborhood S) (T i)).card ≤ a*(1 + m*(l+1)) :=
    (expandSupport_card _ _ _ fun x _ => hn x).trans (Nat.mul_le_mul_right _ (ht i))
  have hback (z : cell ⊕ patch) :
      (univ.filter fun x => z ∈ patchNeighborhood S x).card ≤ max (1+m*(l+1)) l := by
    cases z with
    | inl y =>
      let I := univ.filter fun x => Sum.inl y ∈ patchNeighborhood S x
      have hsub : I.image Sum.inl ⊆ patchNeighborhood S y := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        exact (patchNeighborhood_cell S x y).mp (mem_filter.mp hx).2
      calc
        I.card = (I.image Sum.inl).card := (card_image_of_injective I Sum.inl_injective).symm
        _ ≤ _ := (card_le_card hsub).trans ((hn y).trans (le_max_left _ _))
    | inr k =>
      simp only [patchNeighborhood_tag]
      simpa using (hs k).trans (le_max_right (1+m*(l+1)) l)
  have hmult (z : cell ⊕ patch) :
      (univ.filter fun i => z ∈ expandSupport (patchNeighborhood S) (T i)).card ≤
        max (1+m*(l+1)) l * b := by
    let I := univ.filter fun x => z ∈ patchNeighborhood S x
    have hsub : (univ.filter fun i => z ∈ expandSupport (patchNeighborhood S) (T i)) ⊆
        meeting T I := by
      intro i hi
      obtain ⟨x, hx, hxz⟩ := mem_biUnion.mp (mem_filter.mp hi).2
      exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hxz⟩, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    exact (card_le_card hsub).trans ((meeting_card T I b hb).trans
      (Nat.mul_le_mul_right b (hback z)))
  exact ⟨hsize, hmult, disjointSupportColors _ _ _ hsize hmult⟩

end FermionDephasing.Proofs
