import FermionDephasing.Proofs.Renyi1.Local.SupportedCodes
import FermionDephasing.Proofs.Renyi1.Local.Supports

/-! Enlarging a probe by all cells of every noise patch it touches. -/
open Finset
noncomputable section
namespace FermionDephasing.Proofs.Renyi1.Supported
variable {K : ℕ} {p : Type} [Fintype p] [DecidableEq p]

def dressedCells (P : p → Finset (Fin K)) (S : Finset (Fin K)) :=
  univ.filter fun k => Sum.inl k ∈ expandSupport (patchNeighborhood P) S

theorem mem_dressedCells (P : p → Finset (Fin K)) (S : Finset (Fin K)) (k : Fin K) :
    k ∈ dressedCells P S ↔ Sum.inl k ∈ expandSupport (patchNeighborhood P) S := by simp [dressedCells]

theorem subset_dressedCells (P : p → Finset (Fin K)) (S : Finset (Fin K)) : S ⊆ dressedCells P S := by
  intro k hk
  apply (mem_dressedCells P S k).mpr
  exact mem_biUnion.mpr ⟨k, hk, mem_union_left _ (mem_singleton_self _)⟩

theorem dressed_tag_iff (P : p → Finset (Fin K)) (S : Finset (Fin K)) (a : p) :
    Sum.inr a ∈ expandSupport (patchNeighborhood P) S ↔ ∃ k ∈ S, k ∈ P a := by
  simp [expandSupport, patchNeighborhood]

theorem tagged_patch_subset (P : p → Finset (Fin K)) (S : Finset (Fin K)) (a : p)
    (h : Sum.inr a ∈ expandSupport (patchNeighborhood P) S) : P a ⊆ dressedCells P S := by
  obtain ⟨k,hk,hp⟩ := (dressed_tag_iff P S a).mp h
  intro x hx
  apply (mem_dressedCells P S x).mpr
  apply mem_biUnion.mpr
  refine ⟨k,hk, mem_union_right _ (mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _,hp⟩, ?_⟩)⟩
  exact mem_insert_of_mem (mem_image_of_mem Sum.inl hx)

theorem untagged_patch_outside (P : p → Finset (Fin K)) (S : Finset (Fin K)) (a : p)
    (h : Sum.inr a ∉ expandSupport (patchNeighborhood P) S) : P a ⊆ Sᶜ := by
  intro x hx
  exact mem_compl.mpr fun hs => h ((dressed_tag_iff P S a).mpr ⟨x,hs,hx⟩)

theorem dressedCells_disjoint (P : p → Finset (Fin K)) {S T : Finset (Fin K)}
    (h : Disjoint (expandSupport (patchNeighborhood P) S) (expandSupport (patchNeighborhood P) T)) :
    Disjoint (dressedCells P S) (dressedCells P T) :=
  disjoint_left.mpr fun _ hk hk' => disjoint_left.mp h ((mem_dressedCells ..).mp hk) ((mem_dressedCells ..).mp hk')

theorem dressedLevelPair_card_le {d : Fin K → Type} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    [∀ k, Nonempty (d k)] (P : p → Finset (Fin K)) (S : Finset (Fin K)) (D L : ℕ)
    (hD : ∀ k, Fintype.card (d k) ≤ D) (hL : (expandSupport (patchNeighborhood P) S).card ≤ L) :
    Fintype.card (LevelPair d (dressedCells P S)) ≤ ((max 1 D) ^ L) ^ 2 := by
  have hl : (dressedCells P S).card ≤ L := by
    refine le_trans ?_ hL
    exact Finset.card_le_card_of_injOn (fun k => Sum.inl k)
      (fun k hk => (mem_dressedCells P S k).mp hk) (fun _ _ _ _ h => Sum.inl.inj h)
  refine (levelPair_card_le _ (max 1 D) (fun k => (hD k).trans (le_max_right _ _))).trans ?_
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hl) 2

end FermionDephasing.Proofs.Renyi1.Supported
