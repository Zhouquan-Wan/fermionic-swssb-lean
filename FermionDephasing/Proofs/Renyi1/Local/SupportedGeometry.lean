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

/-- The enlarged physical support has at most ℓmax original cells and ℓmax³
additional cells from the patches of its at most ℓmax² tags. -/
theorem dressedCells_card_le (P : p → Finset (Fin K)) (S : Finset (Fin K)) (ℓmax : ℕ)
    (hs : S.card ≤ ℓmax) (hp : ∀ a, (P a).card ≤ ℓmax)
    (hb : (univ.filter fun a => Sum.inr a ∈ expandSupport (patchNeighborhood P) S).card ≤ ℓmax^2) :
    (dressedCells P S).card ≤ ℓmax + ℓmax^3 := by
  let tags := univ.filter fun a => Sum.inr a ∈ expandSupport (patchNeighborhood P) S
  have hsub : dressedCells P S ⊆ S ∪ tags.biUnion P := by
    intro k hk
    obtain ⟨x, hx, h⟩ := mem_biUnion.mp ((mem_dressedCells P S k).mp hk)
    rcases mem_union.mp h with h | h
    · exact mem_union_left _ ((Sum.inl.inj (mem_singleton.mp h)).symm ▸ hx)
    · obtain ⟨a, ha, h⟩ := mem_biUnion.mp h
      have htag := (dressed_tag_iff P S a).mpr ⟨x, hx, (mem_filter.mp ha).2⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, htag⟩,
        by simpa using h⟩)
  have hcells := (expandSupport_card P tags ℓmax fun a _ => hp a).trans (Nat.mul_le_mul_right _ hb)
  exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add hs (by
    simpa only [expandSupport, pow_succ] using hcells)))

/-- The physical cells and tags in a dressed block have joint dimension
at most dCell^(ℓmax + 2 ℓmax³). -/
theorem dressedBlockDimension_le {d : Fin K → Type} [∀ k, Fintype (d k)]
    (P : p → Finset (Fin K)) (S : Finset (Fin K)) (ℓmax : ℕ) {dCell : ℕ}
    (hD : 0 < dCell) (hd : ∀ k, Fintype.card (d k) ≤ dCell)
    (hs : S.card ≤ ℓmax) (hp : ∀ a, (P a).card ≤ ℓmax)
    (hb : (univ.filter fun a => Sum.inr a ∈ expandSupport (patchNeighborhood P) S).card ≤ ℓmax^2) :
    Fintype.card (Level d (dressedCells P S)) *
      (∏ a ∈ univ.filter (fun a => Sum.inr a ∈ expandSupport (patchNeighborhood P) S),
        Fintype.card (Level d (P a))) ≤ S1.dBlk dCell ℓmax := by
  let tags := univ.filter fun a => Sum.inr a ∈ expandSupport (patchNeighborhood P) S
  have hc := (level_card_le (dressedCells P S) dCell hd).trans
    (Nat.pow_le_pow_right hD (dressedCells_card_le P S ℓmax hs hp hb))
  have ha a := (level_card_le (P a) dCell hd).trans (Nat.pow_le_pow_right hD (hp a))
  have ht : (∏ a ∈ tags, Fintype.card (Level d (P a))) ≤ (dCell^ℓmax)^(ℓmax^2) := calc
    _ ≤ ∏ _a ∈ tags, dCell^ℓmax := Finset.prod_le_prod fun a _ => ha a
    _ = (dCell^ℓmax)^tags.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (pow_pos hD _) hb
  apply (Nat.mul_le_mul hc ht).trans_eq
  rw [← pow_mul, ← pow_add, S1.dBlk]
  congr 1
  ring

end FermionDephasing.Proofs.Renyi1.Supported
