import FermionDephasing.Proofs.Renyi1.Local.SupportedGeometry
import FermionDephasing.Proofs.Renyi1.Local.SupportedUnits
import FermionDephasing.Proofs.Renyi1.Local.PatchFamily

/-! Local-channel data for arbitrary graded product cells, overlapping
diagonal patches, and arbitrary odd probes on finite sets of cells. -/

open Matrix Finset Classical
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.Proofs.Renyi1.Supported
open Graded
variable {K C : ℕ} {d : Fin K → Type} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    [∀ k, Nonempty (d k)] {p ι : Type} [Fintype p] [DecidableEq p] {α : p → Type}

/-- Starting with a graded occupation basis, local odd contractions and local
patch readouts gives the complete channel expansion used in the Gaussian row
proof. Degree and block-size bounds enter through the number of level pairs. -/
def concreteExpansion (π : (k : Fin K) → d k → Bool) (P : p → Finset (Fin K)) (T : ι → Finset (Fin K))
    (readout : (a : p) → Level d (P a) → α a) (M : (i : ι) → Matrix (Level d (T i)) (Level d (T i)) ℂ)
    (odd : ∀ i, IsOdd π (T i) (M i)) (norm : ∀ i, ‖localProbe π (T i) (M i)‖ ≤ 1)
    (hC : ∀ i, Fintype.card (LevelPair d (dressedCells P (T i))) ≤ C) :
    LocalExpansion Sum.inr (fun a X => readout a (restrict (P a) X))
      (fun i => expandSupport (patchNeighborhood P) (T i)) (fun i => localProbe π (T i) (M i)) C := by
  let U := fun i => dressedCells P (T i)
  let A := fun i => expand (T i) (U i) (M i)
  let J := fun i => codeUnit π (U i) (hC i) (A i)
  have hu (i : ι) : T i ⊆ U i := subset_dressedCells P (T i)
  have ho (i : ι) : IsOdd π (U i) (A i) := expand_odd π (hu i) (odd i)
  have he (i : ι) : localProbe π (T i) (M i) = localProbe π (U i) (A i) := probe_expand π (hu i) _
  refine {
    unit := J
    coeff := fun i => codeCoeff (U i) (hC i) (A i)
    expansion := fun i => (he i).trans (probe_eq_codes π (U i) (hC i) (A i))
    coeffNorm := fun i t => localProbe_coeff_le π (U i) (A i) (by rw [← he i]; exact norm i) _ _
    incoming := fun i t => extend (U i) (decode (U i) (hC i) t).2
    outgoing := fun i t => extend (U i) (decode (U i) (hC i) t).1
    fixed := ?_, stable := ?_, nilpotent := ?_, selfCap := ?_, cross := ?_ }
  · intro i t X Y hn a ha
    have hh := codeUnit_entries π (hu i) (hC i) (M i) (odd i) t X Y hn
    have hp := tagged_patch_subset P (T i) a ha
    exact ⟨congrArg (readout a) (restrict_eq_of_subset hp ((agrees_iff_restrict ..).mp hh.1)),
      congrArg (readout a) (restrict_eq_of_subset hp ((agrees_iff_restrict ..).mp hh.2.1))⟩
  · intro i t X Y hn a ha
    have hh := codeUnit_entries π (hu i) (hC i) (M i) (odd i) t X Y hn
    exact congrArg (readout a) (restrict_eq_of_subset (untagged_patch_outside P (T i) a ha)
      ((agrees_iff_restrict ..).mp hh.2.2))
  · intro i t
    dsimp only [J]
    rcases codeUnit_cases π (U i) (hC i) (A i) (ho i) t with hz | ⟨_,hs,h⟩
    · simp [hz]
    · rw [h]; exact unit_nil π (U i) _ _ hs
  · intro i t
    dsimp only [J]
    rcases codeUnit_cases π (U i) (hC i) (A i) (ho i) t with hz | ⟨_,hs,h⟩
    · simp [hz]
    · rw [h]; exact unit_self π (U i) _ _ hs
  · intro i j _ hd t u
    dsimp only [J]
    have hdis : Disjoint (U i) (U j) := dressedCells_disjoint P hd
    rcases codeUnit_cases π (U i) (hC i) (A i) (ho i) t with hz | ⟨_,hs,h⟩
    · simp [hz]
    rcases codeUnit_cases π (U j) (hC j) (A j) (ho j) u with hz | ⟨_,hs',h'⟩
    · simp [hz]
    rw [h,h']
    exact ⟨eq_neg_of_add_eq_zero_left (unit_cross π hdis _ _ _ _ hs hs'),
      eq_neg_of_add_eq_zero_left (unit_adjoint_cross π hdis _ _ _ _ hs hs')⟩

end FermionDephasing.Proofs.Renyi1.Supported
