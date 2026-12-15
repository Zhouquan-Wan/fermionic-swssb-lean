import FermionDephasing.Proofs.Renyi1.Local.SupportedProbe
import FermionDephasing.Proofs.Renyi1.Gaussian.PatchNoise

/-! Local probes and Gaussian dephasing in a product basis of parity eigenstates. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing
open Proofs Proofs.Renyi1

/-- Local noise patches indexed by `p` and odd contractions indexed by `ι`.
Each cell meets at most `ℓmax` jump and probe supports in total. -/
structure LocalPhaseModel {K : ℕ} (d : Fin K → Type) [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] [∀ k, Nonempty (d k)]
    (p ι : Type) [Fintype p] [DecidableEq p] [Fintype ι] [DecidableEq ι] (dCell ℓmax : ℕ) where
  parity : (k : Fin K) → d k → Bool
  patch : p → Finset (Fin K)
  support : ι → Finset (Fin K)
  op : (i : ι) → Matrix (Supported.Level d (support i)) (Supported.Level d (support i)) ℂ
  odd : ∀ i, Supported.IsOdd parity (support i) (op i)
  contraction : ∀ i, ‖Supported.localProbe parity (support i) (op i)‖ ≤ 1
  cellDim_le : ∀ k, Fintype.card (d k) ≤ dCell
  patchSize_le : ∀ a, (patch a).card ≤ ℓmax
  probeSize_le : ∀ i, (support i).card ≤ ℓmax
  incidence_le : ∀ k, (univ.filter fun a => k ∈ patch a).card +
    (univ.filter fun i => k ∈ support i).card ≤ ℓmax

namespace LocalPhaseModel
variable {K : ℕ} {d : Fin K → Type} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    [∀ k, Nonempty (d k)] {p ι : Type} [Fintype p] [DecidableEq p] [Fintype ι] [DecidableEq ι]
    {dCell ℓmax : ℕ} (P : LocalPhaseModel d p ι dCell ℓmax)

abbrev PhaseIndex := (a : p) × Supported.Level d (P.patch a)

def readout (a : p) := Supported.restrict (d := d) (P.patch a)

def probe (i : ι) := Supported.localProbe P.parity (P.support i) (P.op i)

/-- Oddness forces all local matrix entries to vanish on an empty support. -/
theorem probe_eq_zero_of_empty (i : ι) (he : P.support i = ∅) : P.probe i = 0 := by
  have hz (a b) : P.op i a b = 0 := by
    by_contra h
    simpa [Supported.changes, he] using P.odd i a b h
  ext X Y
  simp [probe, Supported.localProbe, hz]

/-- The dephased state obtained from the characteristic function of the Gaussian phases. -/
def state («Σ» : Matrix P.PhaseIndex P.PhaseIndex ℝ) (ρ₀ : Matrix (Graded.Config d) (Graded.Config d) ℂ) :=
  phaseChannel (patchCharges P.readout) «Σ» ρ₀

end LocalPhaseModel
end FermionDephasing
