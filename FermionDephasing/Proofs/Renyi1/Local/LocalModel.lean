import FermionDephasing.Proofs.Renyi1.Local.SupportedProbe
import FermionDephasing.Proofs.Renyi1.Gaussian.PatchNoise

/-! Finite local data of Supplemental Theorem S1, in a chosen product parity eigenbasis. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing
open Proofs Proofs.Renyi1

/-- The five discrete parameters controlling the volume-independent constants. -/
structure S1Locality where
  cellDim : ℕ
  patchSize : ℕ
  patchDegree : ℕ
  probeSize : ℕ
  probeDegree : ℕ

/-- Local patches and odd contractions in Eq. (S11). `p` indexes the patches
and `ι` indexes the probes. All support and incidence bounds are finite counts. -/
structure LocalPhaseModel {K : ℕ} (d : Fin K → Type) [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] [∀ k, Nonempty (d k)]
    (p ι : Type) [Fintype p] [DecidableEq p] [Fintype ι] [DecidableEq ι] (b : S1Locality) where
  parity : (k : Fin K) → d k → Bool
  patch : p → Finset (Fin K)
  support : ι → Finset (Fin K)
  op : (i : ι) → Matrix (Supported.Level d (support i)) (Supported.Level d (support i)) ℂ
  odd : ∀ i, Supported.IsOdd parity (support i) (op i)
  contraction : ∀ i, ‖Supported.localProbe parity (support i) (op i)‖ ≤ 1
  cellDim : ∀ k, Fintype.card (d k) ≤ b.cellDim
  patchSize : ∀ a, (patch a).card ≤ b.patchSize
  patchDegree : ∀ k, (univ.filter fun a => k ∈ patch a).card ≤ b.patchDegree
  probeSize : ∀ i, (support i).card ≤ b.probeSize
  probeDegree : ∀ k, (univ.filter fun i => k ∈ support i).card ≤ b.probeDegree

namespace LocalPhaseModel
variable {K : ℕ} {d : Fin K → Type} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    [∀ k, Nonempty (d k)] {p ι : Type} [Fintype p] [DecidableEq p] [Fintype ι] [DecidableEq ι]
    {b : S1Locality} (P : LocalPhaseModel d p ι b)

abbrev PhaseIndex := (a : p) × Supported.Level d (P.patch a)

def readout (a : p) := Supported.restrict (d := d) (P.patch a)

def probe (i : ι) := Supported.localProbe P.parity (P.support i) (P.op i)

/-- The physical state of (S11), represented by its Gaussian characteristic function. -/
def state (Γ : Matrix P.PhaseIndex P.PhaseIndex ℝ) (σ : Matrix (Graded.Config d) (Graded.Config d) ℂ) :=
  phaseChannel (patchCharges P.readout) Γ σ

end LocalPhaseModel
end FermionDephasing
