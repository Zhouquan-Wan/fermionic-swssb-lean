import FermionDephasing.Proofs.Renyi1.Bounds.PatchNoGo
import FermionDephasing.Proofs.Renyi1.Local.SupportedExpansion
import FermionDephasing.Proofs.Renyi1.Local.LocalModel

/-! Specialize the local matrix-unit, record and coloring estimates to the
physical hypotheses of Theorem S1. All constants depend on five local counts and g. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing
open Proofs Proofs.Renyi1

namespace S1Locality
variable (b : S1Locality)

def dressedSize := b.probeSize * (1 + b.patchDegree*(b.patchSize+1))
def dressedDegree := max (1 + b.patchDegree*(b.patchSize+1)) b.patchSize * b.probeDegree
def channels := ((max 1 b.cellDim)^b.dressedSize)^2
def patchLevels := (max 1 b.cellDim)^b.patchSize

/-- The size-independent constant shared by (S12) and (S13). -/
def constant (g : ℝ) : ℝ := (b.dressedSize * b.dressedDegree + 1 : ℕ) *
  (1 + colorConstant b.channels b.patchLevels b.dressedSize g)
end S1Locality

namespace LocalPhaseModel
variable {K : ℕ} {d : Fin K → Type} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    [∀ k, Nonempty (d k)] {p ι : Type} [Fintype p] [DecidableEq p] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {b : S1Locality} (P : LocalPhaseModel d p ι b)

/-- The coupled row and spectral conclusions of S1 use the entropy of the
input density matrix, before dephasing. -/
theorem bounds (g : ℝ) (hg : 0 ≤ g) (Γ : Matrix P.PhaseIndex P.PhaseIndex ℝ)
    (hΓ : Γ.PosSemidef) (hmax : Γ ≤ g • 1) (σ : Matrix (Graded.Config d) (Graded.Config d) ℂ)
    (hσ : σ.PosSemidef) (ht : σ.trace = 1) :
    EntropyRenyiOneBounds (P.state Γ σ) P.probe (vonNeumannEntropy σ hσ.isHermitian) (b.constant g) := by
  classical
  obtain ⟨hs,hd,_⟩ := dressedSupportColors P.patch P.support b.patchSize b.patchDegree
    b.probeSize b.probeDegree P.patchSize P.patchDegree P.probeSize P.probeDegree
  have hC (i) : Fintype.card (Supported.LevelPair d (Supported.dressedCells P.patch (P.support i))) ≤ b.channels :=
    Supported.dressedLevelPair_card_le P.patch (P.support i) b.cellDim b.dressedSize P.cellDim (hs i)
  let E := Supported.concreteExpansion P.parity P.patch P.support (fun _ x => x) P.op P.odd P.contraction hC
  have hH (a : p) : Fintype.card (Supported.Level d (P.patch a)) ≤ b.patchLevels := calc
    _ = ∏ k : P.patch a, Fintype.card (d k.val) := Fintype.card_pi
    _ ≤ ∏ _k : P.patch a, max 1 b.cellDim := Finset.prod_le_prod fun (k : P.patch a) _ =>
      (P.cellDim k.val).trans (le_max_right _ _)
    _ = (max 1 b.cellDim)^(P.patch a).card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (P.patchSize a)
  exact patchBounds E P.contraction Sum.inr_injective hH hs hd hg hΓ hmax σ hσ ht

end LocalPhaseModel
end FermionDephasing
