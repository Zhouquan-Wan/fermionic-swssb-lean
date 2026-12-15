import FermionDephasing.Proofs.Renyi1.Bounds.PatchNoGo
import FermionDephasing.Proofs.Renyi1.Local.SupportedExpansion
import FermionDephasing.Proofs.Renyi1.Local.LocalModel

/-! Row and spectral bounds for local odd probes under correlated Gaussian dephasing. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing
open Proofs Proofs.Renyi1

namespace LocalPhaseModel
variable {K : ℕ} {d : Fin K → Type} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    [∀ k, Nonempty (d k)] {p ι : Type} [Fintype p] [DecidableEq p] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {dCell ℓmax : ℕ} (P : LocalPhaseModel d p ι dCell ℓmax)

/-- The full fourth-moment row and normalized spectral bounds use the entropy
of the input state before Gaussian dephasing. -/
theorem bounds {gMax : ℝ} (hg : 0 ≤ gMax) {«Σ» : Matrix P.PhaseIndex P.PhaseIndex ℝ}
    (hCov : Matrix.PosSemidef «Σ») (hmax : «Σ» ≤ gMax • 1)
    (ρ₀ : Matrix (Graded.Config d) (Graded.Config d) ℂ) (hρ₀ : ρ₀.PosSemidef) (ht : ρ₀.trace = 1) :
    EntropyRenyiOneBounds (P.state «Σ» ρ₀) P.probe (vonNeumannEntropy ρ₀ hρ₀.isHermitian)
      (S1.constant dCell ℓmax gMax) := by
  classical
  by_cases hD : 0 < dCell
  · obtain ⟨hs, hi, hb⟩ := dressedSupportBounds P.patch P.support ℓmax P.patchSize_le
      P.probeSize_le P.incidence_le
    have hBlock i := Supported.dressedBlockDimension_le (d := d) P.patch (P.support i) ℓmax
      hD P.cellDim_le (P.probeSize_le i) P.patchSize_le (hb i)
    have hC i : Fintype.card (Supported.LevelPair d (Supported.dressedCells P.patch (P.support i))) ≤
        (S1.dBlk dCell ℓmax)^2 := by
      rw [Fintype.card_prod, ← sq]
      exact Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right _
        (Finset.prod_pos fun _ _ => Fintype.card_pos)).trans (hBlock i)) 2
    have hDim i := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans (hBlock i)
    let E := Supported.concreteExpansion P.parity P.patch P.support (fun _ x => x)
      P.op P.odd P.contraction hC
    have hz (h : S1.ellTilde ℓmax = 0) (i : ι) : P.probe i = 0 := by
      apply P.probe_eq_zero_of_empty
      have := P.probeSize_le i
      unfold S1.ellTilde at h
      exact Finset.card_eq_zero.mp (by omega)
    exact patchBounds E P.contraction hb hDim hD hs hi hz hg hCov hmax ρ₀ hρ₀ ht
  · have hz (i : ι) : P.probe i = 0 := by
      apply P.probe_eq_zero_of_empty
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k _
      exact hD (Fintype.card_pos.trans_le (P.cellDim_le k))
    apply entropyBounds_zero _ _ hz _ _ (vonNeumannEntropy_nonneg_of_posSemidef_trace_one hρ₀ ht)
    have hC₀ (ε : ℝ) : 0 ≤ mixedMaskConstant ε :=
      (div_nonneg (by norm_num) (sq_nonneg ε)).trans (le_max_left ..)
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (mul_nonneg (by positivity) (hC₀ _)))

end LocalPhaseModel
end FermionDephasing
