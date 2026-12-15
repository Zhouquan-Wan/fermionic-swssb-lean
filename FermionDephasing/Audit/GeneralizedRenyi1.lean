import FermionDephasing.GeneralizedRenyi1
import FermionDephasing.Audit.Check

open FermionDephasing

run_cmd do
  Audit.check #[``generalizedRenyi1]
    #[`FermionDephasing.Proofs.Renyi1.Onsite, `FermionDephasing.Proofs.Renyi1.HoppingBound]

open Matrix FermionDephasing.Proofs FermionDephasing.Proofs.Renyi1
open scoped MatrixOrder ComplexOrder

/-- Check that the public theorem specializes at zero input entropy to a
uniform fourth moment over the entire row, including its diagonal. -/
example {K : ℕ} {d : Fin K → Type} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    [∀ k, Nonempty (d k)] {p ι : Type} [Fintype p] [DecidableEq p]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {dCell ℓmax : ℕ}
    (model : LocalPhaseModel d p ι dCell ℓmax)
    {gMax : ℝ} (hg : 0 ≤ gMax) {«Σ» : Matrix model.PhaseIndex model.PhaseIndex ℝ}
    (hCov : Matrix.PosSemidef «Σ») (hmax : «Σ» ≤ gMax • 1)
    {ρ₀ : Matrix (Graded.Config d) (Graded.Config d) ℂ} (hρ₀ : ρ₀.PosSemidef) (ht : ρ₀.trace = 1)
    (hS : vonNeumannEntropy ρ₀ hρ₀.isHermitian = 0) (i : ι) :
    ∑ j, fidelityMatrix (model.state «Σ» ρ₀) model.probe i j ^ 4 ≤ S1.constant dCell ℓmax gMax := by
  simpa only [hS, mul_zero, add_zero, mul_one] using
    ((generalizedRenyi1 model hg hCov hmax ρ₀ hρ₀ ht).1 i).2

/-- Taking the maximum over rows preserves both fourth-moment inequalities. -/
example {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Matrix n n ℂ} {O : ι → Matrix n n ℂ} {S C : ℝ} (h : EntropyRenyiOneBounds ρ O S C) :
    let maxRow := fun (A : Matrix ι ι ℝ) => Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j, A i j ^ 4)
    maxRow (renyiOneMatrix ρ O) ≤ maxRow (fidelityMatrix ρ O) ∧
    maxRow (fidelityMatrix ρ O) ≤ C * (1 + Real.sqrt (Fintype.card ι) * S) := by
  constructor
  · exact Finset.sup'_le _ _ fun i _ => (h.1 i).1.trans
      (Finset.le_sup' (fun k => ∑ j, fidelityMatrix ρ O k j ^ 4) (Finset.mem_univ i))
  · exact Finset.sup'_le _ _ fun i _ => (h.1 i).2

/-- Audit the numerical witness independently of the names of its intermediate definitions. -/
example (dCell ℓmax : ℕ) (gMax : ℝ) :
    let ℓ := ℓmax + ℓmax^2 + ℓmax^3
    let D : ℝ := (dCell : ℝ) ^ (ℓmax + 2 * ℓmax^3)
    let ε := Real.exp (-((ℓmax : ℝ)^2) * gMax) / D^2
    S1.constant dCell ℓmax gMax =
      (ℓ : ℝ)^2 * (1 + D^16 * max (16 / ε^2) (64 * Real.sqrt 2 / ε)) := by
  simp [S1.constant, S1.ellTilde, S1.dBlk, patchEpsilon, mixedMaskConstant, Nat.cast_pow]
