import FermionDephasing.Proofs.Renyi1.Bounds.ColorExperiment
import FermionDephasing.Proofs.Renyi1.Records.BlockDisjointMixed
import FermionDephasing.Proofs.Renyi1.Bounds.ColorSpectrum

/-! The local operator expansion yields row and spectral bounds with a constant
independent of the volume and the numbers of patches and probes. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.S1
open Proofs.Renyi1

/-- The common constant for the fourth-moment and normalized spectral bounds. -/
def constant (dCell ℓmax : ℕ) (gMax : ℝ) : ℝ :=
  let d := dBlk dCell ℓmax
  let ε := patchEpsilon d (ℓmax^2) gMax
  ((ellTilde ℓmax)^2 : ℕ) * (1 + (d : ℝ)^16 * mixedMaskConstant ε)

end FermionDephasing.S1

namespace FermionDephasing.Proofs.Renyi1

variable {n p site ι : Type} [Fintype n] [DecidableEq n] {α : p → Type}
  {tag : p → site} {label : (a : p) → n → α a} {S : ι → Finset site} {O : ι → Matrix n n ℂ}
  {C : ℕ}

private theorem units {M : ℕ} {i : ι} {j : Fin M → ι} (row : DisjointPatchRow S i j)
    (E : LocalExpansion tag label S O C) (t u : Fin C) :
    DisjointOddUnits (E.unit i t) (fun k => E.unit (j k) u) where
  anchor_nil := E.nilpotent i t
  anchor_bound := E.selfCap i t
  target_nil k := E.nilpotent (j k) u
  target_bound k := E.selfCap (j k) u
  anchor_cross k := E.cross i (j k) (row.apart k).symm (row.anchor k) t u
  target_cross k l h := E.cross (j k) (j l) (row.inj.ne h) (row.targets k l h) u u

private theorem expandPair (ρ : Matrix n n ℂ) (E : LocalExpansion tag label S O C) (i j : ι) :
    fidelityMatrix ρ O i j ≤ ∑ t : Fin C × Fin C, transitionNorm ρ ((E.unit i t.1)ᴴ * E.unit j t.2) :=
  channelFidelity_le_sum ρ (O i) (O j) (E.unit i) (E.unit j) (E.coeff i) (E.coeff j)
    (E.expansion i) (E.expansion j) (E.coeffNorm i) (E.coeffNorm j)

variable [Fintype p] [DecidableEq p] [DecidableEq site]
  [∀ a, Fintype (α a)] [∀ a, DecidableEq (α a)] [∀ a, Nonempty (α a)]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Combine the fourth-moment bounds for disjoint color classes.
Each probe expands into at most `dBlk^2` matrix units. -/
theorem patchBounds {dCell ℓmax : ℕ}
    (E : LocalExpansion tag label S O ((S1.dBlk dCell ℓmax)^2)) (hO : ∀ i, ‖O i‖ ≤ 1)
    (hTags : ∀ i, (univ.filter fun a => tag a ∈ S i).card ≤ ℓmax^2)
    (hDim : ∀ i, (∏ a ∈ univ.filter (fun a => tag a ∈ S i), Fintype.card (α a)) ≤ S1.dBlk dCell ℓmax)
    (hCell : 0 < dCell)
    (hSize : ∀ i, (S i).card ≤ S1.ellTilde ℓmax)
    (hInc : ∀ s, (univ.filter fun i => s ∈ S i).card ≤ S1.ellTilde ℓmax)
    (hZero : S1.ellTilde ℓmax = 0 → ∀ i, O i = 0)
    {gMax : ℝ} (hg : 0 ≤ gMax) {«Σ» : Matrix (Sigma α) (Sigma α) ℝ}
    (hCov : Matrix.PosSemidef «Σ») (hmax : «Σ» ≤ gMax • 1)
    (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosSemidef) (ht : ρ₀.trace = 1) :
    EntropyRenyiOneBounds (phaseChannel (patchCharges label) «Σ» ρ₀) O
      (vonNeumannEntropy ρ₀ hρ₀.isHermitian) (S1.constant dCell ℓmax gMax) := by
  let dBlk := S1.dBlk dCell ℓmax
  let ε := patchEpsilon dBlk (ℓmax^2) gMax
  have hd : 0 < dBlk := pow_pos hCell _
  let W := CFC.sqrt ρ₀
  have hw : Wᴴ*W = ρ₀ := by
    rw [show Wᴴ = W from conjTranspose_cfc_sqrt _]
    exact CFC.sqrt_mul_sqrt_self _ hρ₀.nonneg
  have hm : inputMass W = 1 := by simp [inputMass, hw, ht]
  have hent : inputEntropy W = vonNeumannEntropy ρ₀ hρ₀.isHermitian := by
    unfold inputEntropy
    congr 1
    simp [branchDensity, hm, hw]
  have hC₀ : 0 ≤ mixedMaskConstant ε :=
    (by positivity : 0 ≤ 16/ε^2).trans (le_max_left _ _)
  have hS₀ := vonNeumannEntropy_nonneg_of_posSemidef_trace_one hρ₀ ht
  let ρ := phaseChannel (patchCharges label) «Σ» ρ₀
  apply entropyBounds_of_disjoint_colors S (S1.ellTilde ℓmax) hSize hInc (phaseChannel_psd _ hCov hρ₀)
    ((phaseChannel_trace ..).trans ht) O hO hZero _ _ hS₀ (mul_nonneg (by positivity) hC₀)
  intro i m _ j hinj ha hi hj
  let row : DisjointPatchRow S i j := ⟨hinj, ha, hi, hj⟩
  let f := fun (tu : Fin (dBlk^2) × Fin (dBlk^2)) (k : Fin m) =>
    transitionNorm ρ ((E.unit i tu.1)ᴴ * E.unit (j k) tu.2)
  have hb : 0 ≤ mixedMaskConstant ε * (1+Real.sqrt m * inputEntropy W) :=
    mul_nonneg hC₀ (by rw [hent]; positivity)
  have h := rowFourth_of_channels univ (fun k => fidelityMatrix ρ O i (j k)) f
    (fun _ _ => rectangularTraceNorm_nonneg _) (fun _ _ => rectangularTraceNorm_nonneg _)
    (fun k _ => expandPair ρ E i (j k)) hb (by
    intro tu
    obtain ⟨X⟩ := row.experiment E (fun k => hTags (j k)) (fun k => hDim (j k)) hd
      hg hCov hmax W tu.1 tu.2
    have hc k := X.compareF k
    simp only [hw] at hc
    exact mixedDisjointExteriorRow X.q0 X.q X.bath X.left X.right _ _ (units row E tu.1 tu.2)
      X.target X.spectator X.normalized (patchEpsilon_pos _ hd _) (patchEpsilon_le_one _ hd hg)
      X.δ X.positive X.scale X.overlap W hm (f tu) (fun k => rectangularTraceNorm_nonneg _) hc)
  have hChannels : (((dBlk^2 : ℕ) : ℝ) * ((dBlk^2 : ℕ) : ℝ))^4 = (dBlk : ℝ)^16 := by
    push_cast
    ring
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hChannels, hent, mul_assoc] using h

end FermionDephasing.Proofs.Renyi1
