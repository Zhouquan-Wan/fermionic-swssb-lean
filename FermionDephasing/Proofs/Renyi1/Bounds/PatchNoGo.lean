import FermionDephasing.Proofs.Renyi1.Bounds.ColorExperiment
import FermionDephasing.Proofs.Renyi1.Records.BlockDisjointMixed
import FermionDephasing.Proofs.Renyi1.Bounds.ColorSpectrum

/-! The two bounds of Theorem S1 from the local operator expansion, with
explicit constants independent of the volume, number of patches and probes. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.Proofs.Renyi1

variable {n p site ι : Type} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  [DecidableEq site] {α : p → Type} [∀ a, Fintype (α a)] [∀ a, DecidableEq (α a)] [∀ a, Nonempty (α a)]
  {tag : p → site} {label : (a : p) → n → α a} {S : ι → Finset site} {O : ι → Matrix n n ℂ}
  {C H L B : ℕ} {g : ℝ} {Γ : Matrix (Sigma α) (Sigma α) ℝ}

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

def colorConstant (C H L : ℕ) (g : ℝ) :=
  ((C : ℝ)*C)^4 * mixedMaskConstant (patchEpsilon H L g)

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem patchBounds (E : LocalExpansion tag label S O C) (hO : ∀ i, ‖O i‖ ≤ 1)
    (htag : Function.Injective tag) (hH : ∀ a, Fintype.card (α a) ≤ H)
    (hL : ∀ i, (S i).card ≤ L) (hB : ∀ s, (univ.filter fun i => s ∈ S i).card ≤ B)
    (hg : 0 ≤ g) (hΓ : Γ.PosSemidef) (hmax : Γ ≤ g • 1)
    (σ : Matrix n n ℂ) (hσ : σ.PosSemidef) (ht : σ.trace = 1) :
    EntropyRenyiOneBounds (phaseChannel (patchCharges label) Γ σ) O (vonNeumannEntropy σ hσ.isHermitian)
      (((L*B+1 : ℕ) : ℝ)*(1+colorConstant C H L g)) := by
  let W := CFC.sqrt σ
  have hw : Wᴴ*W = σ := by
    rw [show Wᴴ = W from conjTranspose_cfc_sqrt _]
    exact CFC.sqrt_mul_sqrt_self _ hσ.nonneg
  have hm : inputMass W = 1 := by simp [inputMass, hw, ht]
  have hbranch : branchDensity W = σ := by simp [branchDensity, hm, hw]
  have hent : inputEntropy W = vonNeumannEntropy σ hσ.isHermitian := by unfold inputEntropy; congr 1
  have hc₀ : 0 ≤ mixedMaskConstant (patchEpsilon H L g) :=
    (by positivity : 0 ≤ 16/(patchEpsilon H L g)^2).trans (le_max_left _ _)
  have hn : 0 ≤ colorConstant C H L g := mul_nonneg (by positivity) hc₀
  let ρ := phaseChannel (patchCharges label) Γ σ
  apply entropyBounds_of_disjoint_colors S L B hL hB (phaseChannel_psd _ hΓ hσ)
    ((phaseChannel_trace ..).trans ht) O hO _ _ (vonNeumannEntropy_nonneg_of_posSemidef_trace_one hσ ht) hn
  intro i m _ j hinj ha hi hj
  let row : DisjointPatchRow S i j := ⟨hinj,ha,hi,hj⟩
  let f := fun (tu : Fin C × Fin C) (k : Fin m) => transitionNorm ρ ((E.unit i tu.1)ᴴ * E.unit (j k) tu.2)
  have he₀ := vonNeumannEntropy_nonneg_of_posSemidef_trace_one hσ ht
  have hb : 0 ≤ mixedMaskConstant (patchEpsilon H L g) * (1+Real.sqrt m * inputEntropy W) :=
    mul_nonneg hc₀ (by rw [hent]; positivity)
  have h := rowFourth_of_channels univ (fun k => fidelityMatrix ρ O i (j k)) f
    (fun _ _ => rectangularTraceNorm_nonneg _) (fun _ _ => rectangularTraceNorm_nonneg _)
    (fun k _ => expandPair ρ E i (j k)) hb (by
    intro tu
    obtain ⟨X⟩ := row.experiment E htag (fun k => hL (j k)) hH hg hΓ hmax W tu.1 tu.2
    have hc k := X.compareF k
    simp only [hw] at hc
    exact (mixedDisjointExteriorRow X.q0 X.q X.bath X.left X.right _ _ (units row E tu.1 tu.2)
      X.target X.spectator X.normalized (patchEpsilon_pos ..) (patchEpsilon_le_one H L hg) X.δ X.positive
      X.scale X.overlap W hm (f tu) (fun k => rectangularTraceNorm_nonneg _) hc))
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hent, colorConstant, mul_assoc] using h

end FermionDephasing.Proofs.Renyi1
