import FermionDephasing.Proofs.Renyi1.Records.ExteriorMeasurement
import FermionDephasing.Proofs.Renyi1.Gaussian.FidelityChannel

/-! Physical comparison on one disjoint color. Independent Gaussian phases
factor over the anchor and target records after the common exterior measurement. -/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace FermionDephasing.Proofs.Renyi1

variable {n r k z a : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  [Fintype k] [DecidableEq k] [Fintype z] [DecidableEq z] [Fintype a] [DecidableEq a]
variable {M : ℕ} {β : Fin M → Type} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]

/-- The independent target records in a color. The initial reference can have
arbitrary dimension and can already contain an exterior measurement branch. -/
def targetPurification (q : (j : Fin M) → n → β j) (e : (j : Fin M) → β j → β j → ℂ)
    (u w : (j : Fin M) → β j) (W : Matrix r n ℂ) :=
  (BlockRecords.ofVectorsWithReference r e u w).purification q W Finset.univ.toList

/-- On a fixed exterior outcome, factorization of the independent kernel into
the physical anchor and target records identifies the transition fidelity. -/
theorem branch_target_fidelity (q0 : n → z) (qa : n → a)
    (q : (j : Fin M) → n → β j) (e : (j : Fin M) → β j → β j → ℂ)
    (u w : (j : Fin M) → β j) (ea : a → a → ℂ) (ua wa : a)
    (hea : ∀ x, ∑ t, star (ea x t) * ea x t = 1)
    (charges : n → k → ℝ) (g : ℝ)
    (factor : ∀ x y, q0 x = q0 y → phaseKernel charges (g • 1) x y =
      (∑ t, star (ea (qa x) t) * ea (qa y) t) *
        ∏ j, ∑ t, star (e j (q j x) t) * e j (q j y) t)
    (W : Matrix r n ℂ) (A : Matrix n n ℂ)
    (ha : ∀ x y, A x y ≠ 0 → qa x = ua ∧ qa y = wa) (v : z) :
    let V := W * labelProj q0 v
    let ρ := phaseChannel charges (g • 1) (Vᴴ * V)
    let P := targetPurification q e u w V
    rectangularTraceNorm (CFC.sqrt ρ * A * CFC.sqrt ρ) =
      rectangularTraceNorm (CFC.sqrt (Pᴴ * P) * A * CFC.sqrt (Pᴴ * P)) := by
  let V := W * labelProj q0 v
  let R := BlockRecords.ofVectorsWithReference r e u w
  let L := (Finset.univ : Finset (Fin M)).toList
  let P := R.purification q V L
  let E := fun x => recordEmbedding (n := R.Space L) (ea x)
  let U := appendRecord qa E P
  let c := fun (j : Fin M) (x y : β j) => ∑ t, star (e j x t) * e j y t
  let ca := fun x y => ∑ t, star (ea x t) * ea y t
  have hgram (j l x y) : (R.insert j l x)ᴴ * R.insert j l y = c j x y • 1 := recordEmbedding_gram _ _
  have hg : Uᴴ * U = phaseChannel charges (g • 1) (Vᴴ * V) := by
    rw [show Uᴴ * U = _ from appendRecord_gram qa E P ca (fun x y => recordEmbedding_gram _ _)]
    ext x y
    change ca (qa x) (qa y) * (Pᴴ * P) x y = phaseKernel charges (g • 1) x y * (Vᴴ * V) x y
    rw [show (Pᴴ * P) x y = _ from R.purification_gram q c hgram V x y L]
    have hv : Vᴴ * V = labelProj q0 v * (Wᴴ * W) * labelProj q0 v := by
      simp only [V, conjTranspose_mul, labelProj_adjoint, Matrix.mul_assoc]
    erw [hv]
    by_cases hx : q0 x = v <;> by_cases hy : q0 y = v
    · rw [factor x y (hx.trans hy.symm)]
      simp only [c, ca, L, Finset.prod_map_toList, mul_assoc]
    all_goals simp [labelProj, diagonal_mul, mul_diagonal, hx, hy]
  dsimp only
  change rectangularTraceNorm (CFC.sqrt (phaseChannel charges (g • 1) (Vᴴ*V)) * A *
    CFC.sqrt (phaseChannel charges (g • 1) (Vᴴ*V))) = _
  rw [← hg]
  apply appendRecord_endpoint_fidelity qa E P A ua wa ha
  all_goals rw [show (E _)ᴴ * E _ = _ from recordEmbedding_gram _ _, hea, one_smul]

/-- One common exterior projection suffices for all transitions in a color.
The covariance comparison is made on the unmeasured state. -/
theorem patchColorComparison (q0 : n → z) (qa : n → a)
    (q : (j : Fin M) → n → β j) (e : (j : Fin M) → β j → β j → ℂ)
    (u w : (j : Fin M) → β j) (ea : a → a → ℂ) (ua wa : a)
    (hea : ∀ x, ∑ t, star (ea x t) * ea x t = 1)
    (charges : n → k → ℝ) {g : ℝ} (hg : 0 ≤ g)
    {«Σ» : Matrix k k ℝ} (hCov : Matrix.PosSemidef «Σ») (hbound : «Σ» ≤ g • 1)
    (factor : ∀ x y, q0 x = q0 y → phaseKernel charges (g • 1) x y =
      (∑ t, star (ea (qa x) t) * ea (qa y) t) *
        ∏ j, ∑ t, star (e j (q j x) t) * e j (q j y) t)
    (W : Matrix r n ℂ) (A : Matrix n n ℂ)
    (hshift : FixedChargeShift charges A) (hp : PreservesLabel q0 A)
    (ha : ∀ x y, A x y ≠ 0 → qa x = ua ∧ qa y = wa) :
    let ρ := phaseChannel charges «Σ» (Wᴴ * W)
    rectangularTraceNorm (CFC.sqrt ρ * A * CFC.sqrt ρ) ≤
      ∑ v, let P := targetPurification q e u w (W * labelProj q0 v)
        rectangularTraceNorm (CFC.sqrt (Pᴴ * P) * A * CFC.sqrt (Pᴴ * P)) := by
  have hW := posSemidef_conjTranspose_mul_self W
  apply (fidelity_mono_covariance charges hCov hbound hW hshift).trans
  apply (fidelity_le_sum_branches q0 (phaseChannel_psd charges (PosSemidef.one.smul hg) hW) A hp).trans
  apply Finset.sum_le_sum
  intro v _
  rw [phaseChannel_branch]
  have hV : (W * labelProj q0 v)ᴴ * (W * labelProj q0 v) = labelProj q0 v * (Wᴴ*W) * labelProj q0 v := by
    simp only [conjTranspose_mul, labelProj_adjoint, Matrix.mul_assoc]
  rw [← hV]
  exact (branch_target_fidelity q0 qa q e u w ea ua wa hea charges g factor W A ha v).le

end FermionDephasing.Proofs.Renyi1
