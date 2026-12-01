import FermionDephasing.Proofs.Renyi1.Records.BlockExperiment
import FermionDephasing.Proofs.Renyi1.Records.BlockMaskMixed
import FermionDephasing.Proofs.Renyi1.Records.BlockMaskScale
import QICLean.Entropy.ConditionalEntropy

/-! Measurement entropy and the physical mixed-input row estimate for an
arbitrary purification and a finite family of disjoint elementary channels. -/

noncomputable section
open Matrix FermionDephasing.Proofs Renyi1
open scoped Matrix ComplexOrder MatrixOrder

namespace FermionDephasing.Proofs.Renyi1

variable {n a κ : Type} [Fintype n] [Fintype a] [Fintype κ]
  [DecidableEq n] [DecidableEq a] [DecidableEq κ]

/-- Total weight of a finite purification, including a projected branch. -/
def inputMass (W : Matrix a n ℂ) := (Wᴴ * W).trace.re

omit [DecidableEq n] [DecidableEq a] in
theorem inputMass_nonneg (W : Matrix a n ℂ) : 0 ≤ inputMass W :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self W).trace_nonneg).1

omit [DecidableEq n] [DecidableEq a] in
theorem inputMass_zero (W : Matrix a n ℂ) (h : inputMass W = 0) : W = 0 := by
  have e := (posSemidef_conjTranspose_mul_self W).eq_zero_of_re_trace_eq_zero h
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [e, Matrix.trace_zero])

omit [DecidableEq a] in
private theorem refPartition (q : n → κ) (W : Matrix a n ℂ) :
    ∑ x, (W * labelProj q x) * (W * labelProj q x)ᴴ = W * Wᴴ := by
  have h := BlockRecords.partition_spectator q W 1 (by
    intro x y h
    by_contra hq
    have he : x ≠ y := fun he => hq (congrArg q he)
    simp [Matrix.one_apply, he] at h)
  simpa using h

theorem inputMass_partition (q : n → κ) (W : Matrix a n ℂ) :
    ∑ x, inputMass (W * labelProj q x) = inputMass W := by
  have eq := congrArg (fun Z : Matrix a a ℂ => Z.trace.re) (refPartition q W)
  simpa only [inputMass, Matrix.trace_sum, Complex.re_sum, Matrix.trace_mul_comm _ (_ᴴ)] using eq

/-- Density matrix on a nonzero projected branch, with zero assigned to the
null branch. -/
def branchDensity (W : Matrix a n ℂ) : Matrix n n ℂ :=
  (inputMass W)⁻¹ • (Wᴴ * W)

theorem branchDensity_psd (W : Matrix a n ℂ) : (branchDensity W).PosSemidef :=
  (posSemidef_conjTranspose_mul_self W).smul (inv_nonneg.mpr (inputMass_nonneg W))

omit [DecidableEq n] [DecidableEq a] in
theorem branchDensity_trace (W : Matrix a n ℂ) (h : inputMass W ≠ 0) : (branchDensity W).trace = 1 := by
  have ht := (posSemidef_conjTranspose_mul_self W).trace_nonneg
  have he : ((inputMass W : ℝ) : ℂ) = (Wᴴ * W).trace :=
    Complex.ext (by rfl) ((Complex.nonneg_iff.mp ht).2)
  rw [branchDensity, Matrix.trace_smul, ← he, Complex.real_smul]
  push_cast
  exact inv_mul_cancel₀ (by exact_mod_cast h)

/-- Von Neumann entropy of the normalized system Gram matrix. -/
def inputEntropy (W : Matrix a n ℂ) := vonNeumannEntropy (branchDensity W) (branchDensity_psd W).isHermitian

theorem inputEntropy_nonneg (W : Matrix a n ℂ) : 0 ≤ inputEntropy W := by
  by_cases h : inputMass W = 0
  · simp [inputEntropy, branchDensity, h]
  · exact vonNeumannEntropy_nonneg_of_posSemidef_trace_one (branchDensity_psd W) (branchDensity_trace W h)

private theorem weighted_normalizedEntropy {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    let p := A.trace.re
    p * vonNeumannEntropy (p⁻¹ • A) (hA.isHermitian.smul (IsSelfAdjoint.all p⁻¹)) =
      vonNeumannEntropy A hA.isHermitian - Real.negMulLog p := by
  dsimp only
  by_cases h : A.trace.re = 0
  · obtain rfl := hA.eq_zero_of_re_trace_eq_zero h
    simp
  · rw [vonNeumannEntropy_real_smul A.trace.re⁻¹ hA.isHermitian]
    have hlog := Real.negMulLog_mul A.trace.re A.trace.re⁻¹
    rw [mul_inv_cancel₀ h, Real.negMulLog_one] at hlog
    field_simp [h] at hlog ⊢
    nlinarith

private theorem weighted_inputEntropy (W : Matrix a n ℂ) :
    inputMass W * inputEntropy W =
      vonNeumannEntropy (W * Wᴴ) (isHermitian_mul_conjTranspose_self W) - Real.negMulLog (W*Wᴴ).trace.re := by
  have h := weighted_normalizedEntropy (posSemidef_conjTranspose_mul_self W)
  dsimp only at h
  rw [vonNeumannEntropy_mul_comm Wᴴ W, Matrix.trace_mul_comm Wᴴ W] at h
  simpa only [inputMass, Matrix.trace_mul_comm Wᴴ W, inputEntropy, branchDensity] using h

/-- Measuring a label of arbitrary finite configuration space reduces normalized
system entropy on average. No tensor-factor labeling or positive branch-weight
assumption is needed. -/
theorem weighted_label_entropy (q : n → κ) (W : Matrix a n ℂ) :
    ∑ x, inputMass (W * labelProj q x) * inputEntropy (W * labelProj q x) ≤
      inputMass W * inputEntropy W := by
  have h := Entropy.sum_vonNeumannEntropy_sub_negMulLog_le
    (fun x => (W * labelProj q x) * (W * labelProj q x)ᴴ)
    (fun x => posSemidef_self_mul_conjTranspose (W * labelProj q x))
  rw [vonNeumannEntropy_congr (refPartition q W) _ (isHermitian_mul_conjTranspose_self W),
    refPartition q W] at h
  simpa only [weighted_inputEntropy] using h

private theorem branch_fidelity (W : Matrix a n ℂ) (A : Matrix n n ℂ) :
    rectangularTraceNorm (W * A * Wᴴ) / inputMass W =
      rectangularTraceNorm (CFC.sqrt (branchDensity W) * A * CFC.sqrt (branchDensity W)) := by
  let t : ℝ := (√(inputMass W))⁻¹
  have ht : t*t = (inputMass W)⁻¹ := by
    simp only [t, ← mul_inv, Real.mul_self_sqrt (inputMass_nonneg W)]
  have cg : ((t • W)ᴴ * (t • W)) = branchDensity W := by
    simp only [branchDensity, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ht]
  rw [← cg, _root_.Renyi1.purification_traceNorm]
  have prod : (t • W)*A*(t • W)ᴴ = ((inputMass W)⁻¹ : ℝ) • (W*A*Wᴴ) := by
    simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ht]
  rw [prod]
  have realComplex (x : ℝ) (B : Matrix a a ℂ) : x • B = (x : ℂ) • B := by ext; simp [Complex.real_smul]
  rw [realComplex, rectangularTraceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (inputMass_nonneg _)), div_eq_inv_mul]

variable {M : ℕ} {β : Fin M → Type} [∀ k, Fintype (β k)]
  [∀ k, DecidableEq (β k)] [∀ k, Nonempty (β k)]

private theorem conditional_label_entropy (q : (k : Fin M) → n → β k)
    (k : Fin M) (W : Matrix a n ℂ) :
    let b := fun l (U : Matrix a n ℂ) z => U * labelProj (q l) z
    ∑ x, BlockRecords.branchProbability b inputMass k W x *
      inputEntropy (b k W x) ≤ inputEntropy W := by
  classical
  let b := fun l (U : Matrix a n ℂ) z => U * labelProj (q l) z
  let p := BlockRecords.branchProbability b inputMass k W
  change (∑ x, p x * inputEntropy (b k W x)) ≤ inputEntropy W
  by_cases h : inputMass W = 0
  · obtain rfl := inputMass_zero W h
    simp [b, inputEntropy, branchDensity, inputMass]
  have hm : 0 < inputMass W := (inputMass_nonneg W).lt_of_ne (Ne.symm h)
  apply (mul_le_mul_iff_right₀ hm).mp
  simp only [Finset.mul_sum]
  have ent := weighted_label_entropy (q k) W
  apply le_trans _ ent
  apply Finset.sum_le_sum
  intro x _
  change inputMass W * ((if inputMass W = 0 then _ else inputMass _ / inputMass W) * _) ≤ _
  rw [ite_eq_right h]
  field_simp
  exact le_rfl

/-- Physical mixed-input reduction for disjoint elementary transitions. Given
the unrecorded entropy row estimate (Supplemental Lemma S2) for normalized
density matrices, independent local record dephasing costs only the explicit
finite-overlap prefactor. All measurement and shared-mask hypotheses follow
from the physical label projections and their Born probabilities. -/
theorem mixedRecordRow_of_entropyRow (R : BlockRecords (Fin M) β)
    (q : (k : Fin M) → n → β k) (A : Fin M → Matrix n n ℂ)
    (target : ∀ j x y, A j x y ≠ 0 → q j x = R.left j ∧ q j y = R.right j)
    (spectator : ∀ k j, k ≠ j → ∀ x y, A j x y ≠ 0 → q k x = q k y)
    (W : Matrix (R.Space []) n ℂ) (hn : inputMass W = 1)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (c : (k : Fin M) → β k → β k → ℂ) (δ : Fin M → ℝ)
    (hδ : ∀ k, 0 < δ k) (hscale : ∀ k, ε * (Fintype.card (β k) : ℝ)^2 ≤ δ k)
    (overlap : ∀ k x y, δ k ≤ ‖c k x y‖)
    (iso : ∀ k L x, (R.insert k L x)ᴴ * R.insert k L x = 1)
    (gram : ∀ k L x y, (R.insert k L x)ᴴ * R.insert k L y = c k x y • 1)
    (entropyRow : ∀ (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef), ρ.trace = 1 →
      ∀ T : Finset (Fin M), (∑ j ∈ T, rectangularTraceNorm (CFC.sqrt ρ * A j * CFC.sqrt ρ)^2) ≤
        1 + 2*√(2*(T.card : ℝ)*vonNeumannEntropy ρ hρ.isHermitian))
    (J : Finset (Fin M)) :
    let P := R.purification q W J.toList
    (∑ j ∈ J, rectangularTraceNorm (CFC.sqrt (Pᴴ*P) * A j * CFC.sqrt (Pᴴ*P))^4) ≤
      mixedMaskConstant ε * (1+√(M:ℝ)*inputEntropy W) := by
  classical
  let b := fun k (U : Matrix (R.Space []) n ℂ) z => U * labelProj (q k) z
  let base := fun (U : Matrix (R.Space []) n ℂ) j => U*A j*Uᴴ
  have comm k l U x y : b k (b l U y) x = b l (b k U x) y := by
    simp only [b, Matrix.mul_assoc, labelProj_comm (q l) y (q k) x]
  have rows (T : Finset (Fin M)) (U : Matrix (R.Space []) n ℂ) :
      (∑ j ∈ T, (rectangularTraceNorm (base U j)/inputMass U)^2) ≤
        1 + 2*√(2*(T.card : ℝ)*inputEntropy U) := by
    by_cases h : inputMass U = 0
    · simp only [h, div_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero]
      positivity
    · simpa only [base, branch_fidelity, inputEntropy] using
        entropyRow _ (branchDensity_psd U) (branchDensity_trace U h) T
  let f := fun j => rectangularTraceNorm (R.row b base J.toList W j)
  have bound := mixedRowScale J f hε (inputEntropy_nonneg W) (by
    intro r hr
    have h := R.mixedMask b base inputMass J hε₁ c δ hδ hscale overlap iso gram
      inputMass_nonneg (fun k U => inputMass_partition (q k) U)
      (fun U j h => by rw [inputMass_zero U h]; simp [base]) comm
      (fun k j U h => BlockRecords.partition_spectator (q k) U (A j) (spectator k j h))
      inputEntropy inputEntropy_nonneg (fun k U => conditional_label_entropy q k U) rows r hr W hn
    exact h)
  dsimp only
  simpa only [R.physical_fidelity q A target spectator, f, b, base] using bound

end FermionDephasing.Proofs.Renyi1
