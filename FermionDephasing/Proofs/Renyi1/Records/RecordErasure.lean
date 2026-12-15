import FermionDephasing.Proofs.Renyi1.ErasureFactors
import QICLean.Channel.PartialTraceBlocks

/-! Erasure of quantum records with a finite alphabet.
The embeddings insert the bath record on a finite spectator space. Their
pairwise scalar Gram matrices may have arbitrary complex phases. -/

noncomputable section
open Matrix Renyi1 Renyi1.ErasureProof
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace FermionDephasing.Proofs.Renyi1

variable {κ n p : Type} [Fintype κ] [Fintype n] [Fintype p]
  [DecidableEq κ] [DecidableEq n] [DecidableEq p]

private def pack (A : κ → Matrix p n ℂ) : Matrix p (κ × n) ℂ :=
  fun i a => A a.1 i a.2

omit [Fintype p] [DecidableEq κ] [DecidableEq n] [DecidableEq p] in
private theorem pack_mul_adjoint (A B : κ → Matrix p n ℂ) :
    pack A * (pack B)ᴴ = ∑ x, A x * (B x)ᴴ := by
  ext i j
  simp [pack, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]

private def block (M : Matrix (κ × n) (κ × n) ℂ) (x y : κ) : Matrix n n ℂ :=
  M.submatrix (fun i => (x,i)) (fun i => (y,i))

omit [Fintype κ] [Fintype n] [DecidableEq κ] [DecidableEq n] [DecidableEq p] in
private theorem pack_cross (A B : κ → Matrix p n ℂ) (x y : κ) :
    block ((pack A)ᴴ * pack B) x y = (A x)ᴴ * B y := rfl

private def includeBlock (x : κ) : Matrix (κ × n) n ℂ :=
  (1 : Matrix (κ × n) (κ × n) ℂ).submatrix (Equiv.refl _) (Prod.mk x)

private theorem includeBlock_isometry (x : κ) :
    (includeBlock (n := n) x)ᴴ * includeBlock (n := n) x = 1 := by
  rw [includeBlock, conjTranspose_submatrix, conjTranspose_one, mul_submatrix_one]
  change (1 : Matrix (κ × n) (κ × n) ℂ).submatrix (Prod.mk x) (Prod.mk x) = 1
  exact submatrix_one _ (fun _ _ h => congrArg Prod.snd h)

private theorem block_norm_le (M : Matrix (κ × n) (κ × n) ℂ) (x y : κ) :
    traceNorm (block M x y) ≤ traceNorm M := by
  have hcon (w : κ) : ‖(includeBlock (n := n) w)ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one (includeBlock_isometry w)
  have h := rectangularTraceNorm_mul_conjTranspose_le M (includeBlock (n := n) x)ᴴ (includeBlock (n := n) y)ᴴ
    (hcon x) (hcon y)
  rw [conjTranspose_conjTranspose] at h
  have heq : (includeBlock (n := n) x)ᴴ * M * includeBlock (n := n) y = block M x y := by
    simp only [includeBlock, conjTranspose_submatrix, conjTranspose_one,
      one_submatrix_mul, mul_submatrix_one]
    rfl
  simpa only [heq] using h

/-- Weighting each block by an overlap of magnitude at least `δ`
retains at least `δ / k²` of the trace norm for `k` labels. -/
private theorem recordOverlapNorm (M T : Matrix (κ × n) (κ × n) ℂ) (c : κ → κ → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hov : ∀ x y, δ ≤ ‖c x y‖)
    (hblock : ∀ x y, block T x y = c x y • block M x y) :
    δ * traceNorm M ≤ (Fintype.card κ : ℝ)^2 * traceNorm T := by
  classical
  have hxy (x y : κ) : δ * traceNorm (block M x y) ≤ traceNorm T := calc
    _ ≤ ‖c x y‖ * traceNorm (block M x y) :=
      mul_le_mul_of_nonneg_right (hov _ _) (rectangularTraceNorm_nonneg _)
    _ = traceNorm (c x y • block M x y) := (rectangularTraceNorm_smul _ _).symm
    _ ≤ _ := hblock x y ▸ block_norm_le T x y
  calc
    _ ≤ δ * (∑ x, ∑ y, traceNorm (block M x y)) :=
      mul_le_mul_of_nonneg_left (rectangularTraceNorm_le_sum_submatrix M) hδ
    _ = ∑ x, ∑ y, δ * traceNorm (block M x y) := by simp only [Finset.mul_sum]
    _ ≤ ∑ _x : κ, ∑ _y : κ, traceNorm T :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hxy x y
    _ = _ := by simp [sq, mul_assoc]

private theorem erasure_hermitian [Nonempty κ] (H : κ → Matrix n n ℂ)
    (hH : ∀ x, (H x).IsHermitian) (E : κ → Matrix p n ℂ)
    (c : κ → κ → ℂ) (hE : ∀ x, (E x)ᴴ * E x = 1)
    (hGram : ∀ x y, (E x)ᴴ * E y = c x y • (1 : Matrix n n ℂ))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (hscale : ε * (Fintype.card κ : ℝ)^2 ≤ δ)
    (hov : ∀ x y, δ ≤ ‖c x y‖) :
    let q := traceNorm (∑ x, E x * H x * (E x)ᴴ)
    let m := ∑ x, traceNorm (H x)
    let h := traceNorm (∑ x, H x)
    q^2 + ε^2 * (m-h)^2 ≤ m^2 := by
  classical
  choose A B hAB _horth htrace using fun x => jordan_factors (H x) (hH x)
  let X := pack A
  let Y := pack B
  let U := pack fun x => E x * A x
  let W := pack fun x => E x * B x
  have plain : X * Xᴴ - Y * Yᴴ = ∑ x, H x := by
    simp only [X, Y, pack_mul_adjoint, ← Finset.sum_sub_distrib, hAB]
  have tag : U * Uᴴ - W * Wᴴ = ∑ x, E x * H x * (E x)ᴴ := by
    rw [show U * Uᴴ = _ from pack_mul_adjoint _ _, show W * Wᴴ = _ from pack_mul_adjoint _ _,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← hAB x]
    simp only [conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  have mass : (X * Xᴴ).trace.re + (Y * Yᴴ).trace.re = ∑ x, traceNorm (H x) := by
    simp only [X, Y, pack_mul_adjoint, Matrix.trace_sum, Complex.re_sum,
      ← Finset.sum_add_distrib, htrace]
  have taggedMass : (U * Uᴴ).trace.re + (W * Wᴴ).trace.re = ∑ x, traceNorm (H x) := by
    simp only [U, W, pack_mul_adjoint, Matrix.trace_sum, Complex.re_sum,
      tr_insert _ _ (hE _), ← Finset.sum_add_distrib, htrace]
  have cross (x y : κ) : block (Uᴴ * W) x y = c x y • block (Xᴴ * Y) x y := by
    simp only [U, W, X, Y, pack_cross, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (E x)ᴴ (E y), hGram, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have bound := recordOverlapNorm (Xᴴ * Y) (Uᴴ * W) c hδ.le hov cross
  have kc : 0 < (Fintype.card κ : ℝ)^2 := by positivity
  have keep : ε * traceNorm (Xᴴ * Y) ≤ traceNorm (Uᴴ * W) := by
    apply (mul_le_mul_iff_right₀ kc).mp
    calc
      _ = (ε * (Fintype.card κ : ℝ)^2) * traceNorm (Xᴴ * Y) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hscale (rectangularTraceNorm_nonneg _)).trans bound
  have low := gram_lower X Y (by rw [Fintype.card_prod]; exact Nat.le_mul_of_pos_left _ Fintype.card_pos)
  rw [plain, mass] at low
  have up := gram_upper U W
  rw [tag, taggedMass] at up
  have hsum : traceNorm (∑ x, H x) ≤ ∑ x, traceNorm (H x) := rectangularTraceNorm_sum_le _ _
  have hdiff := mul_le_mul_of_nonneg_left
    (show (∑ x, traceNorm (H x)) - traceNorm (∑ x, H x) ≤ 2 * traceNorm (Xᴴ * Y) by linarith) hε
  have hscaled : ε * ((∑ x, traceNorm (H x)) - traceNorm (∑ x, H x)) ≤
      2 * traceNorm (Uᴴ * W) := by nlinarith only [hdiff, keep]
  have hs := pow_le_pow_left₀ (mul_nonneg hε (sub_nonneg.mpr hsum)) hscaled 2
  dsimp only
  nlinarith only [up, hs]

omit [Fintype κ] [Fintype n] [DecidableEq n] in
private theorem dilate_sum (s : Finset κ) (H : κ → Matrix n n ℂ) :
    ∑ x ∈ s, dilate (H x) = dilate (∑ x ∈ s, H x) := by
  induction s using Finset.induction_on with
  | empty => simp [dilate]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, dilate_add]

/-- Squared trace-norm bound for complex spectator matrices and record
overlaps. One may take `ε = δ / k²`, where `k` is the number of labels. -/
theorem recordErasureSquared [Nonempty κ] (H : κ → Matrix n n ℂ)
    (E : κ → Matrix p n ℂ) (c : κ → κ → ℂ)
    (hE : ∀ x, (E x)ᴴ * E x = 1)
    (hGram : ∀ x y, (E x)ᴴ * E y = c x y • (1 : Matrix n n ℂ))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (hscale : ε * (Fintype.card κ : ℝ)^2 ≤ δ)
    (hov : ∀ x y, δ ≤ ‖c x y‖) :
    let q := traceNorm (∑ x, E x * H x * (E x)ᴴ)
    let m := ∑ x, traceNorm (H x)
    let h := traceNorm (∑ x, H x)
    q^2 + ε^2 * (m-h)^2 ≤ m^2 := by
  have hh := erasure_hermitian (fun x => dilate (H x)) (fun _ => dilate_hermitian _)
    (fun x => doubled (E x)) c
    (fun x => by simp [doubled, fromBlocks_conjTranspose, fromBlocks_multiply, hE, fromBlocks_one])
    (fun x y => by
      conv_rhs => rw [← fromBlocks_one (l := n) (m := n), fromBlocks_smul]
      simp [doubled, fromBlocks_conjTranspose, fromBlocks_multiply, hGram])
    hδ hε hscale hov
  dsimp only at hh ⊢
  simp only [dilate_tag, dilate_sum, trace_dilate, ← Finset.mul_sum] at hh
  nlinarith only [hh]

/-- Compare the quantum record with a classical erasure mixture at any
rate `0 ≤ r < ε`. The two terms on the right represent the revealed
and erased branches of the classical record. -/
theorem recordErasure [Nonempty κ] (H : κ → Matrix n n ℂ)
    (E : κ → Matrix p n ℂ) (c : κ → κ → ℂ)
    (hE : ∀ x, (E x)ᴴ * E x = 1)
    (hGram : ∀ x y, (E x)ᴴ * E y = c x y • (1 : Matrix n n ℂ))
    {δ ε r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (hrε : r < ε)
    (hscale : ε * (Fintype.card κ : ℝ)^2 ≤ δ) (hov : ∀ x y, δ ≤ ‖c x y‖) :
    traceNorm (∑ x, E x * H x * (E x)ᴴ) * √(1 - r^2/ε^2) ≤
      (1-r) * (∑ x, traceNorm (H x)) + r * traceNorm (∑ x, H x) := by
  let m := ∑ x, traceNorm (H x)
  let h := traceNorm (∑ x, H x)
  have bound := recordErasureSquared H E c hE hGram hδ (hr.trans hrε.le) hscale hov
  apply erasure_scalar (f := (m-h)/2) (hr.trans_lt hrε) hr hrε
    (Finset.sum_nonneg fun x _ => rectangularTraceNorm_nonneg (H x))
    (rectangularTraceNorm_sum_le Finset.univ H) (by dsimp [m, h]; linarith)
  dsimp only [m,h]
  dsimp only at bound
  nlinarith only [bound]

end FermionDephasing.Proofs.Renyi1
