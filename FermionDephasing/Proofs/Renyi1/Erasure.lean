import FermionDephasing.Proofs.Renyi1.ErasureFactors

/-! Binary erasure comparison with arbitrary (possibly complex) spectator matrices. -/

open scoped Matrix MatrixOrder ComplexOrder
open Matrix

noncomputable section
namespace Renyi1

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

private def catCols {m n : Type*} (A B : Matrix m n ℂ) : Matrix m (n ⊕ n) ℂ :=
  fun i ↦ Sum.elim (A i) (B i)

omit [Fintype p] [DecidableEq n] [DecidableEq p] in
private theorem cat_left (A B C D : Matrix p n ℂ) :
    catCols A B * (catCols C D)ᴴ = A * Cᴴ + B * Dᴴ := by
  ext x y
  simp [mul_apply, catCols, Fintype.sum_sum_type, conjTranspose_apply]

omit [Fintype n] [DecidableEq n] [DecidableEq p] in
private theorem cat_right (A B C D : Matrix p n ℂ) :
    (catCols A B)ᴴ * catCols C D = fromBlocks (Aᴴ * C) (Aᴴ * D) (Bᴴ * C) (Bᴴ * D) := by
  ext (x|x) (y|y) <;> rfl

open ErasureProof

/-- Quadratic erasure comparison for two Hermitian spectators, with the full
binary-record overlap as the coefficient. -/
theorem ErasureProof.binaryHermitianSquared (H0 H1 : Matrix n n ℂ)
    (h0 : H0.IsHermitian) (h1 : H1.IsHermitian)
    (E0 E1 : Matrix p n ℂ) {t : ℝ} (ht : 0 < t)
    (he0 : E0ᴴ * E0 = 1) (he1 : E1ᴴ * E1 = 1)
    (he01 : E0ᴴ * E1 = (t : ℂ) • (1 : Matrix n n ℂ)) :
    let q := traceNorm (E0 * H0 * E0ᴴ + E1 * H1 * E1ᴴ)
    let m := traceNorm H0 + traceNorm H1
    q^2 + t^2 * (m - traceNorm (H0 + H1))^2 ≤ m^2 := by
  obtain ⟨A,B,hAB,hAZ,hAT⟩ := jordan_factors H0 h0
  obtain ⟨C,D,hCD,hCZ,hCT⟩ := jordan_factors H1 h1
  let X := catCols A C
  let Y := catCols B D
  let X' := catCols (E0 * A) (E1 * C)
  let Y' := catCols (E0 * B) (E1 * D)
  have hplain : X * Xᴴ - Y * Yᴴ = H0 + H1 := by
    rw [← hAB, ← hCD]
    simp only [X,Y,cat_left]
    abel
  have htag : X' * X'ᴴ - Y' * Y'ᴴ = E0 * H0 * E0ᴴ + E1 * H1 * E1ᴴ := by
    rw [← hAB, ← hCD]
    simp only [X',Y',cat_left, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have he10 : E1ᴴ * E0 = (t : ℂ) • (1 : Matrix n n ℂ) := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, conjTranspose_one] using congrArg conjTranspose he01
  have hxy : X'ᴴ * Y' = (t : ℂ) • (Xᴴ * Y) := by
    simp only [X',Y',X,Y,cat_right, fromBlocks_smul, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc E0ᴴ E0, ← Matrix.mul_assoc E0ᴴ E1, ← Matrix.mul_assoc E1ᴴ E0,
      ← Matrix.mul_assoc E1ᴴ E1, he0, he1, he01, he10, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, hAZ, hCZ, smul_zero]
  have hmass : (X*Xᴴ).trace.re + (Y*Yᴴ).trace.re = traceNorm H0 + traceNorm H1 := by
    simp only [X,Y,cat_left,trace_add,Complex.add_re]
    linarith
  have hmass' : (X'*X'ᴴ).trace.re + (Y'*Y'ᴴ).trace.re = traceNorm H0 + traceNorm H1 := by
    simp only [X',Y',cat_left,trace_add,Complex.add_re, tr_insert _ _ he0, tr_insert _ _ he1]
    linarith
  have hl := gram_lower X Y (by simp)
  rw [hplain, hmass] at hl
  have hu := gram_upper X' Y'
  have hf : traceNorm ((t : ℂ) • (Xᴴ * Y)) = t * traceNorm (Xᴴ * Y) := by
    change rectangularTraceNorm _ = t * rectangularTraceNorm _
    rw [rectangularTraceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  rw [htag, hmass', hxy, hf] at hu
  have hsum := rectangularTraceNorm_add_le H0 H1
  have hdiff : 0 ≤ traceNorm H0 + traceNorm H1 - traceNorm (H0 + H1) := sub_nonneg.mpr hsum
  have hscaled := mul_le_mul_of_nonneg_left
    (show traceNorm H0 + traceNorm H1 - traceNorm (H0 + H1) ≤ 2 * traceNorm (Xᴴ * Y) by linarith) ht.le
  have hs := pow_le_pow_left₀ (mul_nonneg ht.le hdiff) hscaled 2
  dsimp only
  nlinarith only [hs, hu]

/-- Hermitian spectator version. The rectangular embeddings insert the two
record vectors; only their Gram matrices enter the proof. -/
theorem localErasureHermitian (H0 H1 : Matrix n n ℂ)
    (h0 : H0.IsHermitian) (h1 : H1.IsHermitian)
    (E0 E1 : Matrix p n ℂ) {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (hrt : r < t)
    (he0 : E0ᴴ * E0 = 1) (he1 : E1ᴴ * E1 = 1)
    (he01 : E0ᴴ * E1 = (t : ℂ) • (1 : Matrix n n ℂ)) :
    traceNorm (E0 * H0 * E0ᴴ + E1 * H1 * E1ᴴ) * √(1 - r^2/t^2) ≤
      (1-r) * (traceNorm H0 + traceNorm H1) + r * traceNorm (H0 + H1) := by
  have h := binaryHermitianSquared H0 H1 h0 h1 E0 E1 ht he0 he1 he01
  apply erasure_scalar (f := (traceNorm H0 + traceNorm H1 - traceNorm (H0 + H1))/2)
    ht hr hrt (add_nonneg (rectangularTraceNorm_nonneg H0) (rectangularTraceNorm_nonneg H1))
    (rectangularTraceNorm_add_le H0 H1) (by linarith)
  dsimp only at h
  nlinarith only [h]

/-- Binary erasure comparison for arbitrary complex spectator matrices
including singular matrices and completely overlapping records. -/
theorem localErasure (H0 H1 : Matrix n n ℂ) (E0 E1 : Matrix p n ℂ)
    {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (hrt : r < t)
    (he0 : E0ᴴ * E0 = 1) (he1 : E1ᴴ * E1 = 1)
    (he01 : E0ᴴ * E1 = (t : ℂ) • (1 : Matrix n n ℂ)) :
    traceNorm (E0 * H0 * E0ᴴ + E1 * H1 * E1ᴴ) * √(1 - r^2/t^2) ≤
      (1-r) * (traceNorm H0 + traceNorm H1) + r * traceNorm (H0 + H1) := by
  have h := localErasureHermitian (dilate H0) (dilate H1) (dilate_hermitian _)
    (dilate_hermitian _) (doubled E0) (doubled E1) ht hr hrt
    (by simp [doubled,fromBlocks_conjTranspose,fromBlocks_multiply,he0,fromBlocks_one])
    (by simp [doubled,fromBlocks_conjTranspose,fromBlocks_multiply,he1,fromBlocks_one])
    (by
      conv_rhs => rw [← fromBlocks_one (l := n) (m := n), fromBlocks_smul]
      simp [doubled,fromBlocks_conjTranspose,fromBlocks_multiply,he01])
  simp only [dilate_tag, dilate_add, trace_dilate] at h
  linarith

end Renyi1
