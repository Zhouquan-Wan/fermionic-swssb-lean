import Renyi1.TraceNorm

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

private theorem jordan_factors (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ U V : Matrix n n ℂ,
      U * Uᴴ - V * Vᴴ = H ∧ Uᴴ * V = 0 ∧
      (U * Uᴴ).trace.re + (V * Vᴴ).trace.re = traceNorm H := by
  let U := CFC.sqrt H⁺
  let V := CFC.sqrt H⁻
  have hU : U * Uᴴ = H⁺ := by
    simp only [U, conjTranspose_cfc_sqrt, CFC.sqrt_mul_sqrt_self _ (CFC.posPart_nonneg _)]
  have hV : V * Vᴴ = H⁻ := by
    simp only [V, conjTranspose_cfc_sqrt, CFC.sqrt_mul_sqrt_self _ (CFC.negPart_nonneg _)]
  have hUV := CFC.posPart_mul_negPart H
  rw [← hU, ← hV, self_mul_conjTranspose_mul_eq_zero, mul_self_mul_conjTranspose_eq_zero] at hUV
  refine ⟨U, V, ?_, hUV, ?_⟩
  · rw [hU, hV, CFC.posPart_sub_negPart _ (isSelfAdjoint_iff.mpr hH)]
  · rw [hU, hV, traceNorm, rectangularTraceNorm_eq_re_trace_abs,
      ← CFC.posPart_add_negPart _ (isSelfAdjoint_iff.mpr hH), trace_add, Complex.add_re]

omit [DecidableEq p] in
private theorem tr_insert (E : Matrix p n ℂ) (X : Matrix n n ℂ) (hE : Eᴴ * E = 1) :
    ((E * X) * (E * X)ᴴ).trace = (X * Xᴴ).trace := by
  rw [conjTranspose_mul, Matrix.mul_assoc E, ← Matrix.mul_assoc X,
    trace_mul_comm E, Matrix.mul_assoc, hE, Matrix.mul_one]

private theorem erasure_scalar {q h m f t r : ℝ}
    (ht : 0 < t) (hr : 0 ≤ r) (hrt : r < t) (hm : 0 ≤ m)
    (hhm : h ≤ m) (hl : m - 2 * f ≤ h)
    (hu : q ^ 2 + 4 * (t * f) ^ 2 ≤ m ^ 2) :
    q * √(1 - r ^ 2 / t ^ 2) ≤ (1 - r) * m + r * h := by
  let a := √(1 - r ^ 2 / t ^ 2)
  let b := r / t
  let d := t * (m-h)
  have hb : 0 ≤ b := div_nonneg hr ht.le
  have hb' : b ≤ 1 := (div_le_one ht).mpr hrt.le
  have hrad : 0 ≤ 1 - b ^ 2 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hb')]
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a,b] at *
    rw [← div_pow, Real.sq_sqrt hrad]
    ring
  have hd : 0 ≤ d := mul_nonneg ht.le (sub_nonneg.mpr hhm)
  have hcmp : d ≤ 2 * (t * f) := by
    dsimp [d]
    nlinarith [mul_nonneg ht.le (show 0 ≤ h - (m - 2 * f) by linarith)]
  have hd2 := pow_le_pow_left₀ hd hcmp 2
  have hcs : (q*a+d*b)^2 ≤ m^2 := by
    nlinarith only [sq_nonneg (q*b - d*a), hu, hd2,
      show (q^2+d^2)*(a^2+b^2) = q^2+d^2 by rw [hab, mul_one]]
  have hle : q*a+d*b ≤ m := le_of_sq_le_sq hcs hm
  have hdb : d*b = (m-h)*r := by dsimp [d,b]; field_simp
  rw [hdb] at hle
  linarith

/-- Hermitian spectator version. The rectangular embeddings insert the two
record vectors; only their Gram matrices enter the proof. -/
theorem localErasureHermitian (H0 H1 : Matrix n n ℂ)
    (h0 : H0.IsHermitian) (h1 : H1.IsHermitian)
    (E0 E1 : Matrix p n ℂ) {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (hrt : r < t)
    (he0 : E0ᴴ * E0 = 1) (he1 : E1ᴴ * E1 = 1)
    (he01 : E0ᴴ * E1 = (t : ℂ) • (1 : Matrix n n ℂ)) :
    traceNorm (E0 * H0 * E0ᴴ + E1 * H1 * E1ᴴ) * √(1 - r^2/t^2) ≤
      (1-r) * (traceNorm H0 + traceNorm H1) + r * traceNorm (H0 + H1) := by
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
  exact erasure_scalar ht hr hrt
    (add_nonneg (rectangularTraceNorm_nonneg H0) (rectangularTraceNorm_nonneg H1))
    (rectangularTraceNorm_add_le H0 H1) hl hu

private def doubled {m n : Type*} (A : Matrix m n ℂ) : Matrix (m ⊕ m) (n ⊕ n) ℂ :=
  fromBlocks A 0 0 A

private def dilate (H : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks 0 H Hᴴ 0

omit [Fintype n] [DecidableEq n] in
private theorem dilate_hermitian (H : Matrix n n ℂ) : (dilate H).IsHermitian := by
  change (dilate H)ᴴ = _
  simp [dilate, fromBlocks_conjTranspose]

private theorem diagBlock_pos (P Q : Matrix n n ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (fromBlocks P 0 0 Q).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (fromBlocks (CFC.sqrt P) 0 0 (CFC.sqrt Q))
  simpa [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_cfc_sqrt,
    CFC.sqrt_mul_sqrt_self _ hP.nonneg, CFC.sqrt_mul_sqrt_self _ hQ.nonneg] using h

set_option maxHeartbeats 800000 in
private theorem trace_dilate (H : Matrix n n ℂ) :
    traceNorm (dilate H) = 2 * traceNorm H := by
  let P := CFC.sqrt (H * Hᴴ)
  let Q := CFC.sqrt (Hᴴ * H)
  have hs : CFC.sqrt ((dilate H)ᴴ * dilate H) = fromBlocks P 0 0 Q := by
    apply CFC.sqrt_unique
    · simp [P,Q,dilate,fromBlocks_multiply,fromBlocks_conjTranspose,
        CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose H).nonneg,
        CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self H).nonneg]
    · exact (diagBlock_pos P Q (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (H * Hᴴ)))
        (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Hᴴ * H)))).nonneg
  have hP : P.trace.re = traceNorm H := by
    simpa only [P,traceNorm,conjTranspose_conjTranspose,rectangularTraceNorm_conjTranspose] using
      (traceNorm_eq_trace_sqrt Hᴴ).symm
  have hQ : Q.trace.re = traceNorm H := (traceNorm_eq_trace_sqrt H).symm
  rw [traceNorm_eq_trace_sqrt, hs]
  have he : (fromBlocks P 0 0 Q).trace = P.trace + Q.trace := by
    simp [Matrix.trace, Fintype.sum_sum_type, Matrix.diag]
  rw [he, Complex.add_re, hP, hQ]
  ring

omit [Fintype n] [DecidableEq n] in
private theorem dilate_add (A B : Matrix n n ℂ) : dilate A + dilate B = dilate (A+B) := by
  simp [dilate, fromBlocks_add]

omit [Fintype p] [DecidableEq n] [DecidableEq p] in
private theorem dilate_tag (E : Matrix p n ℂ) (A : Matrix n n ℂ) :
    doubled E * dilate A * (doubled E)ᴴ = dilate (E * A * Eᴴ) := by
  simp [doubled,dilate,fromBlocks_conjTranspose,fromBlocks_multiply,Matrix.mul_assoc]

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
