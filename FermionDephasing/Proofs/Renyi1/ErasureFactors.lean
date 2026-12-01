import FermionDephasing.Proofs.Renyi1.TraceNorm

/-! Hermitian factors and trace-norm estimates for record erasure. -/

open scoped Matrix MatrixOrder ComplexOrder
open Matrix

noncomputable section
namespace Renyi1

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

namespace ErasureProof

theorem jordan_factors (H : Matrix n n ℂ) (hH : H.IsHermitian) :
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
theorem tr_insert (E : Matrix p n ℂ) (X : Matrix n n ℂ) (hE : Eᴴ * E = 1) :
    ((E * X) * (E * X)ᴴ).trace = (X * Xᴴ).trace := by
  rw [conjTranspose_mul, Matrix.mul_assoc E, ← Matrix.mul_assoc X,
    trace_mul_comm E, Matrix.mul_assoc, hE, Matrix.mul_one]

theorem erasure_scalar {q h m f t r : ℝ}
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


def doubled {m n : Type*} (A : Matrix m n ℂ) : Matrix (m ⊕ m) (n ⊕ n) ℂ :=
  fromBlocks A 0 0 A

def dilate (H : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks 0 H Hᴴ 0

omit [Fintype n] [DecidableEq n] in
theorem dilate_hermitian (H : Matrix n n ℂ) : (dilate H).IsHermitian := by
  change (dilate H)ᴴ = _
  simp [dilate, fromBlocks_conjTranspose]

private theorem diagBlock_pos (P Q : Matrix n n ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (fromBlocks P 0 0 Q).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (fromBlocks (CFC.sqrt P) 0 0 (CFC.sqrt Q))
  simpa [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_cfc_sqrt,
    CFC.sqrt_mul_sqrt_self _ hP.nonneg, CFC.sqrt_mul_sqrt_self _ hQ.nonneg] using h

set_option maxHeartbeats 800000 in
theorem trace_dilate (H : Matrix n n ℂ) :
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
theorem dilate_add (A B : Matrix n n ℂ) : dilate A + dilate B = dilate (A+B) := by
  simp [dilate, fromBlocks_add]

omit [Fintype p] [DecidableEq n] [DecidableEq p] in
theorem dilate_tag (E : Matrix p n ℂ) (A : Matrix n n ℂ) :
    doubled E * dilate A * (doubled E)ᴴ = dilate (E * A * Eᴴ) := by
  simp [doubled,dilate,fromBlocks_conjTranspose,fromBlocks_multiply,Matrix.mul_assoc]

end ErasureProof

end Renyi1
