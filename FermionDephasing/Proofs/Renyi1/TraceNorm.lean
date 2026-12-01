import QICLean.Analysis.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNormPowerBound
import QICLean.Analysis.WeightedRectangular
import QICLean.Channel.UhlmannIsometry

/-! Schatten norm and unnormalized distinguishability bounds for Gram matrices. -/

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace Renyi1

abbrev traceNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) := Matrix.rectangularTraceNorm A

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem traceNorm_eq_trace_sqrt (A : Matrix n n ℂ) :
    traceNorm A = (CFC.sqrt (Aᴴ * A)).trace.re :=
  Matrix.rectangularTraceNorm_eq_re_trace_abs A

theorem norm_trace_le_traceNorm (A : Matrix n n ℂ) : ‖A.trace‖ ≤ traceNorm A := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := l2_opNorm_unitary_le_one (by simp)
  simpa only [mul_one, trace_conjTranspose, norm_star] using
    norm_trace_conjTranspose_mul_le_rectangularTraceNorm A 1 h1

theorem unitary_attains (A : Matrix n n ℂ) :
    ∃ U ∈ unitaryGroup n ℂ, ((Aᴴ * U).trace).re = traceNorm A := by
  obtain ⟨U, hU, h⟩ := exists_mem_unitaryGroup_trace_conjTranspose_mul_eq_trace_sqrt A
  exact ⟨U, hU, (congrArg Complex.re h).trans (traceNorm_eq_trace_sqrt A).symm⟩

omit [DecidableEq m] [DecidableEq n] in
private theorem hsSq_eq (X : Matrix m n ℂ) :
    frobeniusNormSq X = (Xᴴ * X).trace.re :=
  (trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq X).symm

/-- The elementary Schatten (2,2,1) product bound in squared form. -/
theorem traceNorm_mul_adjoint_sq (X Y : Matrix m n ℂ) :
    traceNorm (X * Yᴴ) ^ 2 ≤ frobeniusNormSq X * frobeniusNormSq Y := by
  obtain ⟨U, hU, hu⟩ := unitary_attains (X * Yᴴ)
  have hc := norm_trace_conjTranspose_mul_sq_le_frobeniusNormSq X (U * Y)
  rw [frobeniusNormSq_unitary_mul _ _ hU] at hc
  have heq : ((X * Yᴴ)ᴴ * U).trace = (Xᴴ * (U * Y)).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc Xᴴ U Y,
      trace_mul_cycle Xᴴ U Y]
  rw [heq] at hu
  exact (pow_le_pow_left₀ (rectangularTraceNorm_nonneg _)
    (hu.symm.le.trans (Complex.re_le_norm _)) 2).trans hc

/-- Unnormalized upper Fuchs--van de Graaf estimate for two prescribed
purification matrices. The columns can be redundant. -/
theorem gram_upper (X Y : Matrix m n ℂ) :
    traceNorm (X * Xᴴ - Y * Yᴴ) ^ 2 + 4 * traceNorm (Xᴴ * Y) ^ 2 ≤
      ((X * Xᴴ).trace.re + (Y * Yᴴ).trace.re) ^ 2 := by
  obtain ⟨U, hU, hu⟩ := unitary_attains (Xᴴ * Y)
  let A := X * U
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hA : A * Aᴴ = X * Xᴴ := by
    simp only [A, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]
  have hcross : (Yᴴ * A).trace.re = traceNorm (Xᴴ * Y) := by
    simpa only [A, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using hu
  have hrev : (Aᴴ * Y).trace.re = (Yᴴ * A).trace.re := by
    rw [← conjTranspose_conjTranspose (Aᴴ * Y), trace_conjTranspose]
    simp
  let Z := (A + Y) * (A - Y)ᴴ
  have hid : Z + Zᴴ = (2 : ℂ) • (X * Xᴴ - Y * Yᴴ) := by
    rw [← hA]
    simp only [Z, conjTranspose_mul, conjTranspose_sub, conjTranspose_add,
      conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.add_mul]
    module
  have hle := rectangularTraceNorm_add_le Z Zᴴ
  rw [hid, rectangularTraceNorm_smul, rectangularTraceNorm_conjTranspose] at hle
  norm_num at hle
  have hz : traceNorm (X * Xᴴ - Y * Yᴴ) ≤ traceNorm Z := by linarith
  have hs := (pow_le_pow_left₀ (rectangularTraceNorm_nonneg _) hz 2).trans
    (traceNorm_mul_adjoint_sq (A + Y) (A - Y))
  rw [hsSq_eq, hsSq_eq] at hs
  simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub, Complex.add_re, Complex.sub_re,
    hrev, hcross, trace_mul_comm Aᴴ A, trace_mul_comm Yᴴ Y, hA] at hs
  nlinarith only [hs]

/-- Unnormalized lower Fuchs--van de Graaf estimate. The dimension condition
is automatic for the concatenation of the two Jordan factors used below. -/
theorem gram_lower (X Y : Matrix m n ℂ) (hcard : Fintype.card m ≤ Fintype.card n) :
    (X * Xᴴ).trace.re + (Y * Yᴴ).trace.re - 2 * traceNorm (Xᴴ * Y) ≤
      traceNorm (X * Xᴴ - Y * Yᴴ) := by
  let B := X * Xᴴ
  let C := Y * Yᴴ
  have hB : B.PosSemidef := posSemidef_self_mul_conjTranspose X
  have hC : C.PosSemidef := posSemidef_self_mul_conjTranspose Y
  obtain ⟨K, hK, hx⟩ := exists_isIsometry_eq_mul_conjTranspose_of_mul_conjTranspose_eq
    X (CFC.sqrt B) (by rw [conjTranspose_cfc_sqrt, CFC.sqrt_mul_sqrt_self _ hB.nonneg]) hcard
  obtain ⟨L, hL, hy⟩ := exists_isIsometry_eq_mul_conjTranspose_of_mul_conjTranspose_eq
    Y (CFC.sqrt C) (by rw [conjTranspose_cfc_sqrt, CFC.sqrt_mul_sqrt_self _ hC.nonneg]) hcard
  have heq : traceNorm (Xᴴ * Y) = traceNorm (CFC.sqrt B * CFC.sqrt C) := by
    rw [show Xᴴ * Y = K * (CFC.sqrt B * CFC.sqrt C) * Lᴴ by
      conv_lhs => rw [hx, hy]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_cfc_sqrt, Matrix.mul_assoc]]
    exact rectangularTraceNorm_isometry_sandwich _ _ _ hK hL
  have hl := re_trace_add_sub_two_mul_re_trace_rpow_mul_rpow_le hB hC
    (s := 1 / 2) (by constructor <;> norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← CFC.sqrt_eq_rpow,
    ← CFC.sqrt_eq_rpow, trace_add, Complex.add_re, ← rectangularTraceNorm_eq_re_trace_abs] at hl
  have ht := (Complex.re_le_norm _).trans (norm_trace_le_traceNorm (CFC.sqrt B * CFC.sqrt C))
  change B.trace.re + C.trace.re - 2 * traceNorm (Xᴴ * Y) ≤ traceNorm (B - C)
  rw [heq]
  linarith

end Renyi1
