import QICLean.Analysis.RectangularTraceNorm
import QICLean.Algebra.MatrixAux
import Mathlib.Tactic

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Matrix

noncomputable section
namespace Renyi1

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- The real trace expression in the hopping matrix evaluated at a square root D. -/
def hoppingTrace (D A : Matrix n n ℂ) : ℝ := (D * A * D * Aᴴ).trace.re

theorem hoppingTrace_gram (D : Matrix n n ℂ) (c : ι → Matrix n n ℂ) (i j : ι) :
    hoppingTrace D ((c i)ᴴ * c j) =
      ((c i * D * (c i)ᴴ) * (c j * D * (c j)ᴴ)).trace.re := by
  unfold hoppingTrace
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have herr : D * ((c i)ᴴ * c j) * D * ((c j)ᴴ * c i) =
      (D * (c i)ᴴ * c j * D * (c j)ᴴ) * c i := by noncomm_ring
  rw [herr, trace_mul_comm _ (c i)]
  simp only [Matrix.mul_assoc]

theorem hoppingTrace_nonneg {D : Matrix n n ℂ} (hD : D.PosSemidef) (A : Matrix n n ℂ) :
    0 ≤ hoppingTrace D A := by
  unfold hoppingTrace
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hD.trace_mul_nonneg (by
    simpa only [Matrix.mul_assoc] using hD.mul_mul_conjTranspose_same A))).1

private theorem traceGram_psd [Fintype ι] (X : ι → Matrix n n ℂ)
    (hX : ∀ i, (X i).IsHermitian) :
    Matrix.PosSemidef (fun i j => ((X i * X j).trace).re : Matrix ι ι ℝ) := by
  let R : Matrix (n × n) ι ℝ := fun p i => (X i p.2 p.1).re
  let I : Matrix (n × n) ι ℝ := fun p i => (X i p.2 p.1).im
  have heq : (fun i j => ((X i * X j).trace).re : Matrix ι ι ℝ) = Rᴴ * R + Iᴴ * I := by
    ext i j
    change ((X i * X j).trace).re =
      (∑ p : n × n, star (R p i) * R p j) + (∑ p : n × n, star (I p i) * I p j)
    conv_lhs => rw [← (hX i).eq]
    simp [R, I, Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.mul_re,
      Fintype.sum_prod_type, Finset.sum_add_distrib, Complex.re_sum]
  rw [heq]
  exact (posSemidef_conjTranspose_mul_self R).add (posSemidef_conjTranspose_mul_self I)

/-- PSD holds jointly for every hopping row. -/
theorem hoppingMatrix_psd [Fintype ι] {D : Matrix n n ℂ} (hD : D.PosSemidef)
    (c : ι → Matrix n n ℂ) :
    Matrix.PosSemidef (fun i j => hoppingTrace D ((c i)ᴴ * c j) : Matrix ι ι ℝ) := by
  simp only [hoppingTrace_gram D c]
  exact traceGram_psd _ (fun i => (hD.mul_mul_conjTranspose_same (c i)).isHermitian)

/-- Operator-norm contraction for any annihilator from the same-site CAR. -/
theorem annihilator_norm_le_one {c : Matrix n n ℂ} (hc : c * cᴴ + cᴴ * c = 1) : ‖c‖ ≤ 1 := by
  have hcc : cᴴ * c ≤ 1 := by
    rw [← hc]
    exact le_add_of_nonneg_left (nonneg_iff_posSemidef.mpr (posSemidef_self_mul_conjTranspose _))
  have hbound := (CStarAlgebra.norm_le_one_iff_of_nonneg (cᴴ * c)
    (nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self _))).2 hcc
  change ‖star c * c‖ ≤ 1 at hbound
  rw [CStarRing.norm_star_mul_self] at hbound
  nlinarith [norm_nonneg c]

theorem hoppingTrace_le_norm (D A : Matrix n n ℂ) (hA : ‖A‖ ≤ 1) :
    hoppingTrace D A ≤ rectangularTraceNorm (D * A * D) := by
  have h := norm_trace_conjTranspose_mul_le_rectangularTraceNorm (D * A * D) A hA
  calc
    _ ≤ ‖((D * A * D) * Aᴴ).trace‖ := Complex.re_le_norm _
    _ = ‖((D * A * D)ᴴ * A).trace‖ := by
      rw [← norm_star]
      simp only [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
      rw [trace_mul_comm]
    _ ≤ _ := h

/-- The diagonal estimate uses the positive complement of the occupation effect. -/
theorem hoppingTrace_diag_le {D N : Matrix n n ℂ} (hD : D.IsHermitian) (hN : N.PosSemidef)
    (hNc : (1 - N).PosSemidef) : hoppingTrace D N ≤ ((D * D * N).trace).re := by
  have hDN : (D * N * D).PosSemidef := by simpa only [hD.eq] using hN.mul_mul_conjTranspose_same D
  have h := (Complex.nonneg_iff.mp (hDN.trace_mul_nonneg hNc)).1
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re] at h
  unfold hoppingTrace
  rw [hN.isHermitian.eq]
  have ht : (D * N * D).trace = (D * D * N).trace := by rw [trace_mul_comm _ D, Matrix.mul_assoc]
  linarith [congrArg Complex.re ht]

end Renyi1
