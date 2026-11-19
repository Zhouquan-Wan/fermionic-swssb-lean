import Renyi1.HoppingRecords
import Renyi1.PhysicalCorrelation

open Matrix
open scoped Matrix MatrixOrder ComplexOrder BigOperators
noncomputable section
namespace Renyi1

/-- Taking the trace of all the spectator records forgets the recorded occupations. -/
theorem trace_recordSum {ι : Type} [Fintype ι] [DecidableEq ι]
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (L : List ι) (z : Finset ι → ℂ) :
    (recordSum t L z).trace = ∑ Y, z Y := by
  induction L generalizing z with
  | nil => simp [recordSum, recordVec, Matrix.trace, Matrix.diag]
  | cons k L ih =>
    have h (b : Bool) : (bitInjection (Register L.length) t b)ᴴ *
        bitInjection (Register L.length) t b = 1 := by simp [bitInjection_gram ht ht']
    rw [recordSum_split, trace_add]
    simp only [trace_mul_cycle (bitInjection _ t _) _ (bitInjection _ t _)ᴴ,
      h, Matrix.one_mul, ih, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro Y _
    cases bits Y k <;> simp

theorem expect_norm_le_F {V : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ψ : Config V → ℂ) {i j : Fin V} (hij : i ≠ j) : ‖expect ψ (hop i j)‖ ≤ F t ψ i j := by
  rw [← oneBody_eq_expect, F_eq_rowQ ht ht' ψ i j hij, rowQ, oneBody_eq_sum_coefficients,
    ← trace_recordSum ht ht' ((otherSites i).filter (· != j)) (hopCoefficient ψ i j)]
  exact norm_trace_le_traceNorm _

/-- Lower endpoint of the note's comparison (ends). -/
theorem expect_sq_le_P {V : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ψ : Config V → ℂ) (hψ : mass ψ = 1) {i j : Fin V} (hij : i ≠ j) :
    ‖expect ψ (hop i j)‖^2 ≤ P t ψ i j :=
  (pow_le_pow_left₀ (norm_nonneg _) (expect_norm_le_F ht ht' ψ hij) 2).trans
    (F_sq_le_P ht ht' ψ hψ i j)

end Renyi1
