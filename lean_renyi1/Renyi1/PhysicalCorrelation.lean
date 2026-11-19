import Renyi1.TraceComparison
import Renyi1.Physical
import Renyi1.Occupation
import Renyi1.NoLRO

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Matrix
noncomputable section
namespace Renyi1

variable {V : ℕ}

theorem P_posSemidef (t : ℝ) (ψ : Config V → ℂ) : Matrix.PosSemidef (P t ψ) :=
  hoppingMatrix_psd (root_pos _ _) annih

theorem P_symmetric (t : ℝ) (ψ : Config V → ℂ) : Matrix.IsSymm (P t ψ) :=
  (P_posSemidef t ψ).isHermitian.isSymm

theorem P_nonneg (t : ℝ) (ψ : Config V → ℂ) (i j : Fin V) : 0 ≤ P t ψ i j :=
  hoppingTrace_nonneg (root_pos _ _) _

theorem hop_norm_le_one (i j : Fin V) : ‖hop i j‖ ≤ 1 := by
  have h (k : Fin V) : ‖annih k‖ ≤ 1 := annihilator_norm_le_one (by simpa using mixedCAR k k)
  calc
    _ ≤ ‖(annih i)ᴴ‖ * ‖annih j‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul (by change ‖star (annih i)‖ ≤ 1; rw [norm_star]; exact h i) (h j) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem P_le_F (t : ℝ) (ψ : Config V → ℂ) (i j : Fin V) :
    P t ψ i j ≤ F t ψ i j := hoppingTrace_le_norm _ _ (hop_norm_le_one _ _)

theorem F_nonneg (t : ℝ) (ψ : Config V → ℂ) (i j : Fin V) : 0 ≤ F t ψ i j :=
  rectangularTraceNorm_nonneg _

theorem P_trace_real (t : ℝ) (ψ : Config V → ℂ) (i j : Fin V) :
    (root t ψ * hop i j * root t ψ * (hop i j)ᴴ).trace.im = 0 :=
  hoppingTrace_real (root_pos t ψ) _

theorem F_sq_le_P {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ψ : Config V → ℂ)
    (hψ : mass ψ = 1) (i j : Fin V) : F t ψ i j ^ 2 ≤ P t ψ i j := by
  apply traceNorm_sq_le_hoppingTrace (root_pos t ψ)
  rw [root_sq ht ht', density_trace]
  exact hψ

theorem number_diagonal (i : Fin V) :
    hop i i = diagonal (fun X : Config V => if i ∈ X then (1 : ℂ) else 0) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext X
  rw [occupation_projection, mulVec_diagonal]
  split <;> simp

theorem P_diag_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ψ : Config V → ℂ) (i : Fin V) :
    P t ψ i i ≤ occupation ψ i := by
  have hc : (1 - hop i i).PosSemidef := by
    have hc : annih i * (annih i)ᴴ + hop i i = 1 := by simpa [hop] using mixedCAR i i
    rw [← hc, add_sub_cancel_right]
    exact posSemidef_self_mul_conjTranspose _
  have h := hoppingTrace_diag_le (root_pos t ψ).isHermitian
    (show (hop i i).PosSemidef from posSemidef_conjTranspose_mul_self _) hc
  refine h.trans_eq ?_
  rw [root_sq ht ht', number_diagonal]
  simp only [trace, diag, mul_diagonal, density_diag, Complex.re_sum, occupation]
  apply Finset.sum_congr rfl
  intro X _
  split <;> simp

end Renyi1
