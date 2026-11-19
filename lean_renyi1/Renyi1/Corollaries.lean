import Renyi1.Main
import Renyi1.Strength

noncomputable section
open scoped BigOperators
namespace Renyi1
variable {V : ℕ}

/-- Row norm with the coefficient expressed in the note's parameter g. -/
theorem row_norm_g {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ)
    (i : Fin V) (J K : Config V) (hi : i ∉ K) (hJi : i ∉ J) (hJK : Disjoint J K) :
    rowL4 J (F (Real.exp (-g/2)) ψ i) ≤
      ((2 * Real.exp 1)^(1/4 : ℝ) * Real.exp (g/4)) * affinity K ψ i := by
  rw [← rowConstant_exp]
  exact conditional_row_norm (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith))
    ψ i J K hi hJi hJK

theorem mean_correlation {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ψ : Config V → ℂ)
    (i : Fin V) (J K : Config V) (hi : i ∉ K) (hJi : i ∉ J) (hJK : Disjoint J K)
    (hJ : J.Nonempty) :
    (∑ j ∈ J, P t ψ i j) / J.card ≤
      (rowConstant t * affinity K ψ i) * (J.card : ℝ)^(-(1/4 : ℝ)) := by
  have h := (rowL4_mono (s := J) (fun j _ => P_nonneg t ψ i j)
    (fun j _ => P_le_F t ψ i j)).trans (conditional_row_norm ht ht' ψ i J K hi hJi hJK)
  exact (row_mean_le J (P t ψ i) (fun j _ => P_nonneg _ _ _ _) hJ).trans
    (mul_le_mul_of_nonneg_right h (by positivity))

theorem count_correlations {t ε : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hε : 0 < ε)
    (ψ : Config V → ℂ) (i : Fin V) (J K : Config V)
    (hi : i ∉ K) (hJi : i ∉ J) (hJK : Disjoint J K) :
    ((J.filter (fun j => ε < P t ψ i j)).card : ℝ) ≤
      (rowConstant t * affinity K ψ i / ε)^4 := by
  have h := (rowL4_mono (s := J) (fun j _ => P_nonneg t ψ i j)
    (fun j _ => P_le_F t ψ i j)).trans (conditional_row_norm ht ht' ψ i J K hi hJi hJK)
  exact (threshold_card_le J (P t ψ i) hε).trans
    (pow_le_pow_left₀ (div_nonneg (rowL4_nonneg _ _) hε.le)
      (div_le_div_of_nonneg_right h hε.le) 4)

end Renyi1
