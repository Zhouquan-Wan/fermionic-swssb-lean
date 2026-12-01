import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The single-site probability inequalities and sharp hopping constant in (S30)–(S33).
The probabilities may all carry the same unnormalized mass. -/
noncomputable section
namespace FermionDephasing.Proofs.Renyi2Spectrum

/-- The hopping constant in (S33), parametrized by the overlap κ = exp(-g). -/
def hoppingConstant (κ : ℝ) : ℝ :=
  if 1 ≤ 2*κ^2 then 1 else (2*κ*Real.sqrt (1-κ^2))⁻¹

/-- Binary Cauchy–Schwarz controls the expected local companion weight in (S30). -/
theorem siteFactor_le_mass {κ b d q : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1)
    (hbd : 0 ≤ b+d) (hq : 0 ≤ q) (hcs : q^2 ≤ κ^2*b*d) :
    κ*(b+d) + 2*κ⁻¹*q ≤ b+2*q+d := by
  have hc : 2*q ≤ κ*(b+d) := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg hk.le hbd)).mp
    nlinarith only [hcs, sq_nonneg (κ*(b-d))]
  have h := mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hc)
  field_simp [hk.ne']
  nlinarith only [h]

/-- Optimize the single-particle diagonal in (S32) over all possible site probabilities. -/
theorem hopping_site_le {κ b d q : ℝ} (hk : 0 < κ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hq : 0 ≤ q) (hcs : q^2 ≤ κ^2*b*d) :
    d + κ⁻¹^2 * q ≤ hoppingConstant κ * (b + 2*q + d) := by
  unfold hoppingConstant
  split_ifs with h
  · have hi : κ⁻¹^2 ≤ 2 := by
      rw [inv_pow, inv_le_iff_one_le_mul₀ (sq_pos_of_pos hk)]
      linarith
    linarith only [hb, mul_le_mul_of_nonneg_right hi hq]
  have hks : 0 < 1 - κ^2 := by linarith
  let s := Real.sqrt (1 - κ^2)
  let c := (2*κ*s)⁻¹
  have hs : 0 < s := Real.sqrt_pos.mpr hks
  have hss : s^2 = 1 - κ^2 := Real.sq_sqrt hks.le
  have hden : 0 < 2*κ*s := by positivity
  have hcone : 1 ≤ c := by
    apply (one_le_inv₀ hden).mpr
    apply (sq_le_sq₀ hden.le zero_le_one).mp
    nlinarith only [sq_nonneg (1 - 2*κ^2), congrArg (fun a : ℝ => 4*κ^2*a) hss]
  have hchar : (κ⁻¹^2 - 2*c)^2 * κ^2 = 4*c*(c-1) := by
    dsimp [c]
    field_simp [hk.ne', hs.ne']
    nlinarith only [hss]
  have hle : (κ⁻¹^2 - 2*c)*q ≤ c*b + (c-1)*d := by
    have hn : 0 ≤ c*b + (c-1)*d :=
      add_nonneg (mul_nonneg (zero_le_one.trans hcone) hb) (mul_nonneg (sub_nonneg.mpr hcone) hd)
    by_cases hz : (κ⁻¹^2 - 2*c)*q ≤ 0
    · exact hz.trans hn
    apply (sq_le_sq₀ (le_of_not_ge hz) hn).mp
    calc
      _ = (κ⁻¹^2-2*c)^2 * q^2 := mul_pow _ _ _
      _ ≤ (κ⁻¹^2-2*c)^2 * (κ^2*b*d) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = 4*c*(c-1)*b*d := by rw [← hchar]; ring
      _ ≤ _ := by nlinarith only [sq_nonneg (c*b-(c-1)*d)]
  change _ ≤ c * _
  linarith only [hle]

end FermionDephasing.Proofs.Renyi2Spectrum
