import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open scoped BigOperators

namespace Renyi1

/-- Optimize the site-dependent erasure probabilities. The mask estimate may hold on any
finite set, including the empty set. Sites whose fourth power vanishes are assigned rate zero. -/
theorem optimize_mask {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : ι → ℝ) (t v : ℝ) (ht : 0 < t) (hv : 0 ≤ v)
    (hmask : ∀ r : ι → ℝ, (∀ j ∈ s, 0 ≤ r j ∧ r j < t) →
      ∑ j ∈ s, r j * F j ^ 2 * ∏ k ∈ s.erase j, (1 - r k ^ 2 / t ^ 2) ≤ v) :
    t ^ 2 * ∑ j ∈ s, F j ^ 4 ≤ 2 * Real.exp 1 * v ^ 2 := by
  classical
  let S := ∑ j ∈ s, F j ^ 4
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  change t ^ 2 * S ≤ _
  rcases hS.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]
    positivity
  let d := Real.sqrt (2 * S)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hd2 : d ^ 2 = 2 * S := Real.sq_sqrt (by positivity)
  let u := fun j => F j ^ 2 / d
  let a := fun j => (1 + u j ^ 2)⁻¹
  let b := fun j => Real.sqrt (1 + u j ^ 2)
  let r := fun j => t * u j / b j
  have hu (j) : 0 ≤ u j := div_nonneg (sq_nonneg _) hd.le
  have ha (j) : 0 < a j := inv_pos.2 (by positivity)
  have hb (j) : 0 < b j := Real.sqrt_pos.2 (by positivity)
  have hb2 (j) : b j ^ 2 = 1 + u j ^ 2 := Real.sq_sqrt (by positivity)
  have hb1 (j) : 1 ≤ b j := by nlinarith [hb j, hb2 j, sq_nonneg (u j)]
  have hr (j) : 0 ≤ r j ∧ r j < t := by
    change 0 ≤ t * u j / b j ∧ t * u j / b j < t
    refine ⟨by positivity, (div_lt_iff₀ (hb j)).2 ?_⟩
    exact mul_lt_mul_of_pos_left (by nlinarith [hb2 j, hu j, hb j]) ht
  have hfrac (j) : 1 - r j ^ 2 / t ^ 2 = a j := by
    change 1 - (t * u j / b j) ^ 2 / t ^ 2 = (1 + u j ^ 2)⁻¹
    rw [← hb2]
    field_simp [ht.ne', (hb j).ne']
    nlinarith [hb2 j]
  have hcoef (j) : t * u j * a j ≤ r j := by
    change t * u j * (1 + u j ^ 2)⁻¹ ≤ t * u j / b j
    rw [← hb2, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (mul_nonneg ht.le (hu j)) (hb j)
      (by nlinarith [hb1 j, sq_nonneg (b j - 1)])
  have hsum : ∑ j ∈ s, u j ^ 2 = 1 / 2 := by
    calc
      ∑ j ∈ s, u j ^ 2 = ∑ j ∈ s, F j ^ 4 / d ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [u]
        ring
      _ = S / d ^ 2 := (Finset.sum_div ..).symm
      _ = 1 / 2 := by rw [hd2]; field_simp [hpos.ne']
  have hprod : Real.exp (-(1/2 : ℝ)) ≤ ∏ j ∈ s, a j := by
    calc
      Real.exp (-(1/2 : ℝ)) = ∏ j ∈ s, Real.exp (-(u j ^ 2)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib, hsum]
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le)
        intro j _
        change Real.exp (-(u j ^ 2)) ≤ (1 + u j ^ 2)⁻¹
        rw [Real.exp_neg]
        apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2
        linarith [Real.add_one_le_exp (u j ^ 2)]
  have htotal : (t * S / d) * (∏ k ∈ s, a k) ≤ v := by
    calc
      (t * S / d) * (∏ k ∈ s, a k)
          = ∑ j ∈ s, (t * u j * F j ^ 2) * ∏ k ∈ s, a k := by
              rw [← Finset.sum_mul]
              congr 1
              calc
                t * S / d = ∑ j ∈ s, t / d * F j ^ 4 := by
                  rw [← Finset.mul_sum]; dsimp [S]; ring
                _ = _ := by
                  apply Finset.sum_congr rfl
                  intro j _
                  dsimp [u]; ring
      _ ≤ ∑ j ∈ s, r j * F j ^ 2 * ∏ k ∈ s.erase j, (1 - r k ^ 2 / t ^ 2) := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [hfrac]
        rw [← s.mul_prod_erase _ hj]
        calc
          _ = (t * u j * a j) * F j ^ 2 * ∏ k ∈ s.erase j, a k := by ring
          _ ≤ _ := by
            gcongr
            exact hcoef j
      _ ≤ v := hmask r (fun j _ => hr j)
  have hlow : t * S / d * Real.exp (-(1/2 : ℝ)) ≤ v :=
    (mul_le_mul_of_nonneg_left hprod (by positivity)).trans htotal
  have hmul : t * S ≤ v * Real.exp (1/2 : ℝ) * d := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      div_le_iff₀ hd] at hlow
    exact hlow
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ t * S) hmul
  have he : Real.exp (1/2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [pow_two, ← Real.exp_add]; norm_num
  apply (le_of_mul_le_mul_right (a := S) _ hpos)
  calc
    t ^ 2 * S * S = (t * S) * (t * S) := by ring
    _ ≤ _ := hsq
    _ = (2 * Real.exp 1 * v ^ 2) * S := by
      calc
        _ = v ^ 2 * Real.exp (1/2 : ℝ) ^ 2 * d ^ 2 := by ring
        _ = _ := by rw [he, hd2]; ring

end Renyi1
