import FermionDephasing.Proofs.Renyi1.FiniteOutcomeMask
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt

/-! Adaptive erasure probabilities bound the fourth moment of a fidelity row. -/

noncomputable section
open Renyi1
namespace FermionDephasing.Proofs.Renyi1

def mixedMaskConstant (ε : ℝ) := max (16/ε^2) (64*√2/ε)

private theorem product_complement {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) :
    1 - ∑ j ∈ s, a j ≤ ∏ j ∈ s, (1-a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk]
    have rest := Finset.sum_nonneg (s := s) fun j _ => (ha j).1
    nlinarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (ha k).2),
      mul_nonneg (ha k).1 rest]

/-- Choose each erasure rate proportional to the squared fidelity, so the
mask estimate controls the fourth moment even when the input entropy vanishes. -/
theorem mixedRowScale {M : ℕ} (J : Finset (Fin M))
    (F : Fin M → ℝ) {ε H : ℝ} (hε : 0 < ε) (hH : 0 ≤ H)
    (hmask : ∀ r : Fin M → ℝ, (∀ k, 0 ≤ r k ∧ r k < ε) →
      (∑ j ∈ J, maskWeight J.toList r ε j * F j^2) ≤
        1 + 2*√(2*(∑ j ∈ J, r j)*H)) :
    ∑ j ∈ J, F j^4 ≤ mixedMaskConstant ε * (1+√(M : ℝ)*H) := by
  let S := ∑ j ∈ J, F j^4
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  have hK : 0 ≤ mixedMaskConstant ε := (by positivity : 0 ≤ 16/ε^2).trans (le_max_left ..)
  rcases hS.eq_or_lt with hz | hs
  · change S ≤ _
    rw [← hz]
    positivity
  let d := √(2*S)
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd2 : d^2 = 2*S := Real.sq_sqrt (by positivity)
  let u := fun j => if j ∈ J then F j^2/d else 0
  have hu j : 0 ≤ u j := by dsimp [u]; split <;> positivity
  have total : ∑ j ∈ J, u j^2 = 1/2 := calc
    _ = ∑ j ∈ J, F j^4/d^2 := Finset.sum_congr rfl fun j hj => by simp only [u, ite_eq_left hj]; ring
    _ = S/d^2 := (Finset.sum_div ..).symm
    _ = _ := by rw [hd2]; field_simp
  have small j : u j^2 ≤ 1/2 := by
    by_cases hj : j ∈ J
    · exact (Finset.single_le_sum (fun i _ => sq_nonneg (u i)) hj).trans_eq total
    · simp [u, hj]
  let r := fun j => ε * u j
  have hr j : 0 ≤ r j ∧ r j < ε :=
    ⟨mul_nonneg hε.le (hu j), mul_lt_of_lt_one_right hε (by nlinarith only [small j, sq_nonneg (u j - 1)])⟩
  have factor j : (r j)^2/ε^2 = u j^2 := by dsimp [r]; field_simp
  have product (j) : 1/2 ≤ ∏ k ∈ J.erase j, (1 - (r k)^2/ε^2) := by
    simp_rw [factor]
    have sub := Finset.sum_le_sum_of_subset_of_nonneg (J.erase_subset j) (fun i _ _ => sq_nonneg (u i))
    have b := product_complement (J.erase j) (fun k => u k^2)
      (fun k => ⟨sq_nonneg _, (small k).trans (by norm_num)⟩)
    linarith only [b, sub, total]
  have weighted : ε*d/4 ≤ ∑ j ∈ J, maskWeight J.toList r ε j * F j^2 := calc
    _ = ε/(2*d)*S := by field_simp; nlinarith only [hd2]
    _ = ∑ j ∈ J, (r j/2)*F j^2 := by
      rw [show S = ∑ j ∈ J, F j^4 from rfl, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [r, u, ite_eq_left hj]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [maskWeight_toList J r ε hj]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left (product j) (hr j).1]
  have card : (J.card : ℝ) ≤ M := by exact_mod_cast J.card_le_univ.trans_eq (Fintype.card_fin _)
  have cs := sq_sum_le_card_mul_sum_sq (s := J) (f := u)
  rw [total] at cs
  have csum : (∑ j ∈ J, u j) ≤ √2*√(M : ℝ)/2 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), Real.sq_sqrt (Nat.cast_nonneg M)]
    linarith
  have rate : (∑ j ∈ J, r j) ≤ ε*(√2*√(M:ℝ)/2) := by
    rw [show (∑ j ∈ J, r j) = ε * ∑ j ∈ J, u j from (Finset.mul_sum ..).symm]
    exact mul_le_mul_of_nonneg_left csum hε.le
  let x := √(2*(∑ j ∈ J, r j)*H)
  have hx : x^2 = 2*(∑ j ∈ J, r j)*H :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => (hr j).1)) hH)
  have quad := pow_le_pow_left₀ (by positivity : 0 ≤ ε*d/4) (weighted.trans (hmask r hr)) 2
  change (ε*d/4)^2 ≤ (1+2*x)^2 at quad
  rw [div_pow, mul_pow, hd2] at quad
  have entropy := mul_le_mul_of_nonneg_right rate hH
  have raw : S ≤ 16/ε^2 + (64*√2/ε)*(√(M:ℝ)*H) := by
    field_simp
    nlinarith only [quad, hx, entropy, sq_nonneg (1-2*x), hε, hs]
  apply raw.trans
  rw [mul_add, mul_one]
  exact add_le_add (le_max_left _ _)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (Real.sqrt_nonneg _) hH))

end FermionDephasing.Proofs.Renyi1
