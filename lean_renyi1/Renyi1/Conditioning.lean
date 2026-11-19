import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

open scoped BigOperators

namespace Renyi1

noncomputable def rowL4 {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ j ∈ s, f j ^ 4) ^ (1 / 4 : ℝ)

theorem rowL4_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) : 0 ≤ rowL4 s f := by
  unfold rowL4
  positivity

private theorem root_fourth {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/4 : ℝ)) ^ (4 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem rowL4_fourth {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    rowL4 s f ^ 4 = ∑ j ∈ s, f j ^ 4 :=
  root_fourth (Finset.sum_nonneg fun _ _ => by positivity)

theorem rowL4_mono {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ j ∈ s, 0 ≤ f j) (h : ∀ j ∈ s, f j ≤ g j) : rowL4 s f ≤ rowL4 s g := by
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) _ (by norm_num)
  exact Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (hf j hj) (h j hj) _

theorem rowL4_smul {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ) (hp : 0 ≤ p) :
    rowL4 s (fun j => p * f j) = p * rowL4 s f := by
  unfold rowL4
  simp only [mul_pow, ← Finset.mul_sum]
  rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp]
  norm_num

/-- Finite Minkowski inequality for the row of nonnegative hopping norms. -/
theorem rowL4_sum_le {ι ζ : Type*} (s : Finset ι) (o : Finset ζ) (f : ζ → ι → ℝ)
    (hf : ∀ z ∈ o, ∀ j ∈ s, 0 ≤ f z j) :
    rowL4 s (fun j => ∑ z ∈ o, f z j) ≤ ∑ z ∈ o, rowL4 s (f z) := by
  classical
  induction o using Finset.induction_on with
  | empty => simp [rowL4]
  | @insert z o hz ih =>
    simp only [Finset.sum_insert hz]
    have hzpos := hf z (Finset.mem_insert_self z o)
    have hopos : ∀ w ∈ o, ∀ j ∈ s, 0 ≤ f w j :=
      fun w hw => hf w (Finset.mem_insert_of_mem hw)
    have h := Real.Lp_add_le_of_nonneg s (p := (4 : ℝ)) (by norm_num) hzpos
      (fun j hj => Finset.sum_nonneg fun w hw => hopos w hw j hj)
    exact (by simpa [rowL4] using h :
        rowL4 s (fun j => f z j + ∑ w ∈ o, f w j) ≤
          rowL4 s (f z) + rowL4 s (fun j => ∑ w ∈ o, f w j)).trans
      (by linarith [ih hopos])

/-- The Hellinger affinity of the two joint occupation subdistributions. -/
noncomputable def jointAffinity {ζ : Type*} (o : Finset ζ) (p₀ p₁ : ζ → ℝ) : ℝ :=
  ∑ z ∈ o, Real.sqrt (p₀ z * p₁ z)

/-- Conditional probabilities use ordinary real division, which assigns zero at zero mass. -/
theorem mass_mul_conditional_sd (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b) * Real.sqrt ((b/(a+b)) * (1-b/(a+b))) = Real.sqrt (a*b) := by
  by_cases hm : a + b = 0
  · have : a = 0 := by linarith
    have hbzero : b = 0 := by linarith
    simp [this, hbzero]
  have hmpos : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hm)
  have heq : b / (a+b) * (1-b/(a+b)) = a*b / (a+b)^2 := by field_simp; ring
  rw [heq, Real.sqrt_div (mul_nonneg ha hb), Real.sqrt_sq hmpos.le]
  field_simp

theorem jointAffinity_le {ζ : Type*} (o : Finset ζ) (p₀ p₁ : ζ → ℝ)
    (h₀ : ∀ z ∈ o, 0 ≤ p₀ z) (h₁ : ∀ z ∈ o, 0 ≤ p₁ z) :
    jointAffinity o p₀ p₁ ≤ Real.sqrt ((∑ z ∈ o, p₀ z) * (∑ z ∈ o, p₁ z)) := by
  unfold jointAffinity
  apply Real.le_sqrt_of_sq_le
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul o h₀ h₁
  intro z hz
  exact (Real.sq_sqrt (mul_nonneg (h₀ z hz) (h₁ z hz))).le

/-- Coefficient in the conditional row-norm inequality, in terms of the record overlap. -/
noncomputable def rowConstant (t : ℝ) : ℝ := (2 * Real.exp 1 / t^2) ^ (1/4 : ℝ)

theorem rowConstant_nonneg (t : ℝ) : 0 ≤ rowConstant t := by unfold rowConstant; positivity

theorem rowConstant_fourth (t : ℝ) : rowConstant t ^ 4 = 2 * Real.exp 1 / t ^ 2 :=
  root_fourth (by positivity)

theorem row_of_fourth {ι : Type*} (s : Finset ι) (f : ι → ℝ) {t v : ℝ}
    (ht : 0 < t) (hv : 0 ≤ v)
    (h : t ^ 2 * ∑ j ∈ s, f j ^ 4 ≤ 2 * Real.exp 1 * v ^ 2) :
    rowL4 s f ≤ rowConstant t * Real.sqrt v := by
  have hpow : rowL4 s f ^ 4 ≤ (rowConstant t * Real.sqrt v) ^ 4 := by
    rw [rowL4_fourth, mul_pow, rowConstant_fourth]
    rw [show Real.sqrt v ^ 4 = v ^ 2 by rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt hv]]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos ht)).2
    linarith only [h]
  exact le_of_not_gt fun H => (not_lt_of_ge hpow)
    (pow_lt_pow_left₀ H (mul_nonneg (rowConstant_nonneg _) (Real.sqrt_nonneg _)) (by decide))

/-- The finite conditional row estimate. The operator input is the triangle estimate on
the K-record and the unconditional estimate for each branch. -/
theorem condition_fourth {ι ζ : Type*} (s : Finset ι) (o : Finset ζ)
    (F : ι → ℝ) (Fz : ζ → ι → ℝ) (p₀ p₁ : ζ → ℝ) {t : ℝ} (ht : 0 < t)
    (hF : ∀ j ∈ s, 0 ≤ F j) (hFz : ∀ z ∈ o, ∀ j ∈ s, 0 ≤ Fz z j)
    (h₀ : ∀ z ∈ o, 0 ≤ p₀ z) (h₁ : ∀ z ∈ o, 0 ≤ p₁ z)
    (htri : ∀ j ∈ s, F j ≤ ∑ z ∈ o, (p₀ z + p₁ z) * Fz z j)
    (hbranch : ∀ z ∈ o, let n := p₁ z / (p₀ z + p₁ z)
      t ^ 2 * ∑ j ∈ s, Fz z j ^ 4 ≤ 2 * Real.exp 1 * (n * (1-n))^2) :
    t ^ 2 * ∑ j ∈ s, F j ^ 4 ≤ 2 * Real.exp 1 * (jointAffinity o p₀ p₁)^4 := by
  have hcond : rowL4 s F ≤ rowConstant t * jointAffinity o p₀ p₁ := by
    calc
      _ ≤ _ := rowL4_mono hF htri
      _ ≤ ∑ z ∈ o, rowL4 s (fun j => (p₀ z + p₁ z) * Fz z j) :=
        rowL4_sum_le s o _ fun z hz j hj => mul_nonneg (add_nonneg (h₀ z hz) (h₁ z hz)) (hFz z hz j hj)
      _ ≤ ∑ z ∈ o, rowConstant t * Real.sqrt (p₀ z * p₁ z) := by
        apply Finset.sum_le_sum
        intro z hz
        let m := p₀ z + p₁ z
        let n := p₁ z / m
        have hm : 0 ≤ m := add_nonneg (h₀ z hz) (h₁ z hz)
        have hn : 0 ≤ n := div_nonneg (h₁ z hz) hm
        have hn' : n ≤ 1 := by
          rcases hm.eq_or_lt with hzero | hpos
          · simp [n, ← hzero]
          · apply (div_le_iff₀ hpos).2
            dsimp [m]; linarith [h₀ z hz]
        rw [rowL4_smul _ _ _ hm]
        calc
          m * rowL4 s (Fz z) ≤ m * (rowConstant t * Real.sqrt (n*(1-n))) :=
            mul_le_mul_of_nonneg_left (row_of_fourth _ _ ht (mul_nonneg hn (sub_nonneg.2 hn')) (hbranch z hz)) hm
          _ = rowConstant t * (m * Real.sqrt (n*(1-n))) := by ring
          _ = _ := by rw [mass_mul_conditional_sd _ _ (h₀ z hz) (h₁ z hz)]
      _ = _ := (Finset.mul_sum ..).symm
  have hpow := pow_le_pow_left₀ (rowL4_nonneg _ _) hcond 4
  rw [rowL4_fourth, mul_pow, rowConstant_fourth] at hpow
  calc
    _ ≤ t^2 * (2 * Real.exp 1 / t^2 * jointAffinity o p₀ p₁ ^ 4) :=
      mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
    _ = _ := by field_simp [ht.ne']

end Renyi1
