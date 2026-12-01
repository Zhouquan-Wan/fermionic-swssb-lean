import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

open scoped BigOperators

namespace Renyi1

noncomputable def rowL4 {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ j ∈ s, f j ^ 4) ^ (1 / 4 : ℝ)

theorem rowL4_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) : 0 ≤ rowL4 s f := by
  unfold rowL4
  positivity

theorem rowL4_fourth {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    rowL4 s f ^ 4 = ∑ j ∈ s, f j ^ 4 := by
  simpa only [rowL4, one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
    (x := ∑ j ∈ s, f j ^ 4) (n := 4) (by positivity) (by decide)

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

end Renyi1
