import Renyi1.Conditioning
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped BigOperators Topology
open Filter

namespace Renyi1

/-- Largest eigenvalue of a finite, nonempty, real symmetric matrix. -/
noncomputable def largestEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hP.eigenvalues

/-- Hölder on the target set, with its actual cardinality (also valid if it is empty). -/
theorem sum_le_card_three_quarters {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ≤ (s.card : ℝ) ^ (3/4 : ℝ) * rowL4 s f := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s
    (f := fun _ => (1 : ℝ)) (g := f)
    (p := (4/3 : ℝ)) (q := (4 : ℝ)) (by constructor <;> norm_num)
    (by simp) hf
  simpa [rowL4, show (1 : ℝ) / (4/3) = 3/4 by norm_num] using h

/-- The finite-set mean decays as the inverse fourth root of its cardinality. -/
theorem row_mean_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hs : s.Nonempty) :
    (∑ i ∈ s, f i) / s.card ≤ rowL4 s f * (s.card : ℝ)^(-(1/4:ℝ)) := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  calc
    _ ≤ ((s.card : ℝ)^(3/4:ℝ) * rowL4 s f) / s.card :=
      div_le_div_of_nonneg_right (sum_le_card_three_quarters _ _ hf) hc.le
    _ = _ := by rw [mul_comm, mul_div_assoc, ← Real.rpow_sub_one hc.ne']; norm_num

/-- Weak fourth-norm estimate for the number of entries above a positive threshold. -/
theorem threshold_card_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {ε : ℝ} (he : 0 < ε) :
    ((s.filter (fun j => ε < f j)).card : ℝ) ≤ (rowL4 s f / ε)^4 := by
  classical
  rw [div_pow, rowL4_fourth, le_div_iff₀ (pow_pos he _)]
  calc
    _ = ∑ j ∈ s.filter (fun j => ε < f j), ε ^ 4 := by simp
    _ ≤ ∑ j ∈ s.filter (fun j => ε < f j), f j ^ 4 := by
      apply Finset.sum_le_sum
      intro j hj
      exact pow_le_pow_left₀ he.le (Finset.mem_filter.mp hj).2.le _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ => by positivity)

/-- Apply Gershgorin to the actual maximal eigenvalue, then finite Hölder to its row. -/
theorem largestEigenvalue_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (hP : P.PosSemidef) (d a : ι → ℝ)
    (hpos : ∀ i j, 0 ≤ P i j) (hd : ∀ i, P i i ≤ d i)
    (hr : ∀ i, rowL4 (Finset.univ.erase i) (P i) ≤ a i) :
    0 ≤ largestEigenvalue hP.isHermitian ∧
    largestEigenvalue hP.isHermitian ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i => d i + (↑(Fintype.card ι - 1) : ℝ) ^ (3/4 : ℝ) * a i) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hP.isHermitian.eigenvalues
  change 0 ≤ Finset.univ.sup' _ _ ∧ Finset.univ.sup' _ _ ≤ _
  rw [hj]
  refine ⟨hP.eigenvalues_nonneg j, ?_⟩
  have heig : Module.End.HasEigenvalue P.toLin' (hP.isHermitian.eigenvalues j) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
    exact hP.isHermitian.eigenvalues_mem_spectrum_real j
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall, Real.dist_eq] at hi
  simp only [Real.norm_eq_abs, abs_of_nonneg (hpos _ _)] at hi
  have hholder := sum_le_card_three_quarters (Finset.univ.erase i) (P i) (fun k _ => hpos i k)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hholder
  apply Finset.le_sup'_of_le _ (Finset.mem_univ i)
  calc
    hP.isHermitian.eigenvalues j ≤ P i i + ∑ k ∈ Finset.univ.erase i, P i k := by
      linarith [(abs_le.mp hi).2]
    _ ≤ _ := add_le_add (hd i) (hholder.trans (mul_le_mul_of_nonneg_left (hr i) (by positivity)))

/-- Scalar limit with volumes following an arbitrary divergent sequence. -/
theorem tendsto_div_volume (V : ℕ → ℕ) (L : ℕ → ℝ) (C : ℝ)
    (hV : Tendsto V atTop atTop) (hL : ∀ n, 0 ≤ L n)
    (hupper : ∀ n, L n ≤ 1 + C * (V n : ℝ) ^ (3/4 : ℝ)) :
    Tendsto (fun n => L n / V n) atTop (𝓝 0) := by
  have hVR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hV
  have hlim₁ := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp hVR
  have hlim₄ := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hVR
  have hmaj : Tendsto (fun n => (V n : ℝ)^(-(1:ℝ)) + C * (V n : ℝ)^(-(1/4:ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hlim₁.add (hlim₄.const_mul C)
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (hL n) (Nat.cast_nonneg _)) _ hmaj
  filter_upwards [hV.eventually (eventually_ge_atTop 1)] with n hn
  have hp : 0 < (V n : ℝ) := by exact_mod_cast (show 0 < V n by omega)
  calc
    L n / V n ≤ (1 + C * (V n : ℝ)^(3/4 : ℝ)) / V n :=
      div_le_div_of_nonneg_right (hupper n) hp.le
    _ = _ := by
      rw [add_div, mul_div_assoc, Real.rpow_neg_one, one_div,
        ← Real.rpow_sub_one hp.ne', show (3/4:ℝ) - 1 = -(1/4) by norm_num]

/-- A uniform off-diagonal fourth norm for a sequence of PSD correlation matrices excludes
a macroscopic eigenvalue. The finite index types need not be related across volumes. -/
theorem noLRO_of_rowL4 {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, Nonempty (ι n)] (P : ∀ n, Matrix (ι n) (ι n) ℝ)
    (hP : ∀ n, (P n).PosSemidef) (C : ℝ) (hC : 0 ≤ C)
    (hV : Tendsto (fun n => Fintype.card (ι n)) atTop atTop)
    (hpos : ∀ n i j, 0 ≤ P n i j) (hd : ∀ n i, P n i i ≤ 1)
    (hr : ∀ n i, rowL4 (Finset.univ.erase i) (P n i) ≤ C) :
    Tendsto (fun n => largestEigenvalue (hP n).isHermitian / Fintype.card (ι n)) atTop (𝓝 0) := by
  have hb n := largestEigenvalue_le (P n) (hP n) (fun _ => 1) (fun _ => C) (hpos n) (hd n) (hr n)
  apply tendsto_div_volume _ _ C hV (fun n => (hb n).1)
  intro n
  apply (hb n).2.trans
  rw [Finset.sup'_le_iff]
  intro i _
  rw [mul_comm C]
  gcongr
  exact_mod_cast Nat.sub_le (Fintype.card (ι n)) 1

end Renyi1
