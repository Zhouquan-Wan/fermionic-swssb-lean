import Renyi2.MatrixTail
import QICLean.Analysis.KroneckerOperatorNorm
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! A flat-top torus cutoff from overlapping indicator boxes. -/

noncomputable section

open Matrix Filter
open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology
namespace Renyi2

abbrev Cell (d L : ℕ) := Fin d → ZMod L
abbrev TorusSite (d L orb : ℕ) := Cell d L × Fin orb

def cellDist {d L : ℕ} (x y : Cell d L) : ℕ :=
  Finset.univ.sup fun μ => (x μ - y μ).valMinAbs.natAbs

def torusDist {d L orb : ℕ} (x y : TorusSite d L orb) := cellDist x.1 y.1

theorem cellDist_le {d L r : ℕ} (x y : Cell d L) :
    cellDist x y ≤ r ↔ ∀ μ, (x μ - y μ).valMinAbs.natAbs ≤ r := by
  simp [cellDist, Finset.sup_le_iff]

@[simp] theorem cellDist_self {d L : ℕ} (x : Cell d L) : cellDist x x = 0 := by
  simp [cellDist]

theorem cellDist_symm {d L : ℕ} (x y : Cell d L) : cellDist x y = cellDist y x := by
  unfold cellDist
  congr 1
  funext μ
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

theorem cellDist_triangle {d L : ℕ} (x y z : Cell d L) :
    cellDist x z ≤ cellDist x y + cellDist y z := by
  apply (cellDist_le _ _).mpr
  intro μ
  calc
    _ = ((x μ - y μ) + (y μ - z μ)).valMinAbs.natAbs := by rw [sub_add_sub_cancel]
    _ ≤ _ := ZMod.natAbs_valMinAbs_add_le _ _
    _ ≤ _ := Int.natAbs_add_le _ _
    _ ≤ _ := add_le_add ((cellDist_le x y).mp le_rfl μ) ((cellDist_le y z).mp le_rfl μ)

@[simp] theorem torusDist_self {d L orb : ℕ} (x : TorusSite d L orb) : torusDist x x = 0 :=
  cellDist_self _

theorem torusDist_triangle {d L orb : ℕ} (x y z : TorusSite d L orb) :
    torusDist x z ≤ torusDist x y + torusDist y z := cellDist_triangle _ _ _

private def intervalMod {L : ℕ} (r : ℕ) (x : ZMod L) : Finset (ZMod L) :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ)).image (fun n : ℤ => x + (n : ZMod L))

private theorem small_lift {L r : ℕ} [NeZero L] (hr : 2*r < L) {n : ℤ}
    (hn : n ∈ Finset.Icc (-(r : ℤ)) (r : ℤ)) : (n : ZMod L).valMinAbs = n := by
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩
  simp only [Finset.mem_Icc] at hn
  change -(L : ℤ) < n*2 ∧ n*2 ≤ L
  omega

private theorem interval_card {L r : ℕ} [NeZero L] (hr : 2*r < L) (x : ZMod L) :
    (intervalMod r x).card = 2*r+1 := by
  rw [intervalMod, Finset.card_image_of_injOn]
  · rw [Int.card_Icc]
    omega
  · intro m hm n hn he
    exact (small_lift hr hm).symm.trans ((congrArg ZMod.valMinAbs (add_left_cancel he)).trans
      (small_lift hr hn))

private theorem interval_mem {L r : ℕ} [NeZero L] (hr : 2*r < L) (x y : ZMod L) :
    y ∈ intervalMod r x ↔ (y-x).valMinAbs.natAbs ≤ r := by
  constructor
  · rintro hy
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
    rw [add_sub_cancel_left, small_lift hr hn]
    simp only [Finset.mem_Icc] at hn
    omega
  · intro h
    refine Finset.mem_image.mpr ⟨(y-x).valMinAbs, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · simp

private def periodicBox {d L : ℕ} (r : ℕ) (x : Cell d L) : Finset (Cell d L) :=
  Fintype.piFinset (fun μ => intervalMod r (x μ))

private theorem box_card {d L r : ℕ} [NeZero L] (hr : 2*r < L) (x : Cell d L) :
    (periodicBox r x).card = (2*r+1)^d := by
  simp [periodicBox, Fintype.card_piFinset, interval_card hr]

private theorem box_mem {d L r : ℕ} [NeZero L] (hr : 2*r < L) (x y : Cell d L) :
    y ∈ periodicBox r x ↔ cellDist y x ≤ r := by
  simp [periodicBox, Fintype.mem_piFinset, interval_mem hr, cellDist_le]

/-- Finite-range degree on a periodic multi-orbital lattice, uniformly in side length. -/
theorem torus_ball_card_le {d L orb : ℕ} [NeZero L] (i : TorusSite d L orb) (r : ℕ) :
    (Finset.univ.filter (fun j => torusDist i j ≤ r)).card ≤ (2*r+1)^d*orb := by
  classical
  by_cases hr : 2*r < L
  · have h : Finset.univ.filter (fun j => torusDist i j ≤ r) =
        (periodicBox r i.1) ×ˢ (Finset.univ : Finset (Fin orb)) := by
      apply Finset.ext
      intro p
      rw [Finset.mem_filter, Finset.mem_product]
      simp only [Finset.mem_univ, true_and, and_true, box_mem hr, torusDist]
      rw [cellDist_symm]
    simp [h, box_card hr]
  · calc
      _ ≤ Fintype.card (TorusSite d L orb) := Finset.card_le_univ _
      _ = L ^ d * orb := by simp [TorusSite, Cell, ZMod.card]
      _ ≤ _ := by gcongr; omega

section Indicator

variable {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]

/-- Fiberwise embedding by the unnormalized indicator of each finite set. -/
private def fiberIndicator (A : ι → Finset γ) : Matrix (ι × γ) ι ℂ :=
  fun p i => if p.1 = i ∧ p.2 ∈ A i then 1 else 0

private theorem indicator_sandwich (A B : ι → Finset γ) (M : Matrix ι ι ℂ) (i j : ι) :
    ((fiberIndicator A)ᴴ * (M ⊗ₖ (1 : Matrix γ γ ℂ)) * fiberIndicator B) i j =
      ((A i ∩ B j).card : ℂ) * M i j := by
  classical
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, fiberIndicator,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_and]
  simp [ite_mul, apply_ite, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, Finset.inter_comm]

private theorem indicator_gram (A : ι → Finset γ) :
    (fiberIndicator A)ᴴ * fiberIndicator A = diagonal (fun i => ((A i).card : ℂ)) := by
  ext i j
  have h := indicator_sandwich A A (1 : Matrix ι ι ℂ) i j
  by_cases he : i=j
  · subst j
    simpa [Matrix.one_kronecker_one] using h
  · simpa [he, Matrix.one_kronecker_one] using h

private theorem indicator_norm {A : ι → Finset γ} {m : ℕ} (h : ∀ i, (A i).card = m) :
    ‖fiberIndicator A‖ ≤ Real.sqrt m := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    have hz : fiberIndicator A = 0 := Subsingleton.elim _ _
    simp [hz]
  | inr hi =>
    have hid : (diagonal (fun _ : ι => (m : ℂ))) = (m : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hn := l2_opNorm_conjTranspose_mul_self (fiberIndicator A)
    rw [indicator_gram] at hn
    simp only [h, hid, norm_smul, norm_one, mul_one, Complex.norm_natCast] at hn
    have := Real.sq_sqrt (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    nlinarith [norm_nonneg (fiberIndicator A), Real.sqrt_nonneg (m : ℝ)]

end Indicator


private def boxSize (d r : ℕ) : ℕ := (2*r+1)^d

/-- The flat-top consists of the relative overlap of a large and small box.
Each orbital in a cell uses the same pair of boxes. -/
def periodicCutoff {d L orb : ℕ} [NeZero L] (s k : ℕ) (hk : 1 ≤ k)
    (hL : 2*((k+1)*s) < L) :
    SpatialCutoff (@torusDist d L orb) s ((2*k+1)*s) ((1+1/(k : ℝ))^d) := by
  classical
  let a := (k+1)*s
  let b := k*s
  have hab : b ≤ a := by dsimp [a,b]; gcongr; omega
  have ha : 2*a < L := hL
  have hb : 2*b < L := by omega
  let B (r : ℕ) (i : TorusSite d L orb) := periodicBox r i.1
  let m := boxSize d b
  let n := boxSize d a
  have hm : ∀ i, (B b i).card = m := fun i => box_card hb i.1
  have hn : ∀ i, (B a i).card = n := fun i => box_card ha i.1
  have hmp : 0 < m := by dsimp [m, boxSize]; positivity
  have hmn : m ≤ n := by dsimp [m,n,boxSize]; gcongr
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmp
  let coeff (i j : TorusSite d L orb) : ℝ := ((B a i ∩ B b j).card : ℝ) / m
  let cut (M : SiteMatrix (TorusSite d L orb)) : SiteMatrix (TorusSite d L orb) :=
    fun i j => (coeff i j : ℂ) * M i j
  have hnear (i j : TorusSite d L orb) (h : torusDist i j ≤ s) : coeff i j = 1 := by
    have hsub : B b j ⊆ B a i := by
      intro z hz
      have h1 := (box_mem hb j.1 z).mp hz
      apply (box_mem ha i.1 z).mpr
      have h2 := cellDist_triangle z j.1 i.1
      rw [cellDist_symm j.1 i.1] at h2
      change cellDist i.1 j.1 ≤ s at h
      dsimp [a,b] at *
      rw [Nat.add_mul]
      omega
    simp [coeff, Finset.inter_eq_right.mpr hsub, hm, hmr.ne']
  have hunit (i j : TorusSite d L orb) : 0 ≤ coeff i j ∧ coeff i j ≤ 1 := by
    refine ⟨by dsimp [coeff]; positivity, (div_le_one hmr).mpr ?_⟩
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans (hm j).le
  refine ⟨cut, ?_, ?_, ?_⟩
  · intro M i j h
    have hdis : Disjoint (B a i) (B b j) := by
      apply Finset.disjoint_left.mpr
      intro z hi hj
      have h1 := (box_mem ha i.1 z).mp hi
      have h2 := (box_mem hb j.1 z).mp hj
      have h3 := cellDist_triangle i.1 z j.1
      rw [cellDist_symm i.1 z] at h3
      change (2*k+1)*s < cellDist i.1 j.1 at h
      dsimp [a,b] at *
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at *
      omega
    simp [cut, coeff, Finset.disjoint_iff_inter_eq_empty.mp hdis]
  · intro M
    have hid : cut M = (m : ℂ)⁻¹ • ((fiberIndicator (B a))ᴴ *
        (M ⊗ₖ (1 : Matrix (Cell d L) (Cell d L) ℂ)) * fiberIndicator (B b)) := by
      ext i j
      simp [cut, coeff, indicator_sandwich, div_eq_mul_inv, mul_comm, mul_left_comm]
    rw [hid, norm_smul, norm_inv, Complex.norm_natCast]
    have hsa := indicator_norm hn
    have hsb := indicator_norm hm
    have hkb := Matrix.l2_opNorm_kronecker_one_le (κ := Cell d L) M
    have hprod : ‖(fiberIndicator (B a))ᴴ * (M ⊗ₖ (1 : Matrix (Cell d L) _ ℂ)) *
        fiberIndicator (B b)‖ ≤ Real.sqrt n * ‖M‖ * Real.sqrt m := by
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      gcongr
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose]
      gcongr
    have hsqr : Real.sqrt (n : ℝ) * Real.sqrt m ≤ n := by
      calc
        _ ≤ Real.sqrt n * Real.sqrt n := by gcongr
        _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hratio : (n:ℝ) / m ≤ (1+1/(k : ℝ))^d := by
      dsimp [n,m,boxSize,a,b]
      push_cast
      rw [← div_pow]
      gcongr
      have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt hk
      have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      field_simp
      nlinarith
    calc
      _ ≤ (m : ℝ)⁻¹ * (Real.sqrt n * ‖M‖ * Real.sqrt m) := by gcongr
      _ = (Real.sqrt n * Real.sqrt m) / m * ‖M‖ := by ring
      _ ≤ (n : ℝ)/m * ‖M‖ := by gcongr
      _ ≤ _ := by gcongr
  · intro M
    apply hsNorm_mono
    intro i j
    change ‖M i j - (coeff i j : ℂ) * M i j‖ ≤ ‖farPart torusDist s M i j‖
    by_cases h : s < torusDist i j
    · have hfactor : M i j - (coeff i j : ℂ) * M i j = ((1 - coeff i j : ℝ) : ℂ) * M i j := by
        simp [sub_mul]
      rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hunit i j).2)]
      simp only [farPart, h, ite_true]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hunit i j).1)
    · simp [hnear i j (le_of_not_gt h), farPart, h]

/-- The multiplier constants tend to one at fixed dimension. -/
theorem exists_periodicCutoff {d : ℕ} {q : ℝ} (hq : q < 1) :
    ∃ k : ℕ, 1 ≤ k ∧ (1 + 1 / (k : ℝ)) ^ d * q < 1 := by
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).add
    tendsto_one_div_add_atTop_nhds_zero_nat).pow d
  have ht' : Tendsto (fun k : ℕ => (1 + 1 / ((k:ℝ)+1))^d * q) atTop (𝓝 q) := by
    convert ht.mul_const q using 1; simp
  obtain ⟨k, hk⟩ := (ht'.eventually_lt_const hq).exists
  exact ⟨k+1, by omega, by simpa using hk⟩

end Renyi2
