module

public import Renyi2.GapTransfer
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Scalar estimates for the fixed-volume-then-large-radius argument.
All volume thresholds may depend on the previously fixed radii. -/
@[expose] public section
noncomputable section
open Filter Topology
namespace Renyi2

/-- A geometric factor beats the power of the degree lost in increasing
the spatial range. Degree is chosen before radius and volume. -/
theorem exists_tail_degree {u q c C : ℝ} (_hu : 0 ≤ u) (hq₀ : 0 ≤ q) (hq : q < 1)
    (hc : 0 < c) (hC : 0 < C) {k : ℕ} (hk : 0 < k) :
    ∃ m : ℕ, (m+1 : ℕ)*q^m*C ≤ c/2 * ((↑(m+1 : ℕ) : ℝ)*k)^(-u) := by
  let D := ⌈1+u⌉₊
  have hD : 1+u ≤ (D : ℝ) := Nat.le_ceil _
  have hgeo := tendsto_pow_const_mul_const_pow_of_lt_one D hq₀ hq
  have hlim : Tendsto (fun m : ℕ => (2:ℝ)^D * ((m:ℝ)^D*q^m)*C*(k:ℝ)^u) atTop (𝓝 0) := by
    simpa using (((hgeo.const_mul ((2:ℝ)^D)).mul_const C).mul_const ((k:ℝ)^u))
  obtain ⟨m, hm, hm'⟩ := ((eventually_ge_atTop 1).and (hlim.eventually_lt_const (half_pos hc))).exists
  refine ⟨m, ?_⟩
  have hm₀ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hpos : 0 < ((m+1 : ℕ):ℝ)*k := by positivity
  rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hpos _),
    Real.mul_rpow (by positivity) (by positivity)]
  have hpow : ((m+1 : ℕ):ℝ)^(1+u) ≤ (2:ℝ)^D * (m:ℝ)^D := by
    calc
      _ ≤ ((m+1 : ℕ):ℝ)^(D:ℝ) := Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith) hD
      _ = ((m+1 : ℕ):ℝ)^D := Real.rpow_natCast _ _
      _ ≤ (2*(m:ℝ))^D := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
      _ = _ := mul_pow _ _ _
  rw [Real.rpow_add (by positivity), Real.rpow_one] at hpow
  calc
    _ = (((m+1:ℕ):ℝ)*((m+1:ℕ):ℝ)^u)*q^m*C*(k:ℝ)^u := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) hC.le)
      (Real.rpow_nonneg (by positivity) _)).trans_eq (by ring)
    _ ≤ _ := hm'.le

/-- Two-sided algebraic order at all sufficiently large integer radii. -/
def PowerTail (T : ℕ → ℝ) (β : ℝ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ R : ℕ in atTop,
    c * (R : ℝ)^(-β) ≤ T R ∧ T R ≤ K*(R : ℝ)^(-β)

/-- Fixed-radius convergence of the squared bare tail supplies eventual
bounds for its square root. No uniform-in-radius convergence is required. -/
theorem bare_tail_sqrt {p : ℕ → ℕ → ℝ} {T : ℕ → ℝ} {β : ℝ}
    (hn : ∀ L R, 0 ≤ p L R)
    (hlim : ∀ R, 0 < R → Tendsto (fun L => p L R ^ 2) atTop (𝓝 (T R)))
    (hb : PowerTail T β) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      c*(R : ℝ)^(-(β/2)) ≤ p L R ∧ p L R ≤ K*(R : ℝ)^(-(β/2)) := by
  obtain ⟨a,b,ha,hb,h⟩ := hb
  refine ⟨Real.sqrt (a/2), Real.sqrt (2*b), by positivity, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with R hR hpos
  have hr : 0 < (R:ℝ) := by exact_mod_cast hpos
  have hpow := Real.rpow_pos_of_pos hr (-β)
  have hl : a/2*(R:ℝ)^(-β) < T R := lt_of_lt_of_le (by nlinarith) hR.1
  have hu : T R < (2*b)*(R:ℝ)^(-β) := lt_of_le_of_lt hR.2 (by nlinarith)
  filter_upwards [(hlim R hpos).eventually_const_lt hl, (hlim R hpos).eventually_lt_const hu]
    with L hl' hu'
  have hsq : ((R:ℝ)^(-(β/2)))^2 = (R:ℝ)^(-β) := by
    rw [← Real.rpow_mul_natCast hr.le]; norm_num
  have h₁ := Real.sq_sqrt (show 0 ≤ a/2 by positivity)
  have h₂ := Real.sq_sqrt (show 0 ≤ 2*b by positivity)
  constructor <;> apply (sq_le_sq₀ (by first | exact hn _ _ | positivity)
    (by first | exact hn _ _ | positivity)).mp <;> simp only [mul_pow, hsq, h₁, h₂] <;> linarith

/-- Scalar absorption of the polynomial error in Eq. (gappedtailfinite).
The left and right bare tails are compared at the two fixed radii
`(m+1)*k*R` and `R` before letting the volume increase. -/
theorem fixed_degree_lower {p x : ℕ → ℕ → ℝ} {u q c C : ℝ} (hu : 0 ≤ u)
    (hq₀ : 0 ≤ q) (hq : q < 1) (hc : 0 < c) (hC : 0 < C) {k : ℕ} (hk : 0 < k)
    (hbare : ∀ᶠ R : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      c*(R:ℝ)^(-u) ≤ p L R ∧ p L R ≤ C*(R:ℝ)^(-u))
    (hcomp : ∀ m : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ R : ℕ, 0 < R → ∀ᶠ L : ℕ in atTop,
      p L ((m+1)*k*R) ≤ D*x L R + (m+1 : ℕ)*q^m*p L R) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ L : ℕ in atTop, a*(R:ℝ)^(-u) ≤ x L R := by
  obtain ⟨m, hm⟩ := exists_tail_degree hu hq₀ hq hc hC hk
  obtain ⟨D, hD, hd⟩ := hcomp m
  let n := (m+1)*k
  have hn : 0 < n := Nat.mul_pos (by omega) hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let a := c/2 * (n:ℝ)^(-u) / D
  refine ⟨a, by dsimp [a]; positivity, ?_⟩
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hbare
  filter_upwards [eventually_ge_atTop R₀, eventually_gt_atTop 0] with R hR hR'
  have hNR : R₀ ≤ n*R := hR.trans <| Nat.le_mul_of_pos_left _ hn
  filter_upwards [hR₀ R hR, hR₀ (n*R) hNR, hd R hR'] with L hb₁ hb₂ h
  have hlo := hb₂.1
  rw [Nat.cast_mul, Real.mul_rpow hn'.le (by positivity)] at hlo
  have herr := mul_le_mul_of_nonneg_left hb₁.2 (show 0 ≤ ((m+1:ℕ):ℝ)*q^m by positivity)
  have hscale : ((m+1:ℕ):ℝ)*q^m*C ≤ c/2*(n:ℝ)^(-u) := by simpa [n] using hm
  have herr' := mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg (Nat.cast_nonneg R) (-u))
  dsimp [a]
  rw [div_mul_eq_mul_div, div_le_iff₀ hD]
  change p L (n*R) ≤ _ at h
  linarith only [hlo, h, herr, herr']

end Renyi2
