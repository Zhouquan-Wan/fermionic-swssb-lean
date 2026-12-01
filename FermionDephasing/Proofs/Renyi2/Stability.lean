import FermionDephasing.Proofs.Renyi2.LatticeModes
import FermionDephasing.Proofs.Renyi2.TailRates
import FermionDephasing.Proofs.Renyi2.Reweight

/-! Two-sided transfer on periodic lattices. The inverse Gram estimate is
uniform over the sampled fields, whose laws can vary with the volume. -/
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Renyi2

private theorem all_positive_bare_upper {p : ℕ → ℕ → ℝ} (hp : ∀ L R, p L R ≤ 1)
    {u b : ℝ} (hu : 0 ≤ u)
    (hb : ∀ᶠ R : ℕ in atTop, ∀ᶠ L : ℕ in atTop, p L R ≤ b*(R:ℝ)^(-u)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℕ, 0 < s → ∀ᶠ L : ℕ in atTop, p L s ≤ C*(s:ℝ)^(-u) := by
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp hb
  let C := max (max 1 b) ((s₀:ℝ)^u)
  refine ⟨C,(le_max_left 1 b).trans (le_max_left _ _), fun s hs => ?_⟩
  by_cases h : s₀ ≤ s
  · filter_upwards [hs₀ s h] with L hL
    exact hL.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · apply Eventually.of_forall
    intro L
    apply (hp L s).trans
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hs) u), one_mul]
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast le_of_not_ge h) hu).trans
      (le_max_right _ _)

/-- Taking square roots preserves eventual two-sided power bounds. -/
theorem bare_sqrt_of_eventual {p : ℕ → ℕ → ℝ} {β : ℝ} (hn : ∀ n R, 0 ≤ p n R)
    (hh : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      a*(R:ℝ)^(-β) ≤ (p n R)^2 ∧ (p n R)^2 ≤ b*(R:ℝ)^(-β)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      a*(R:ℝ)^(-(β/2)) ≤ p n R ∧ p n R ≤ b*(R:ℝ)^(-(β/2)) := by
  obtain ⟨a,b,ha,hb,h⟩ := hh
  refine ⟨Real.sqrt a,Real.sqrt b,Real.sqrt_pos.mpr ha,Real.sqrt_pos.mpr hb,?_⟩
  filter_upwards [h] with R hR
  filter_upwards [hR] with n h
  have hsq : ((R:ℝ)^(-(β/2)))^2 = (R:ℝ)^(-β) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  constructor <;> apply (sq_le_sq₀ (by first | exact hn _ _ | positivity)
    (by first | exact hn _ _ | positivity)).mp
  · simpa only [mul_pow,Real.sq_sqrt ha.le,hsq] using h.1
  · simpa only [mul_pow,Real.sq_sqrt hb.le,hsq] using h.2

/-- A power-law upper bound survives a uniformly contracting, range-zero field reweighting. -/
theorem spatial_tail_upper {d : ℕ} {ι : ℕ → Type}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    (dist : (n : ℕ) → ι n → ι n → ℕ)
    (self : ∀ n i, dist n i i = 0)
    (triangle : ∀ n i j l, dist n i l ≤ dist n i j + dist n j l)
    (cutoff : ∀ n s k, 1 ≤ k → 2*((k+1)*s) < n+1 →
      SpatialCutoff (dist n) s ((2*k+1)*s) ((1+1/(k : ℝ))^d))
    (P : (n : ℕ) → SiteMatrix (ι n)) (T : ℕ → ℕ → ℝ)
    {β ε : ℝ} (hβ : 0 < β) (hε₀ : 0 ≤ ε) (hε : ε < 1)
    (hnorm : ∀ n, ‖P n‖ ≤ 1)
    (hupper : ∀ n R (b : ℝ), 0 ≤ b →
      (∀ E M : SiteMatrix (ι n), ‖E‖ ≤ ε → InRange (dist n) 0 E →
        M = P n + (P n*E)*M → tailNorm (dist n) R M ≤ b) → T n R ≤ b^2)
    (hbare : ∃ b : ℝ, ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      tailNorm (dist n) R (P n) ≤ b*(R:ℝ)^(-(β/2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop, T n R ≤ C*(R:ℝ)^(-β) := by
  let p (n R : ℕ) := tailNorm (dist n) R (P n)
  let u := β/2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  obtain ⟨b,hp⟩ := hbare
  obtain ⟨k,hk,hkq⟩ := exists_periodicCutoff (d := d) hε
  let K := (1+1/(k:ℝ))^d
  let w := 2*k+1
  have hK : 1 ≤ K := one_le_pow₀ (by linarith [show 0 ≤ 1/(k:ℝ) by positivity] : 1 ≤ 1+1/(k:ℝ))
  have hw : 0 < w := by dsimp [w]; omega
  have hp1 (n R) : p n R ≤ 1 :=
    (tailNorm_le_hsNorm _ _ _).trans ((hsNorm_le_op _).trans (hnorm n))
  obtain ⟨C,hC,hCs⟩ := all_positive_bare_upper hp1 hu hp
  obtain ⟨D,hD,hD'⟩ := inverse_tail_upper hw hK hε₀ hkq hC hu
  refine ⟨D^2,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hfinite : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Finset.Icc 1 R, p n s ≤ C*(s:ℝ)^(-u) :=
    (eventually_all_finset _).mpr fun s hs => hCs s (Finset.mem_Icc.mp hs).1
  filter_upwards [hfinite, eventually_ge_atTop (2*((k+1)*R))] with n hf hn
  have hsq : ((R:ℝ)^(-u))^2 = (R:ℝ)^(-β) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    dsimp [u]; norm_num
  have hupper' := hupper n R (D*(R:ℝ)^(-u)) (by positivity) (by
    intro E M hE hr hM
    exact hD' (ι := ι n) (dist n) (self n) (triangle n) R hR
      (fun s _ hs => cutoff n s k hk (Nat.lt_succ_of_le ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (k+1) hs)).trans hn)))
      (P n) E M (hnorm n) hE hr hM
      (fun s hs hs' => hf _ (Finset.mem_Icc.mpr ⟨hs,hs'⟩)))
  simpa only [mul_pow,hsq] using hupper'

/-- The finite-volume ingredients used by the two tail arguments. `P` is
the bare projector, `X` the gap matrix divided by its upper spectral edge,
and `T` the observed squared tail. -/
theorem spatial_tail_bounds {d : ℕ} {ι : ℕ → Type}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    (dist : (n : ℕ) → ι n → ι n → ℕ)
    (self : ∀ n i, dist n i i = 0)
    (triangle : ∀ n i j l, dist n i l ≤ dist n i j + dist n j l)
    (cutoff : ∀ n s k, 1 ≤ k → 2*((k+1)*s) < n+1 →
      SpatialCutoff (dist n) s ((2*k+1)*s) ((1+1/(k : ℝ))^d))
    (P X : (n : ℕ) → SiteMatrix (ι n)) (T : ℕ → ℕ → ℝ)
    {β ε : ℝ} (hβ : 0 < β) (hε₀ : 0 ≤ ε) (hε : ε < 1)
    (hproj : ∀ n, P n*P n = P n ∧ P n*X n = X n ∧ X n*P n = X n)
    (hnorm : ∀ n, ‖P n‖ ≤ 1 ∧ ‖X n‖ ≤ 1 ∧ ‖1-X n‖ ≤ 1 ∧ ‖P n-X n‖ ≤ ε)
    (hlower : ∀ n R, tailNorm (dist n) R (X n)^2 ≤ T n R)
    (hupper : ∀ n R (b : ℝ), 0 ≤ b →
      (∀ E M : SiteMatrix (ι n), ‖E‖ ≤ ε → InRange (dist n) 0 E →
        M = P n + (P n*E)*M → tailNorm (dist n) R M ≤ b) → T n R ≤ b^2)
    (hbare : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      a*(R:ℝ)^(-(β/2)) ≤ tailNorm (dist n) R (P n) ∧
        tailNorm (dist n) R (P n) ≤ b*(R:ℝ)^(-(β/2))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      c*(R:ℝ)^(-β) ≤ T n R ∧ T n R ≤ C*(R:ℝ)^(-β) := by
  let p (n R : ℕ) := tailNorm (dist n) R (P n)
  let x (n R : ℕ) := tailNorm (dist n) R (X n)
  let u := β/2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  obtain ⟨a,b,ha,hb',hp⟩ := hbare
  obtain ⟨k,hk,hkq⟩ := exists_periodicCutoff (d := d) hε
  let K := (1+1/(k:ℝ))^d
  let w := 2*k+1
  have hK : 1 ≤ K := one_le_pow₀ (by linarith [show 0 ≤ 1/(k:ℝ) by positivity] : 1 ≤ 1+1/(k:ℝ))
  have hw : 0 < w := by dsimp [w]; omega
  have hq₀ : 0 ≤ K*ε := mul_nonneg (zero_le_one.trans hK) hε₀
  obtain ⟨lo,hlo,hlo'⟩ := fixed_degree_lower (p := p) (x := x) hu hq₀ hkq ha hb' hw hp (by
    intro m
    let A := ((m+1:ℕ):ℝ)*(1+K)^m + ((m+1:ℕ):ℝ)*(K*ε)^m
    have hA : 0 < A := by dsimp [A]; positivity
    refine ⟨A,hA,fun R _ => ?_⟩
    filter_upwards [eventually_ge_atTop (2*((k+1)*R))] with n hn
    let cut := cutoff n R k hk (by omega)
    obtain ⟨hP,hPX,hXP⟩ := hproj n
    obtain ⟨_,hX,hcomp,hq⟩ := hnorm n
    have h := gapped_tail_finite (self n) (triangle n) cut hK hP hPX hXP hX hcomp hq m
    simpa only [p, x, A, K, w, Nat.mul_assoc] using h)
  obtain ⟨C,hC,hU⟩ := spatial_tail_upper dist self triangle cutoff P T hβ hε₀ hε
    (fun n => (hnorm n).1) hupper ⟨b,hp.mono fun _ h => h.mono fun _ h => h.2⟩
  refine ⟨lo^2,C,by positivity,hC,?_⟩
  filter_upwards [hlo',hU] with R hL hR
  filter_upwards [hL,hR] with n hl hupp
  have hsq : ((R:ℝ)^(-u))^2 = (R:ℝ)^(-β) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    dsimp [u]; norm_num
  have hl' := (pow_le_pow_left₀ (mul_nonneg hlo.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hl 2).trans
    (hlower n R)
  exact ⟨by simpa only [mul_pow,hsq] using hl',hupp⟩

end Renyi2
