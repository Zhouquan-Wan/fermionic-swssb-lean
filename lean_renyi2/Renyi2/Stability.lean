import Renyi2.Volume
import Renyi2.TailRates
import Renyi2.Reweight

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

/-- The finite-volume ingredients used by the two tail arguments. `P` is
the bare projector, `X` the gap matrix divided by its upper spectral edge,
and `T` the observed squared tail. -/
theorem periodic_tail_bounds {d orb : ℕ} [NeZero orb]
    (P X : (n : ℕ) → SiteMatrix (Modes d orb n)) (T : ℕ → ℕ → ℝ)
    {β ε : ℝ} (hβ : 0 < β) (hε₀ : 0 ≤ ε) (hε : ε < 1)
    (hproj : ∀ n, P n*P n = P n ∧ P n*X n = X n ∧ X n*P n = X n)
    (hnorm : ∀ n, ‖P n‖ ≤ 1 ∧ ‖X n‖ ≤ 1 ∧ ‖1-X n‖ ≤ 1 ∧ ‖P n-X n‖ ≤ ε)
    (hlower : ∀ n R, tailNorm (@modeDist d orb n) R (X n)^2 ≤ T n R)
    (hupper : ∀ n R (b : ℝ), 0 ≤ b →
      (∀ E M : SiteMatrix (Modes d orb n), ‖E‖ ≤ ε → InRange (@modeDist d orb n) 0 E →
        M = P n + (P n*E)*M → tailNorm (@modeDist d orb n) R M ≤ b) → T n R ≤ b^2)
    {bare : ℕ → ℝ}
    (hlim : ∀ R, 0 < R → Tendsto (fun n => tailNorm (@modeDist d orb n) R (P n)^2) atTop (𝓝 (bare R)))
    (hb : PowerTail bare β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      c*(R:ℝ)^(-β) ≤ T n R ∧ T n R ≤ C*(R:ℝ)^(-β) := by
  let p (n R : ℕ) := tailNorm (@modeDist d orb n) R (P n)
  let x (n R : ℕ) := tailNorm (@modeDist d orb n) R (X n)
  let u := β/2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  obtain ⟨a,b,ha,hb',hp⟩ := bare_tail_sqrt (p := p) (fun n R => hsNorm_nonneg _) hlim hb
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
    let cut := modeCutoff (d := d) (orb := orb) (n := n) R k hk (by omega)
    obtain ⟨hP,hPX,hXP⟩ := hproj n
    obtain ⟨_,hX,hcomp,hq⟩ := hnorm n
    have h := gapped_tail_finite modeDist_self modeDist_triangle cut hK hP hPX hXP hX hcomp hq m
    simpa only [p, x, A, K, w, Nat.mul_assoc] using h)
  have hp1 (n R) : p n R ≤ 1 :=
    (tailNorm_le_hsNorm _ _ _).trans ((hsNorm_le_op _).trans (hnorm n).1)
  obtain ⟨C,hC,hCs⟩ := all_positive_bare_upper hp1 hu (hp.mono fun _ h => h.mono fun _ h => h.2)
  obtain ⟨D,hD,hD'⟩ := inverse_tail_upper hw hK hε₀ hkq hC hu
  refine ⟨lo^2,D^2,by positivity,by positivity,?_⟩
  filter_upwards [hlo', eventually_gt_atTop 0] with R hL hR
  have hfinite : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Finset.Icc 1 R, p n s ≤ C*(s:ℝ)^(-u) :=
    (eventually_all_finset _).mpr fun s hs => hCs s (Finset.mem_Icc.mp hs).1
  filter_upwards [hL, hfinite, eventually_ge_atTop (2*((k+1)*R))] with n hl hf hn
  have hsq : ((R:ℝ)^(-u))^2 = (R:ℝ)^(-β) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    dsimp [u]; norm_num
  have hl' := (pow_le_pow_left₀ (mul_nonneg hlo.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hl 2).trans
    (hlower n R)
  have hupper' := hupper n R (D*(R:ℝ)^(-u)) (by positivity) (by
    intro E M hE hr hM
    exact hD' _ modeDist_self modeDist_triangle R hR
      (fun s _ hs => modeCutoff s k hk (lt_of_le_of_lt (by gcongr) (Nat.lt_succ_of_le hn)))
      (P n) E M (hnorm n).1 hE hr hM
      (fun s hs hs' => hf _ (Finset.mem_Icc.mpr ⟨hs,hs'⟩)))
  exact ⟨by simpa only [mul_pow,hsq] using hl', by simpa only [mul_pow,hsq] using hupper'⟩

end Renyi2
