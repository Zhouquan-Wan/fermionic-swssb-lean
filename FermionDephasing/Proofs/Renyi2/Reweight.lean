module

public import FermionDephasing.Proofs.Renyi2.GapTransfer
public import Mathlib.Analysis.SpecificLimits.Normed

/-! The Neumann expansion for a bounded diagonal reweighting of an
occupied space. All spatial radii in the bound are independent of volume. -/
@[expose] public section
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Renyi2
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hsNorm_one [Nonempty ι] : hsNorm (1 : SiteMatrix ι) = 1 := by
  unfold hsNorm
  apply (div_eq_one_iff_eq (by positivity)).mpr
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp [Matrix.one_apply, apply_ite]

theorem hsNorm_le_op [Nonempty ι] (A : SiteMatrix ι) : hsNorm A ≤ ‖A‖ := by
  simpa [hsNorm_one] using hsNorm_mul_left A 1

omit [DecidableEq ι] in
theorem tailNorm_mono {dist : ι → ι → ℕ} {r s : ℕ} (hrs : s ≤ r) (A : SiteMatrix ι) :
    tailNorm dist r A ≤ tailNorm dist s A := by
  apply hsNorm_mono
  intro i j
  by_cases h : r < dist i j
  · simp [farPart, h, hrs.trans_lt h]
  · simp [farPart, h]

omit [DecidableEq ι] in
theorem tailNorm_sum {α : Type*} (F : Finset α) (A : α → SiteMatrix ι)
    (dist : ι → ι → ℕ) (R : ℕ) :
    tailNorm dist R (∑ i ∈ F, A i) ≤ ∑ i ∈ F, tailNorm dist R (A i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : farPart dist R (0 : SiteMatrix ι) = 0 := by ext; simp [farPart]
    simp only [tailNorm, hz, hsNorm]
    change ‖(0 : EuclideanSpace ℂ (ι × ι))‖ / _ ≤ 0
    simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (tailNorm_add_le _ _ _ _).trans (add_le_add le_rfl ih)

private def term (P E : SiteMatrix ι) (n : ℕ) : SiteMatrix ι := (P*E)^n*P

private theorem term_succ (P E : SiteMatrix ι) (n : ℕ) :
    term P E (n+1) = (P*E)*term P E n := by simp [term,pow_succ', Matrix.mul_assoc]

private theorem term_norm [Nonempty ι] {P E : SiteMatrix ι} {ε : ℝ} (hp : ‖P‖ ≤ 1)
    (he : ‖E‖ ≤ ε) (n : ℕ) : ‖term P E n‖ ≤ ε^n := by
  have hpe : ‖P*E‖ ≤ ε := (norm_mul_le _ _).trans (by
    simpa using mul_le_mul hp he (norm_nonneg _) zero_le_one)
  apply (norm_mul_le _ _).trans
  simpa using mul_le_mul ((norm_pow_le _ _).trans <| pow_le_pow_left₀ (norm_nonneg _) hpe n)
    hp (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans he) n)

private theorem term_range {dist : ι → ι → ℕ}
    (self : ∀ i, dist i i = 0) (tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {r : ℕ} {P E : SiteMatrix ι} (hp : InRange dist r P) (he : InRange dist 0 E) (n : ℕ) :
    InRange dist ((n+1)*r) (term P E n) := by
  simpa [term, Nat.succ_mul] using (((hp.mul tri he).pow self tri n).mul tri hp)

private theorem term_error [Nonempty ι] {P Y E : SiteMatrix ι} {K ε : ℝ}
    (hk : 1 ≤ K) (hp : ‖P‖ ≤ 1) (hy : ‖Y‖ ≤ K) (he : ‖E‖ ≤ ε) (n : ℕ) :
    hsNorm (term P E n - term Y E n) ≤
      (n+1 : ℕ)*(K*ε)^n * hsNorm (P-Y) := by
  have he₀ : 0 ≤ ε := (norm_nonneg _).trans he
  have hk₀ : 0 ≤ K := zero_le_one.trans hk
  have hqe := le_mul_of_one_le_left he₀ hk
  induction n with
  | zero => simp [term]
  | succ n ih =>
    have hid : term P E (n+1) - term Y E (n+1) =
        (P-Y)*(E*term P E n) + (Y*E)*(term P E n-term Y E n) := by
      simp only [term_succ]; noncomm_ring
    rw [hid]
    calc
      _ ≤ _ := (hsNorm_add_le _ _).trans (add_le_add (hsNorm_mul_right _ _) (hsNorm_mul_left _ _))
      _ ≤ hsNorm (P-Y)*((K*ε)*(K*ε)^n) + (K*ε)*((n+1 : ℕ)*(K*ε)^n*hsNorm (P-Y)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul (he.trans hqe) ((term_norm hp he n).trans (pow_le_pow_left₀ he₀ hqe n))
            (norm_nonneg _) (mul_nonneg hk₀ he₀))) (hsNorm_nonneg _))
          (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hy he (norm_nonneg _) hk₀))
            ih (hsNorm_nonneg _) (mul_nonneg hk₀ he₀))
      _ = _ := by push_cast; ring

/-- Finite sum with its exact remainder, valid also for singular occupied
projectors. `M` is the inverse Gram matrix lifted back to the site space. -/
private theorem neumann_partial {P E M : SiteMatrix ι} (h : M = P + (P*E)*M) (N : ℕ) :
    M = (∑ n ∈ Finset.range N, term P E n) + (P*E)^N*M := by
  induction N with
  | zero => simp
  | succ N ih =>
    conv_lhs => rw [ih]
    conv_lhs => rhs; rhs; rw [h]
    simp [Finset.sum_range_succ, term, Matrix.mul_add, ← Matrix.mul_assoc, pow_succ, add_assoc]

/-- Bound the exterior of the inverse Gram by any summable majorant for
the localized series terms. The exact remainder goes to zero at fixed volume. -/
private theorem neumann_tail_majorant [Nonempty ι] {dist : ι → ι → ℕ} (R : ℕ)
    {P E M : SiteMatrix ι} (h : M = P + (P*E)*M) {ε : ℝ}
    (hp : ‖P‖ ≤ 1) (he : ‖E‖ ≤ ε) (he' : ε < 1) {b : ℕ → ℝ} (hb : Summable b)
    (hb₀ : ∀ n, 0 ≤ b n) (hterm : ∀ n, tailNorm dist R (term P E n) ≤ b n) :
    tailNorm dist R M ≤ ∑' n, b n := by
  have hpe : ‖P*E‖ ≤ ε := (norm_mul_le _ _).trans (by
    simpa using mul_le_mul hp he (norm_nonneg _) zero_le_one)
  have hh (N : ℕ) : tailNorm dist R M ≤ (∑' n, b n) + ε^N*hsNorm M := by
    conv_lhs => rw [neumann_partial h N]
    apply (tailNorm_add_le _ _ _ _).trans
    apply add_le_add
    · exact (tailNorm_sum _ _ _ _).trans <| (Finset.sum_le_sum fun i _ => hterm i).trans
        (hb.sum_le_tsum _ fun i _ => hb₀ i)
    · exact (tailNorm_le_hsNorm _ _ _).trans <| (hsNorm_mul_left _ _).trans
        (mul_le_mul_of_nonneg_right ((norm_pow_le _ _).trans
          (pow_le_pow_left₀ (norm_nonneg _) hpe N)) (hsNorm_nonneg _))
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one ((norm_nonneg _).trans he) he').mul_const (hsNorm M)
  apply ge_of_tendsto (x := atTop (α := ℕ)) (b := tailNorm dist R M) _ (.of_forall hh)
  simpa using hlim.const_add (∑' n, b n)

private theorem shifted_geometric {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) (D : ℕ) :
    Summable fun n : ℕ => ((n+1:ℕ):ℝ)^D*q^n := by
  by_cases h : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp_all
  have hsum := (summable_pow_mul_geometric_of_norm_lt_one D
    (by simpa [Real.norm_eq_abs, abs_of_nonneg hq₀] using hq : ‖q‖ < 1))
  have hshift := (summable_nat_add_iff 1).mpr hsum
  convert hshift.mul_right q⁻¹ using 1
  ext n
  simp [pow_succ q, mul_assoc, h]

/-- Comparing two length scales, with an integer power majorizing the
geometric series coefficient. -/
private theorem rescale_radius {R s N : ℕ} (hs : 0 < s) (hN : 0 < N) (hR : 0 < R)
    (h : R ≤ N*s) {u : ℝ} (hu : 0 ≤ u) :
    (s:ℝ)^(-u) ≤ (N:ℝ)^⌈u⌉₊ * (R:ℝ)^(-u) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  rw [Real.rpow_neg hs'.le, Real.rpow_neg hR'.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hR' _), inv_mul_eq_div,
    div_le_iff₀ (Real.rpow_pos_of_pos hs' _)]
  calc
    _ ≤ ((N:ℝ)*s)^u := Real.rpow_le_rpow hR'.le (by exact_mod_cast h) hu
    _ = _ := Real.mul_rpow (by positivity) hs'.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hN' (Nat.le_ceil _)) (Real.rpow_nonneg hs'.le _)

/-- Uniform upper tail for every diagonal reweighting satisfying the inverse
Gram recurrence. The constant precedes all matrices, radii, and volumes. -/
theorem inverse_tail_upper {K ε C u : ℝ} {k : ℕ} (hk : 0 < k)
    (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε : K*ε < 1) (hC : 1 ≤ C) (hu : 0 ≤ u) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (dist : ι → ι → ℕ), (∀ i, dist i i = 0) →
      (∀ i j l, dist i l ≤ dist i j + dist j l) →
      ∀ R : ℕ, 0 < R →
      (∀ s : ℕ, 0 < s → s ≤ R → SpatialCutoff dist s (k*s) K) →
      ∀ P E M : SiteMatrix ι, ‖P‖ ≤ 1 → ‖E‖ ≤ ε → InRange dist 0 E →
      M = P + (P*E)*M →
      (∀ s : ℕ, 0 < s → s ≤ R → tailNorm dist s P ≤ C*(s:ℝ)^(-u)) →
      tailNorm dist R M ≤ D*(R:ℝ)^(-u) := by
  let a := ⌈u⌉₊
  let q := K*ε
  let F (n : ℕ) : ℝ := ((n+1:ℕ):ℝ)^(a+1)*q^n*(C*(2*(k:ℝ))^a)
  have hq : 0 ≤ q := mul_nonneg (zero_le_one.trans hK) hε₀
  have heq : ε ≤ q := le_mul_of_one_le_left hε₀ hK
  have hF : Summable F := (shifted_geometric hq hε (a+1)).mul_right _
  have hF₀ (n) : 0 ≤ F n := by dsimp [F]; positivity
  refine ⟨1 + ∑' n, F n, by linarith [show 0 ≤ ∑' n, F n from tsum_nonneg hF₀], ?_⟩
  intro ι _ _ _ dist self tri R hR cuts P E M hP hE hloc hM hp
  have hscale := Real.rpow_nonneg (Nat.cast_nonneg R) (-u)
  suffices hh : tailNorm dist R M ≤ ∑' n, F n*(R:ℝ)^(-u) by
    rw [tsum_mul_right] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hscale)
  apply neumann_tail_majorant R hM hP hE (heq.trans_lt hε) (hF.mul_right _)
    (fun n => mul_nonneg (hF₀ n) hscale)
  intro n
  let N := k*(n+1)
  let s := R/N
  have hN : 0 < N := Nat.mul_pos hk (by omega)
  have hsR : s ≤ R := Nat.div_le_self _ _
  have hRlt : R < (s+1)*N := (Nat.div_lt_iff_lt_mul hN).mp (Nat.lt_succ_self s)
  have hrad : R ≤ (2*N)*max 1 s := by
    calc
      _ ≤ (s+1)*N := hRlt.le
      _ ≤ (2*max 1 s)*N := by gcongr; omega
      _ = _ := by ring
  have hs := rescale_radius (s := max 1 s) (by omega) (Nat.mul_pos (by decide) hN) hR hrad hu
  have ht : tailNorm dist R (term P E n) ≤ ((n+1:ℕ):ℝ)*q^n*(C*((max 1 s:ℕ):ℝ)^(-u)) := by
    by_cases h : 0 < s
    · rw [max_eq_right h]
      have cut := cuts s h hsR
      have hy : ‖cut.cut P‖ ≤ K := (cut.norm_cut _).trans (by
        simpa using mul_le_mul_of_nonneg_left hP (zero_le_one.trans hK))
      have hr : (n+1)*(k*s) ≤ R := by
        convert Nat.div_mul_le_self R N using 1; dsimp [s,N]; ring
      exact (tailNorm_mono hr _).trans ((tailNorm_approx _ (term_range self tri (cut.range_cut P) hloc n)).trans
        ((term_error hK hP hy hE n).trans (mul_le_mul_of_nonneg_left
          ((cut.error_cut _).trans (hp s h hsR)) (by positivity))))
    · rw [max_eq_left (by omega : s ≤ 1)]
      simp only [Nat.cast_one, Real.one_rpow]
      calc
        _ ≤ ε^n := (tailNorm_le_hsNorm _ _ _).trans ((hsNorm_le_op _).trans (term_norm hP hE n))
        _ ≤ q^n := pow_le_pow_left₀ hε₀ heq n
        _ ≤ _ := by
          have h₁ : 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
          simpa only [one_mul, mul_one] using mul_le_mul
            (le_mul_of_one_le_left (pow_nonneg hq n) h₁) hC zero_le_one
              (mul_nonneg (by positivity) (pow_nonneg hq n))
  apply ht.trans
  calc
    _ ≤ ((n+1:ℕ):ℝ)*q^n*(C*(((2*N:ℕ):ℝ)^a*(R:ℝ)^(-u))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hC)) (by positivity)
    _ = _ := by
      dsimp [F,N]
      push_cast
      simp only [pow_succ _ a, mul_pow]
      ring

end Renyi2
