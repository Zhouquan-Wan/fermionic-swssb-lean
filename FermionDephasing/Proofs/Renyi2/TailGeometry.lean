import FermionDephasing.Proofs.Renyi2.TailRates
import FermionDephasing.Proofs.Renyi2.LatticeModes
import FermionDephasing.Proofs.Renyi2.FiniteExterior

/-! Euclidean cell displacements on the periodic lattice, with orbital labels omitted.
For integer radii the ceiling represents the exact Euclidean exterior. -/
noncomputable section
open Renyi2 Renyi2.Slater Filter Topology
namespace FermionDephasing.Proofs.TailGeometry

def euclideanCellDist {d L : ℕ} (x y : Cell d L) : ℕ :=
  ⌈Real.sqrt (∑ μ, (((x μ - y μ).valMinAbs.natAbs : ℝ)^2))⌉₊

def euclideanModeDist {d orb n : ℕ} (i j : Modes d orb n) : ℕ :=
  euclideanCellDist (siteLabel _ _ _ i).1 (siteLabel _ _ _ j).1

theorem cellDist_le_euclidean {d L : ℕ} (x y : Cell d L) :
    cellDist x y ≤ euclideanCellDist x y := by
  apply (cellDist_le _ _).mpr
  intro μ
  let s (i : Fin d) : ℝ := (x i - y i).valMinAbs.natAbs
  have h : (s μ)^2 ≤ ∑ i, (s i)^2 := Finset.single_le_sum (fun i _ => sq_nonneg (s i)) (Finset.mem_univ μ)
  have hp : 0 ≤ s μ := by dsimp [s]; positivity
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq hp] at h'
  have h'' := h'.trans (Nat.le_ceil _)
  dsimp [s] at h''
  unfold euclideanCellDist
  exact_mod_cast h''

theorem euclidean_le_cellDist {d L : ℕ} (x y : Cell d L) :
    euclideanCellDist x y ≤ (d+1)*cellDist x y := by
  apply Nat.ceil_le.mpr
  let r := cellDist x y
  have hsum : (∑ μ, (((x μ - y μ).valMinAbs.natAbs : ℝ)^2)) ≤ ∑ _ : Fin d, (r:ℝ)^2 :=
    Finset.sum_le_sum (fun μ _ => by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (cellDist_le x y).mp le_rfl μ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · push_cast
    have hd : (d:ℝ) ≤ (d+1:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d, sq_nonneg (d:ℝ)]
    rw [mul_pow]
    exact hsum.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg (r:ℝ)))

theorem euclidean_exterior_iff {d L : ℕ} (R : ℕ) (x y : Cell d L) :
    R < euclideanCellDist x y ↔ (R:ℝ)^2 < ∑ μ, (((x μ - y μ).valMinAbs.natAbs : ℝ)^2) := by
  rw [euclideanCellDist, Nat.lt_ceil]
  exact Real.lt_sqrt (by positivity)

/-- Two-sided finite-volume power bounds in the order radius then volume. -/
def FinitePowerTail (F : ℕ → ℕ → ℝ) (β : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    c * (R:ℝ)^(-β) ≤ F n R ∧ F n R ≤ C * (R:ℝ)^(-β)

theorem finitePowerTail_of_limit {F : ℕ → ℕ → ℝ} {β : ℝ} {T : ℕ → ℝ}
    (hlim : ∀ R, 0 < R → Tendsto (fun n => F n R) atTop (𝓝 (T R)))
    (hp : PowerTail T β) : FinitePowerTail F β := by
  obtain ⟨c,C,hc,hC,h⟩ := hp
  refine ⟨c/2,2*C,by positivity,by positivity,?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with R hR hpos
  have hr : 0 < (R:ℝ)^(-β) := Real.rpow_pos_of_pos (by exact_mod_cast hpos) _
  have hlo : c/2*(R:ℝ)^(-β) < T R := lt_of_lt_of_le (by nlinarith) hR.1
  have hhi : T R < 2*C*(R:ℝ)^(-β) := lt_of_le_of_lt hR.2 (by nlinarith)
  filter_upwards [(hlim R hpos).eventually_const_lt hlo, (hlim R hpos).eventually_lt_const hhi]
    with n hl hu using ⟨hl.le,hu.le⟩

private theorem exterior_le {ι : Type*} [Fintype ι] {D D' : ι → ι → ℕ} {R R' : ℕ}
    (h : ∀ i j, R < D i j → R' < D' i j) {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    finiteExterior D R w ≤ finiteExterior D' R' w := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  gcongr with i j
  by_cases hi : R < D i j
  · simp [hi, h i j hi]
  · simp only [ite_eq_right hi]; split <;> simp [hw]

/-- Upper power decay, with the volume threshold chosen at each sufficiently large radius. -/
def FiniteUpperPower (F : ℕ → ℕ → ℝ) (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop, F n R ≤ C * (R:ℝ)^(-β)

theorem transfer_exterior_upper {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (D E : (n : ℕ) → ι n → ι n → ℕ) (w : (n : ℕ) → ι n → ι n → ℝ)
    (hw : ∀ n i j, 0 ≤ w n i j) {k : ℕ} (hk : 0 < k)
    (hED : ∀ n i j, E n i j ≤ k * D n i j)
    {β : ℝ} (hβ : 0 ≤ β)
    (hf : FiniteUpperPower (fun n R => finiteExterior (D n) R (w n)) β) :
    FiniteUpperPower (fun n R => finiteExterior (E n) R (w n)) β := by
  obtain ⟨C,hC,h⟩ := hf
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let m : ℝ := 2*k
  have hm : 0 < m := by dsimp [m]; positivity
  refine ⟨C*m^β,by positivity,?_⟩
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (k*(r₀+1))] with R hR
  have hdiv : r₀+1 ≤ R/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa [Nat.mul_comm] using hR)
  have hdiv' : 0 < R/k := by omega
  filter_upwards [hr₀ (R/k) (by omega)] with n hhi
  have hu := exterior_le (D := E n) (D' := D n) (R := R) (R' := R/k)
    (fun i j hij => by
      by_contra! h'; exact (not_lt_of_ge ((hED n i j).trans ((Nat.mul_le_mul_left k h').trans (Nat.mul_div_le R k)))) hij) (hw n)
  apply le_trans (hu.trans hhi)
  have hq : R < k * (R/k + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have he := Nat.mod_add_div R k
    have hr := Nat.mod_lt R hk
    omega
  have hhalf : (R:ℝ) ≤ m * ((R/k:ℕ):ℝ) := by
    have h' : R ≤ k * (2*(R/k)) := hq.le.trans (Nat.mul_le_mul_left k (by omega))
    dsimp [m]
    push_cast at *
    exact_mod_cast (by simpa [mul_assoc,mul_left_comm,mul_comm] using h' : R ≤ (2*k)*(R/k))
  have hrpos : 0 < R := (Nat.div_le_self R k).trans_lt' hdiv'
  have hpow := Real.rpow_le_rpow_of_nonpos (show 0 < (R:ℝ)/m by positivity)
    ((div_le_iff₀ hm).mpr (by simpa [mul_comm] using hhalf)) (neg_nonpos.mpr hβ)
  rw [Real.div_rpow (Nat.cast_nonneg R) hm.le, Real.rpow_neg hm.le, div_inv_eq_mul] at hpow
  calc
    _ ≤ C*((R:ℝ)^(-β)*m^β) := mul_le_mul_of_nonneg_left hpow hC.le
    _ = _ := by ring

/-- A radius dilation by a fixed integer in both directions preserves the exponent.
The constants are uniform in volume and the volume threshold can depend on the radius. -/
theorem transfer_exterior {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (D E : (n : ℕ) → ι n → ι n → ℕ) (w : (n : ℕ) → ι n → ι n → ℝ)
    (hw : ∀ n i j, 0 ≤ w n i j) {k : ℕ} (hk : 0 < k)
    (hDE : ∀ n i j, D n i j ≤ k * E n i j) (hED : ∀ n i j, E n i j ≤ k * D n i j)
    {β : ℝ} (hβ : 0 ≤ β)
    (hf : FinitePowerTail (fun n R => finiteExterior (D n) R (w n)) β) :
    FinitePowerTail (fun n R => finiteExterior (E n) R (w n)) β := by
  obtain ⟨c,C,hc,hC,h⟩ := hf
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨C',hC',hu⟩ := transfer_exterior_upper D E w hw hk hED hβ
    ⟨C,hC,h.mono fun _ hR => hR.mono fun _ hN => hN.2⟩
  refine ⟨c*(k:ℝ)^(-β),C',by positivity,hC',?_⟩
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop r₀,hu] with R hR hu'
  filter_upwards [hr₀ (k*R) (hR.trans (Nat.le_mul_of_pos_left R hk)),hu'] with n hlo hhi
  refine ⟨?_, hhi⟩
  have hl := exterior_le (D := D n) (D' := E n) (R := k*R) (R' := R)
    (fun i j hij => by
      by_contra! h'; exact (not_lt_of_ge ((hDE n i j).trans (Nat.mul_le_mul_left k h'))) hij) (hw n)
  apply le_trans _ (hlo.1.trans hl)
  rw [Nat.cast_mul, Real.mul_rpow hk'.le (Nat.cast_nonneg _),mul_assoc]

theorem box_comparison {d orb n : ℕ} (i j : Modes d orb n) :
    modeDist i j ≤ (d+1) * euclideanModeDist i j ∧ euclideanModeDist i j ≤ (d+1) * modeDist i j := by
  exact ⟨(cellDist_le_euclidean _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos d)),
    euclidean_le_cellDist _ _⟩

/-- Euclidean clean thermodynamic tails imply the finite-volume box estimates needed by the
periodic projector proof. The site map ignores particle-hole and orbital labels. -/
theorem clean_box_bounds {d orb : ℕ} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (idx : (n : ℕ) → ι n → Modes d orb n) (A : (n : ℕ) → SiteMatrix (ι n))
    {β : ℝ} (hβ : 0 ≤ β) {T : ℕ → ℝ}
    (hlim : ∀ R, 0 < R → Tendsto (fun n => tailNorm (fun i j => euclideanModeDist (idx n i) (idx n j)) R (A n)^2) atTop (𝓝 (T R)))
    (hp : PowerTail T β) :
    FinitePowerTail (fun n R => tailNorm (fun i j => modeDist (idx n i) (idx n j)) R (A n)^2) β := by
  simp only [tailNorm_sq_exterior] at hlim ⊢
  exact transfer_exterior _ _ _ (fun n i j => sq_nonneg _) (Nat.succ_pos d)
    (fun n i j => (box_comparison (idx n i) (idx n j)).2)
    (fun n i j => (box_comparison (idx n i) (idx n j)).1) hβ (finitePowerTail_of_limit hlim hp)

/-- Radius transfer in the measured direction: a nonnegative weight with box power tails
has the same power in the Euclidean cell distance. -/
theorem observed_euclidean_bounds {d orb : ℕ} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (idx : (n : ℕ) → ι n → Modes d orb n) (w : (n : ℕ) → ι n → ι n → ℝ)
    (hw : ∀ n i j, 0 ≤ w n i j) {β : ℝ} (hβ : 0 ≤ β)
    (hbox : FinitePowerTail (fun n R => finiteExterior (fun i j => modeDist (idx n i) (idx n j)) R (w n)) β) :
    FinitePowerTail (fun n R => finiteExterior (fun i j => euclideanModeDist (idx n i) (idx n j)) R (w n)) β :=
  transfer_exterior _ _ _ hw (Nat.succ_pos d)
    (fun n i j => (box_comparison (idx n i) (idx n j)).1)
    (fun n i j => (box_comparison (idx n i) (idx n j)).2) hβ hbox

/-- At every sufficiently large fixed radius the thermodynamic envelopes obey the same bounds. -/
theorem envelopes {F : ℕ → ℕ → ℝ} {β : ℝ} (hh : FinitePowerTail F β) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ R : ℕ in atTop,
      c*(R:ℝ)^(-β) ≤ liminf (fun n => F n R) atTop ∧
      liminf (fun n => F n R) atTop ≤ limsup (fun n => F n R) atTop ∧
      limsup (fun n => F n R) atTop ≤ C*(R:ℝ)^(-β) := by
  obtain ⟨c,C,hc,_,hb⟩ := hh
  refine ⟨c,max c C,hc,le_max_left _ _,?_⟩
  filter_upwards [hb] with R h
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun n => F n R) := ⟨_, h.mono fun _ hx => hx.2⟩
  have hl : IsBoundedUnder (· ≥ ·) atTop (fun n => F n R) := ⟨_, h.mono fun _ hx => hx.1⟩
  exact ⟨le_liminf_of_le hu.isCoboundedUnder_ge (h.mono fun _ hx => hx.1),liminf_le_limsup hu hl,
    (limsup_le_of_le hl.isCoboundedUnder_le (h.mono fun _ hx => hx.2)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩

end FermionDephasing.Proofs.TailGeometry
