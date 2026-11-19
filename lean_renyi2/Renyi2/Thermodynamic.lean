module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Fintype.Pi

/-! Fixed-radius thermodynamic limits, with periodic displacements extended by
zero outside one fundamental domain. The finite-volume exterior estimate gives
tightness, so no mass can disappear in a pointwise convergent subsequence. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace Renyi2

/-- Integer displacements of maximum-coordinate distance at most `R`. -/
def cellBox (d R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R

/-- Exterior mass, summing over each displacement once. -/
def exterior {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  ∑' x : ↑((s : Set ι)ᶜ), f x

def cellTail {d : ℕ} (f : (Fin d → ℤ) → ℝ) (R : ℕ) : ℝ :=
  exterior (cellBox d R) f

private theorem finite_sum_limit {ι : Type*} {f : ℕ → ι → ℝ} {g : ι → ℝ}
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (s : Finset ι) :
    Tendsto (fun n => ∑ x ∈ s, f n x) atTop (𝓝 (∑ x ∈ s, g x)) :=
  tendsto_finsetSum s fun x _ => h x

private theorem bounded_limit_mass {ι : Type*} {f : ℕ → ι → ℝ} {g : ι → ℝ}
    (hf : ∀ n x, 0 ≤ f n x) (hs : ∀ n, Summable (f n))
    (hg : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    {C : ℝ} (hC : ∀ᶠ n in atTop, ∑' x, f n x ≤ C) :
    Summable g ∧ ∑' x, g x ≤ C := by
  have hn (x) : 0 ≤ g x := ge_of_tendsto (hg x) (.of_forall fun n => hf n x)
  have hb (s : Finset ι) : ∑ x ∈ s, g x ≤ C := by
    apply le_of_tendsto (finite_sum_limit hg s)
    filter_upwards [hC] with n h
    exact ((hs n).sum_le_tsum s fun x _ => hf n x).trans h
  have hsum := summable_of_sum_le hn hb
  exact ⟨hsum, hsum.tsum_le_of_sum_le hb⟩

/-- Pointwise convergence plus asymptotic tightness implies convergence of
the full mass and of every exterior sum. The finite set used for tightness
may depend on the requested error but is chosen before taking the limit. -/
theorem exterior_limit_of_tight {ι : Type*} {f : ℕ → ι → ℝ} {g : ι → ℝ}
    (hf : ∀ n x, 0 ≤ f n x) (hs : ∀ n, Summable (f n))
    (hg : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ s : Finset ι, ∀ᶠ n in atTop, exterior s (f n) ≤ ε) :
    Summable g ∧ ∀ s : Finset ι,
      Tendsto (fun n => exterior s (f n)) atTop (𝓝 (exterior s g)) := by
  classical
  obtain ⟨a, ha⟩ := htight 1 zero_lt_one
  have hb := (finite_sum_limit hg a).eventually_lt_const (lt_add_one _)
  have hmass : ∀ᶠ n in atTop, ∑' x, f n x ≤ (∑ x ∈ a, g x) + 2 := by
    filter_upwards [ha, hb] with n h₁ h₂
    rw [← (hs n).sum_add_tsum_compl (s := a)]
    change exterior a (f n) ≤ _ at h₁
    change (∑ x ∈ a, f n x) + exterior a (f n) ≤ _
    linarith
  obtain ⟨hgs, _⟩ := bounded_limit_mass hf hs hg hmass
  have htotal : Tendsto (fun n => ∑' x, f n x) atTop (𝓝 (∑' x, g x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨s, h⟩ := htight (ε/3) (by positivity)
    have he := bounded_limit_mass (ι := ↑((s : Set ι)ᶜ))
      (fun n x => hf n x) (fun n => (hs n).subtype _) (fun x => hg x) h
    have hfinite := Metric.tendsto_nhds.mp (finite_sum_limit hg s) (ε/3) (by positivity)
    filter_upwards [h, hfinite] with n h₁ h₂
    rw [Real.dist_eq, abs_lt] at h₂ ⊢
    rw [← (hs n).sum_add_tsum_compl (s := s), ← hgs.sum_add_tsum_compl (s := s)]
    change exterior s (f n) ≤ _ at h₁
    have h₃ : exterior s g ≤ ε/3 := he.2
    have h₄ : 0 ≤ exterior s (f n) := tsum_nonneg fun x => hf n x
    have h₅ : 0 ≤ exterior s g :=
      tsum_nonneg fun x => ge_of_tendsto (hg x) (.of_forall fun n => hf n x)
    change _ < ((∑ x ∈ s, f n x) + exterior s (f n)) - ((∑ x ∈ s, g x) + exterior s g) ∧ _
    constructor <;> dsimp [exterior] at * <;> linarith
  refine ⟨hgs, fun s => ?_⟩
  have hex (v : ι → ℝ) (hv : Summable v) : exterior s v = (∑' x, v x) - ∑ x ∈ s, v x :=
    eq_sub_of_add_eq' hv.sum_add_tsum_compl
  simpa only [hex _ hgs, fun n => hex _ (hs n)] using htotal.sub (finite_sum_limit hg s)

/-- Transfer two-sided finite-volume exterior estimates to the actual
infinite sum along any pointwise convergent subsequence. Both eventual
quantifiers in `hb` are ordered: fix a radius first, then increase volume. -/
theorem cellTail_subsequence {d : ℕ} {C : ℕ → (Fin d → ℤ) → ℝ}
    {g : (Fin d → ℤ) → ℝ} {v : ℕ → ℕ} (hv : StrictMono v)
    (hC : ∀ L x, 0 ≤ C L x) (hs : ∀ L, Summable (C L))
    (hg : ∀ x, Tendsto (fun n => C (v n) x) atTop (𝓝 (g x)))
    {β c K : ℝ} (hβ : 0 < β)
    (hb : ∀ᶠ R : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      c * (R : ℝ) ^ (-β) ≤ cellTail (C L) R ∧ cellTail (C L) R ≤ K * (R : ℝ) ^ (-β)) :
    Summable g ∧
    (∀ R, Tendsto (fun n => cellTail (C (v n)) R) atTop (𝓝 (cellTail g R))) ∧
    ∀ᶠ R : ℕ in atTop, c * (R : ℝ) ^ (-β) ≤ cellTail g R ∧
      cellTail g R ≤ K * (R : ℝ) ^ (-β) := by
  have ht : Tendsto (fun R : ℕ => K * (R : ℝ) ^ (-β)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop).const_mul K
  obtain ⟨hsum, hlim⟩ := exterior_limit_of_tight (fun n => hC (v n)) (fun n => hs (v n)) hg (by
    intro ε hε
    obtain ⟨R, h₁, h₂⟩ := (hb.and (ht.eventually_lt_const hε)).exists
    exact ⟨cellBox d R, (hv.tendsto_atTop.eventually h₁).mono fun _ h => h.2.trans h₂.le⟩)
  refine ⟨hsum, fun R => hlim (cellBox d R), ?_⟩
  filter_upwards [hb] with R h
  have hh := hv.tendsto_atTop.eventually h
  exact ⟨ge_of_tendsto (hlim _) (hh.mono fun _ hx => hx.1),
    le_of_tendsto (hlim _) (hh.mono fun _ hx => hx.2)⟩

end Renyi2
