import FermionDephasing.Proofs.Renyi2.TailGeometry

/-! Transfer of upper tail bounds between Euclidean and maximum-coordinate distances. -/
noncomputable section
open Renyi2 Renyi2.Slater Filter Topology
namespace FermionDephasing.Proofs.TailGeometry

def UpperPower (T : ℕ → ℝ) (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, T R ≤ C * (R:ℝ)^(-β)

theorem finiteUpper_of_limit {F : ℕ → ℕ → ℝ} {β : ℝ} {T : ℕ → ℝ}
    (hlim : ∀ R, 0 < R → Tendsto (fun n => F n R) atTop (𝓝 (T R)))
    (hp : UpperPower T β) : FiniteUpperPower F β := by
  obtain ⟨C,hC,h⟩ := hp
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with R hR hpos
  have hr : 0 < (R:ℝ)^(-β) := Real.rpow_pos_of_pos (by exact_mod_cast hpos) _
  have hhi : T R < 2*C*(R:ℝ)^(-β) := lt_of_le_of_lt hR (by nlinarith)
  exact ((hlim R hpos).eventually_lt_const hhi).mono fun _ h' => h'.le

theorem clean_box_upper {d orb : ℕ} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (idx : (n : ℕ) → ι n → Modes d orb n) (A : (n : ℕ) → SiteMatrix (ι n))
    {β : ℝ} (hβ : 0 ≤ β) {T : ℕ → ℝ}
    (hlim : ∀ R, 0 < R → Tendsto (fun n => tailNorm (fun i j => euclideanModeDist (idx n i) (idx n j)) R (A n)^2) atTop (𝓝 (T R)))
    (hp : UpperPower T β) :
    FiniteUpperPower (fun n R => tailNorm (fun i j => modeDist (idx n i) (idx n j)) R (A n)^2) β := by
  simp only [tailNorm_sq_exterior] at hlim ⊢
  exact transfer_exterior_upper _ _ _ (fun _ _ _ => sq_nonneg _) (Nat.succ_pos d)
    (fun n i j => (box_comparison (idx n i) (idx n j)).1) hβ (finiteUpper_of_limit hlim hp)

theorem observed_euclidean_upper {d orb : ℕ} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (idx : (n : ℕ) → ι n → Modes d orb n) (w : (n : ℕ) → ι n → ι n → ℝ)
    (hw : ∀ n i j, 0 ≤ w n i j) {β : ℝ} (hβ : 0 ≤ β)
    (hbox : FiniteUpperPower (fun n R => finiteExterior (fun i j => modeDist (idx n i) (idx n j)) R (w n)) β) :
    FiniteUpperPower (fun n R => finiteExterior (fun i j => euclideanModeDist (idx n i) (idx n j)) R (w n)) β :=
  transfer_exterior_upper _ _ _ hw (Nat.succ_pos d)
    (fun n i j => (box_comparison (idx n i) (idx n j)).2) hβ hbox

theorem upper_envelope {F : ℕ → ℕ → ℝ} {β : ℝ} (hF : ∀ n R, 0 ≤ F n R) (hh : FiniteUpperPower F β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, limsup (fun n => F n R) atTop ≤ C*(R:ℝ)^(-β) := by
  obtain ⟨C,hC,h⟩ := hh
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with R hR
  have hl : IsBoundedUnder (· ≥ ·) atTop (fun n => F n R) := ⟨0, show ∀ᶠ n : ℕ in atTop, 0 ≤ F n R from Eventually.of_forall (fun n => hF n R)⟩
  exact limsup_le_of_le hl.isCoboundedUnder_le hR

end FermionDephasing.Proofs.TailGeometry
