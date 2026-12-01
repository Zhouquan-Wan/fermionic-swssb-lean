import FermionDephasing.Proofs.Renyi2.Hirsch
import FermionDephasing.Proofs.Renyi2.NambuTail

/-! One-sided power estimates for the onsite Nambu field average. -/
noncomputable section
open Matrix Filter Topology Renyi2 Renyi2.Slater
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace FermionDephasing.Proofs.Hirsch
open Renyi2.Nambu
variable {d orb : ℕ} [NeZero orb] {g β : ℝ}
variable (ψ : (n : ℕ) → Config (Fintype.card (Lattice d orb n)) → ℂ)
variable (hn : ∀ n, mass (ψ n) = 1)

private theorem sqrt_upper {F : ℕ → ℕ → ℝ}
    (hbare : ∃ b : ℝ, 0 < b ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop, (F n R)^2 ≤ b*(R:ℝ)^(-β)) :
    ∃ b : ℝ, ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop, F n R ≤ b*(R:ℝ)^(-(β/2)) := by
  obtain ⟨b,hb,h⟩ := hbare
  refine ⟨Real.sqrt b,?_⟩
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hh
  apply le_of_abs_le
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  have hs : ((R:ℝ)^(-(β/2)))^2 = (R:ℝ)^(-β) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  simpa only [sq_abs, mul_pow, Real.sq_sqrt hb.le, hs] using hh

include hn

theorem nambu_upper_eventual (hp : ∀ n, IsPureGaussian (ψ n)) (hg : 0 ≤ g) (hβ : 0 < β)
    (hbare : ∃ b : ℝ, 0 < b ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      tailNorm (@Renyi2.Nambu.dist d orb n) R (covariance (ψ n))^2 ≤ b*(R:ℝ)^(-β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      meanExterior (@Renyi2.Nambu.dist d orb n) R (law g (ψ n)) (field g) (ψ n) ≤ C*(R:ℝ)^(-β) := by
  let H := radius g
  have hH : 0 ≤ H := Real.arcosh_nonneg (Real.one_le_exp hg)
  let ε := 1-Real.exp (-(2*H))
  have he₀ : 0 ≤ ε := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have he₁ : ε < 1 := sub_lt_self _ (Real.exp_pos _)
  apply spatial_tail_upper (d := d) (fun n => @Renyi2.Nambu.dist d orb n)
    (fun _ i => modeDist_self i.1) (fun _ i j k => modeDist_triangle i.1 j.1 k.1)
    (Renyi2.Nambu.cutoff d orb) (fun n => covariance (ψ n)) _ hβ he₀ he₁ _ _ (sqrt_upper hbare)
  · intro n
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (covariance_psd _).nonneg).mpr
    simpa [hn n] using covariance_le_mass (ψ n)
  · intro n R b _ hm
    apply meanExterior_upper H _ _ _ _ _ (field_bound hg) (fun s => (law_pos _ (hn n) s).le)
      (law_total hg _ (hn n))
    intro s
    exact hm _ _ (error_norm H _ hH (field_bound hg s)) (error_range _ _ _ fun i => modeDist_self i.1)
      (transfer_recurrence H _ _ (hn n) (hp n))

end FermionDephasing.Proofs.Hirsch
