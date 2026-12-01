import FermionDephasing.Proofs.Renyi2.NambuLaw
import FermionDephasing.Proofs.Renyi2.Stability

/-! Two-sided spatial tails for a bounded mixture of filtered pure Gaussian
states. Particle and hole labels share the same physical lattice distance. -/

noncomputable section
open Matrix Filter Topology Renyi2 Renyi2.Slater
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace FermionDephasing.Proofs.Renyi2.Nambu

variable {d orb : ℕ}

def dist {d orb n : ℕ} (a b : Modes d orb n × Bool) := modeDist a.1 b.1

private def label (d orb n : ℕ) : Modes d orb n × Bool ≃ Lattice d (orb*2) n :=
  ((siteLabel d orb n).prodCongr (Equiv.refl Bool)).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.refl _).prodCongr (((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv)))

def cutoff (d orb n s k : ℕ) (hk : 1 ≤ k) (hn : 2*((k+1)*s) < n+1) :
    SpatialCutoff (@dist d orb n) s ((2*k+1)*s) ((1+1/(k:ℝ))^d) :=
  (periodicCutoff s k hk hn).pullback (label d orb n)

variable [NeZero orb] {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
variable (ψ : (n : ℕ) → Config (Fintype.card (Lattice d orb n)) → ℂ)
variable (law : (n : ℕ) → Ω n → ℝ) (field : (n : ℕ) → Ω n → Modes d orb n → ℝ)
variable {H β : ℝ}
variable (hn : ∀ n, mass (ψ n) = 1) (hp : ∀ n, IsPureGaussian (ψ n))
variable (hw : ∀ n s, 0 ≤ law n s) (h1 : ∀ n, ∑ s, law n s = 1)
variable (hH : 0 ≤ H) (hb : ∀ n s i, |field n s i| ≤ H) (hβ : 0 < β)
variable (hbare : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
  a*(R:ℝ)^(-β) ≤ tailNorm (@dist d orb n) R (covariance (ψ n))^2 ∧
    tailNorm (@dist d orb n) R (covariance (ψ n))^2 ≤ b*(R:ℝ)^(-β))

include hn hp hw h1 hH hb hβ hbare

/-- Power-law mass in the clean Nambu two-point matrix survives uniformly
bounded diagonal fields, including a volume-dependent law of fields. -/
theorem meanExterior_eventual :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      c*(R:ℝ)^(-β) ≤ meanExterior (@dist d orb n) R (law n) (field n) (ψ n) ∧
        meanExterior (@dist d orb n) R (law n) (field n) (ψ n) ≤ C*(R:ℝ)^(-β) := by
  let P n := covariance (ψ n)
  let X n := Real.exp (-H) • meanGram (law n) (field n) (ψ n)
  let ε := 1 - Real.exp (-(2*H))
  have he₀ : 0 ≤ ε := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have he₁ : ε < 1 := sub_lt_self _ (Real.exp_pos _)
  apply spatial_tail_bounds (d := d) (fun n => @dist d orb n)
    (fun _ i => modeDist_self i.1) (fun _ i j k => modeDist_triangle i.1 j.1 k.1)
    (cutoff d orb) P X _ hβ he₀ he₁
  · intro n
    obtain ⟨hL,hR⟩ := meanGram_support (law n) (field n) (ψ n) (hp n)
    exact ⟨hp n,by simp only [X,P,Matrix.mul_smul,hL],by simp only [X,P,Matrix.smul_mul,hR]⟩
  · intro n
    have hP₀ : 0 ≤ P n := (covariance_psd _).nonneg
    have hP : P n ≤ 1 := by simpa only [hn n,one_smul] using covariance_le_mass (ψ n)
    obtain ⟨hlo,hhi⟩ := meanGram_bounds H (law n) (field n) (ψ n) (hn n) (hp n) (hb n) (hw n) (h1 n)
    exact ⟨(CStarAlgebra.norm_le_one_iff_of_nonneg _ hP₀).mpr hP,
      SlaterBounds.rescaled_gap hH hP₀ hP hlo hhi⟩
  · intro n R
    exact meanExterior_lower H _ _ _ _ _ (hb n) (hw n) (h1 n)
  · intro n R b _ hM
    apply meanExterior_upper H _ _ _ _ _ (hb n) (hw n) (h1 n)
    intro s
    exact hM _ _ (error_norm H _ hH (hb n s)) (error_range _ _ _ fun i => modeDist_self i.1)
      (transfer_recurrence H _ _ (hn n) (hp n))
  · exact bare_sqrt_of_eventual (fun _ _ => hsNorm_nonneg _) hbare

end FermionDephasing.Proofs.Renyi2.Nambu
