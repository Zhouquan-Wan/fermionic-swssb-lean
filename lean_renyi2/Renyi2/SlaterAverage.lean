import Renyi2.SlaterPhysical
import Renyi2.MatrixTail

/-! Exterior sums of the real-field expansion of the hopping numerator. -/

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Renyi2.Slater

variable {V : ℕ} {Ω : Type*} [Fintype Ω]

def finiteExterior {ι : Type*} [Fintype ι] (dist : ι → ι → ℕ) (R : ℕ) (f : ι → ι → ℝ) : ℝ :=
  (∑ i, ∑ j, if R < dist i j then f i j else 0) / Fintype.card ι

theorem tailNorm_sq_exterior {ι : Type*} [Fintype ι] (dist : ι → ι → ℕ) (R : ℕ) (A : SiteMatrix ι) :
    tailNorm dist R A ^ 2 = finiteExterior dist R (fun i j => ‖A i j‖ ^ 2) := by
  simp [tailNorm, hsNorm, farPart, finiteExterior, div_pow, Real.sq_sqrt, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, apply_ite]

theorem finiteExterior_mono {ι : Type*} [Fintype ι] (dist : ι → ι → ℕ) (R : ℕ)
    {f g : ι → ι → ℝ} (h : ∀ i j, f i j ≤ g i j) : finiteExterior dist R f ≤ finiteExterior dist R g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  gcongr with i j
  split <;> simp_all

private theorem finiteExterior_sum {ι : Type*} [Fintype ι] (dist : ι → ι → ℕ) (R : ℕ)
    (w : Ω → ℝ) (f : Ω → ι → ι → ℝ) :
    finiteExterior dist R (fun i j => ∑ s, w s * f s i j) =
      ∑ s, w s * finiteExterior dist R (f s) := by
  have hi (i j : ι) : (if R < dist i j then ∑ s, w s * f s i j else 0) =
      ∑ s, w s * (if R < dist i j then f s i j else 0) := by
    by_cases h : R < dist i j <;> simp [h]
  simp only [finiteExterior, hi, mul_div_assoc', Finset.mul_sum]
  rw [← Finset.sum_div]
  congr 1
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- One-sector overlap with an arbitrary one-body field. -/
def fieldAmplitude (h : Fin V → ℝ) (f : Config V → ℂ) : ℂ :=
  ∑ X, (Real.exp (fieldEnergy h X) : ℂ) * f X

theorem bilin_field (K : Matrix (Config V) (Config V) ℝ) (α : Ω → ℝ) (up dn : Ω → Fin V → ℝ)
    (hexp : IsRealFieldExpansion K α up dn) (f g : Config V → ℂ) :
    bilin K f g = ∑ s, (α s : ℂ) * star (fieldAmplitude (up s) f) * fieldAmplitude (dn s) g := by
  have hk (X Y) := hexp X Y
  simp only [bilin, hk, Complex.ofReal_sum, Real.exp_add, Complex.ofReal_mul, fieldAmplitude,
    star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, X]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  ring

theorem fieldAmplitude_density (h : Fin V → ℝ) (ψ : Config V → ℂ) :
    fieldAmplitude h (density ψ) = (mass (filterState (fun i => Real.exp (h i / 2)) ψ) : ℂ) := by
  simp only [fieldAmplitude, density, mass, filterState, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro Y _
  simp only [Complex.normSq_mul, map_prod, Complex.normSq_ofReal,
    fieldEnergy, Real.exp_sum, ← Real.exp_add, add_halves, Complex.ofReal_mul]

/-- Normalizing the positive overlap weights gives the law that occurs in
the physical hopping observable. -/
private theorem purity_fields (K : Matrix (Config V) (Config V) ℝ) (α : Ω → ℝ)
    (up dn : Ω → Fin V → ℝ) (hexp : IsRealFieldExpansion K α up dn) (ψ : Config V → ℂ) :
    purity K ψ = ∑ s, α s * mass (filterState (fun i => Real.exp (up s i/2)) ψ) *
      mass (filterState (fun i => Real.exp (dn s i/2)) ψ) := by
  simp [purity, bilin_field K α up dn hexp, fieldAmplitude_density, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]

/-- An exterior estimate valid for any uniform bound on the two normalized
single-field hole matrices. -/
theorem exterior_hopping_fields (K : Matrix (Config V) (Config V) ℝ) (α : Ω → ℝ)
    (up dn : Ω → Fin V → ℝ) (hexp : IsRealFieldExpansion K α up dn) (ψ : Config V → ℂ)
    (hz : 0 < purity K ψ) (hα : ∀ s, 0 ≤ α s)
    (A : (Fin V → ℝ) → SiteMatrix (Fin V))
    (hA : ∀ h i j, fieldAmplitude h (holeCoeff ψ i j) =
      (mass (filterState (fun k => Real.exp (h k/2)) ψ) : ℂ) * A h i j)
    (dist : Fin V → Fin V → ℕ) (R : ℕ) {b : ℝ}
    (hu : ∀ s, tailNorm dist R (A (up s)) ≤ b) (hd : ∀ s, tailNorm dist R (A (dn s)) ≤ b) :
    finiteExterior dist R (hopping K ψ) ≤ b ^ 2 := by
  let m (h : Fin V → ℝ) := mass (filterState (fun k => Real.exp (h k/2)) ψ)
  let μ (s : Ω) := α s * m (up s) * m (dn s) / purity K ψ
  have hμ (s : Ω) : 0 ≤ μ s := div_nonneg (mul_nonneg (mul_nonneg (hα s) (mass_nonneg _)) (mass_nonneg _)) hz.le
  have hμ1 : ∑ s, μ s = 1 := by
    rw [show (∑ s, μ s) = (∑ s, α s * m (up s) * m (dn s)) / purity K ψ from (Finset.sum_div ..).symm,
      ← purity_fields _ _ _ _ hexp ψ, div_self hz.ne']
  have hop (i j : Fin V) : hopping K ψ i j =
      ∑ s, μ s * (star (A (up s) i j) * A (dn s) i j).re := by
    simp only [hopping, bilin_field K α up dn hexp, hA, Complex.re_sum, μ]
    simp only [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    simp [m, Complex.mul_re, Complex.mul_im]
    ring
  have hpoint (i j : Fin V) : hopping K ψ i j ≤
      ∑ s, μ s * ((‖A (up s) i j‖^2 + ‖A (dn s) i j‖^2)/2) := by
    rw [hop]
    apply Finset.sum_le_sum
    intro s _
    apply mul_le_mul_of_nonneg_left _ (hμ s)
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖A (up s) i j‖ - ‖A (dn s) i j‖)]
  apply (finiteExterior_mono dist R hpoint).trans
  rw [finiteExterior_sum]
  calc
    _ ≤ ∑ s, μ s * b ^ 2 := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (hμ s)
      have he : finiteExterior dist R (fun i j => (‖A (up s) i j‖^2 + ‖A (dn s) i j‖^2)/2) =
          ((tailNorm dist R (A (up s)))^2 + (tailNorm dist R (A (dn s)))^2)/2 := by
        have hi (i j : Fin V) : (if R < dist i j then (‖A (up s) i j‖^2 + ‖A (dn s) i j‖^2)/2 else 0) =
            ((if R < dist i j then ‖A (up s) i j‖^2 else 0) +
             (if R < dist i j then ‖A (dn s) i j‖^2 else 0))/2 := by
          by_cases hh : R < dist i j <;> simp [hh]
        simp only [tailNorm_sq_exterior, finiteExterior, hi, ← Finset.sum_div, Finset.sum_add_distrib]
        ring
      rw [he]
      have hu' : tailNorm dist R (A (up s))^2 ≤ b^2 :=
        pow_le_pow_left₀ (hsNorm_nonneg _) (hu s) 2
      have hd' : tailNorm dist R (A (dn s))^2 ≤ b^2 :=
        pow_le_pow_left₀ (hsNorm_nonneg _) (hd s) 2
      linarith
    _ = b ^ 2 := by rw [← Finset.sum_mul, hμ1, one_mul]

end Renyi2.Slater
