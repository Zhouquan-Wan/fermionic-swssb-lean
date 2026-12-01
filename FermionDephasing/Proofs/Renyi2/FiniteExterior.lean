import FermionDephasing.Proofs.Renyi2.MatrixTail

/-! Exterior sums, comparison of nonnegative weights, and normalized matrix tails. -/

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Renyi2.Slater

variable {Ω : Type*} [Fintype Ω]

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

theorem finiteExterior_sum {ι : Type*} [Fintype ι] (dist : ι → ι → ℕ) (R : ℕ)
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

end Renyi2.Slater
