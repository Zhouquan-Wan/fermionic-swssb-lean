module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic

@[expose] public section

open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

noncomputable section
namespace Renyi2

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The squared Euclidean length, in feature coordinates. -/
def featureSq (x : κ → ℝ) : ℝ := ∑ k, x k ^ 2

def featureDot (x y : κ → ℝ) : ℝ := ∑ k, x k * y k

/-- Real Gaussian with bandwidth chosen for the unscaled features p ± q. -/
def gaussian (v : ι → κ → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => Real.exp (-(∑ k, (v i k - v j k)^2) / 4)

def vacuum (v : ι → κ → ℝ) (i : ι) : ℝ := Real.exp (-featureSq (v i) / 4)

def vacuumKernel (v : ι → κ → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (vacuum v i : ℂ) * vacuum v j

private theorem hadamard_pow_psd {A : Matrix ι ι ℂ} (h : A.PosSemidef) (n : ℕ) :
    (Matrix.of fun i j => A i j ^ n).PosSemidef := by
  induction n with
  | zero =>
    simpa [vecMulVec, Matrix.of] using posSemidef_vecMulVec_star_self (fun _ : ι => (1 : ℂ))
  | succ n ih =>
    convert ih.hadamard h using 1
    ext i j
    simp [Matrix.hadamard_apply, pow_succ]

/-- Removing the constant term from the entrywise exponential of a Gram matrix
leaves the sum of positive Schur powers. -/
private theorem exp_minus_one_psd {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (Matrix.of fun i j => Complex.exp (A i j) - 1).PosSemidef := by
  classical
  let term (n : ℕ) : Matrix ι ι ℂ := fun i j => A i j ^ (n+1) / (n+1).factorial
  have hterm (n : ℕ) : 0 ≤ term n := by
    apply Matrix.nonneg_iff_posSemidef.mpr
    convert (hadamard_pow_psd hA (n+1)).smul (show 0 ≤ ((n+1).factorial : ℝ)⁻¹ by positivity) using 1
    ext i j
    simp [term, div_eq_inv_mul, Complex.real_smul]
  have hs (i j : ι) : HasSum (fun n => term n i j) (Complex.exp (A i j) - 1) := by
    have hh := NormedSpace.expSeries_div_hasSum_exp (A i j)
    rw [← Complex.exp_eq_exp_ℂ] at hh
    apply (hasSum_nat_add_iff (f := fun n => A i j ^ n / (n.factorial : ℂ)) 1).mpr
    simpa using hh
  have ht : Tendsto (fun n => ∑ k ∈ Finset.range n, term k) atTop
      (𝓝 (fun i j => Complex.exp (A i j) - 1 : Matrix ι ι ℂ)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simpa [Matrix.sum_apply] using (hs i j).tendsto_sum_nat
  exact Matrix.nonneg_iff_posSemidef.mp (ge_of_tendsto' ht (fun n => Finset.sum_nonneg (fun k _ => hterm k)))

theorem vacuumKernel_psd (v : ι → κ → ℝ) : (vacuumKernel v).PosSemidef := by
  simpa [vacuumKernel, vecMulVec] using posSemidef_vecMulVec_star_self (fun i => (vacuum v i : ℂ))

theorem gaussian_sub_vacuum_psd (v : ι → κ → ℝ) : (gaussian v - vacuumKernel v).PosSemidef := by
  let X : Matrix κ ι ℂ := Matrix.of fun k i => v i k
  let A := (1/2 : ℝ) • (Xᴴ * X)
  have ha : A.PosSemidef := (posSemidef_conjTranspose_mul_self X).smul (by norm_num : 0 ≤ (1/2 : ℝ))
  convert (vacuumKernel_psd v).hadamard (exp_minus_one_psd ha) using 1
  ext i j
  have hsq : -(∑ k, (v i k - v j k)^2) / 4 =
      -featureSq (v i) / 4 + -featureSq (v j) / 4 + featureDot (v i) (v j) / 2 := by
    simp only [featureSq, featureDot, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    ring
  have hentry : A i j = ((featureDot (v i) (v j) / 2 : ℝ) : ℂ) := by
    simp only [A, Matrix.smul_apply, Complex.real_smul, Matrix.mul_apply, Matrix.conjTranspose_apply, X, Matrix.of_apply]
    simp [featureDot, div_eq_inv_mul]
  simp only [Matrix.sub_apply, Matrix.hadamard_apply, gaussian, Matrix.of_apply, hsq, vacuumKernel, vacuum, hentry, Complex.ofReal_exp, Complex.ofReal_add, Complex.exp_add]
  ring

theorem gaussian_psd (v : ι → κ → ℝ) : (gaussian v).PosSemidef := by
  simpa using (gaussian_sub_vacuum_psd v).add (vacuumKernel_psd v)

omit [Fintype ι] in
@[simp] theorem gaussian_diag (v : ι → κ → ℝ) (i : ι) : gaussian v i i = 1 := by
  simp [gaussian]

end Renyi2
