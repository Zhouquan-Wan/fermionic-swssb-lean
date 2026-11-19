module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Normalized Hilbert–Schmidt estimates for spatial truncations. -/
@[expose] public section
noncomputable section
open Matrix WithLp
open scoped Matrix.Norms.L2Operator
namespace Renyi2

variable {ι : Type*} [Fintype ι]
abbrev SiteMatrix (ι : Type*) := Matrix ι ι ℂ

def hsNorm (A : SiteMatrix ι) : ℝ :=
  ‖toLp 2 (fun p : ι × ι => A p.1 p.2)‖ / Real.sqrt (Fintype.card ι)

def farPart (dist : ι → ι → ℕ) (R : ℕ) (A : SiteMatrix ι) : SiteMatrix ι :=
  fun i j => if R < dist i j then A i j else 0

def tailNorm (dist : ι → ι → ℕ) (R : ℕ) (A : SiteMatrix ι) : ℝ :=
  hsNorm (farPart dist R A)

def InRange (dist : ι → ι → ℕ) (R : ℕ) (A : SiteMatrix ι) : Prop :=
  ∀ i j, R < dist i j → A i j = 0

/-- The three estimates required of a flat-top spatial cutoff at one scale. -/
structure SpatialCutoff [DecidableEq ι] (dist : ι → ι → ℕ) (s r : ℕ) (K : ℝ) where
  cut : SiteMatrix ι → SiteMatrix ι
  range_cut : ∀ A, InRange dist r (cut A)
  norm_cut : ∀ A, ‖cut A‖ ≤ K * ‖A‖
  error_cut : ∀ A, hsNorm (A - cut A) ≤ tailNorm dist s A

section

private def entries (A : SiteMatrix ι) : EuclideanSpace ℂ (ι × ι) :=
  toLp 2 (fun p => A p.1 p.2)

private theorem entries_sq (A : SiteMatrix ι) :
    ‖entries A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

theorem hsNorm_nonneg (A : SiteMatrix ι) : 0 ≤ hsNorm A := by
  unfold hsNorm
  positivity

theorem hsNorm_mono {A B : SiteMatrix ι} (h : ∀ i j, ‖A i j‖ ≤ ‖B i j‖) :
    hsNorm A ≤ hsNorm B := by
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg (entries A)) (norm_nonneg (entries B))).mp
  rw [entries_sq, entries_sq]
  gcongr with i j
  exact h i j

theorem hsNorm_add_le (A B : SiteMatrix ι) : hsNorm (A+B) ≤ hsNorm A + hsNorm B := by
  unfold hsNorm
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le (entries A) (entries B)) (Real.sqrt_nonneg _)

theorem hsNorm_adjoint (A : SiteMatrix ι) : hsNorm Aᴴ = hsNorm A := by
  apply congrArg (· / Real.sqrt (Fintype.card ι))
  apply (sq_eq_sq₀ (norm_nonneg (entries Aᴴ)) (norm_nonneg (entries A))).mp
  simp only [entries_sq, Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

theorem hsNorm_mul_left [DecidableEq ι] (A B : SiteMatrix ι) : hsNorm (A * B) ≤ ‖A‖ * hsNorm B := by
  have h (j : ι) : (∑ i, ‖(A * B) i j‖ ^ 2) ≤ ‖A‖ ^ 2 * ∑ i, ‖B i j‖ ^ 2 := by
    let v : EuclideanSpace ℂ ι := toLp 2 fun i => B i j
    have hv := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec v) 2
    simpa [mul_pow, EuclideanSpace.norm_sq_eq, Matrix.mul_apply, Matrix.mulVec, dotProduct, v, EuclideanSpace.equiv] using hv
  have hall := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h j
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (f := fun j i => ‖B i j‖ ^ 2)] at hall
  have hh : ‖entries (A * B)‖ ≤ ‖A‖ * ‖entries B‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    simpa only [entries_sq, mul_pow] using hall
  unfold hsNorm
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _)

theorem tailNorm_le_hsNorm (dist : ι → ι → ℕ) (R : ℕ) (A : SiteMatrix ι) :
    tailNorm dist R A ≤ hsNorm A :=
  hsNorm_mono fun i j => by simp [farPart]; split <;> simp

theorem tailNorm_add_le (dist : ι → ι → ℕ) (R : ℕ) (A B : SiteMatrix ι) :
    tailNorm dist R (A + B) ≤ tailNorm dist R A + tailNorm dist R B := by
  have h : farPart dist R (A+B) = farPart dist R A + farPart dist R B := by
    ext i j
    by_cases e : R < dist i j <;> simp [farPart, e]
  exact (congrArg hsNorm h).le.trans (hsNorm_add_le _ _)

theorem tailNorm_approx {dist : ι → ι → ℕ} {R : ℕ} (A : SiteMatrix ι)
    {B : SiteMatrix ι} (h : InRange dist R B) : tailNorm dist R A ≤ hsNorm (A-B) :=
  hsNorm_mono fun i j => by
    by_cases e : R < dist i j <;> simp [farPart, e, h i j]

theorem hsNorm_mul_right [DecidableEq ι] (A B : SiteMatrix ι) : hsNorm (A*B) ≤ hsNorm A * ‖B‖ := by
  classical
  rw [← hsNorm_adjoint (A*B), Matrix.conjTranspose_mul]
  simpa [Matrix.l2_opNorm_conjTranspose, hsNorm_adjoint, mul_comm] using hsNorm_mul_left Bᴴ Aᴴ

end

theorem InRange.mul {dist : ι → ι → ℕ} (tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {s r : ℕ} {A B : SiteMatrix ι} (hA : InRange dist s A) (hB : InRange dist r B) :
    InRange dist (s+r) (A*B) := by
  intro i k h
  apply Finset.sum_eq_zero
  intro j _
  have := tri i j k
  change A i j * B j k = 0
  by_cases h₁ : s < dist i j
  · rw [hA i j h₁, zero_mul]
  · rw [hB j k (by omega), mul_zero]

omit [Fintype ι] in
theorem InRange.one [DecidableEq ι] {dist : ι → ι → ℕ} (self : ∀ i, dist i i = 0) :
    InRange dist 0 (1 : SiteMatrix ι) := by
  intro i j h
  have : i ≠ j := by rintro rfl; simp [self] at h
  simp [this]

theorem InRange.pow [DecidableEq ι] {dist : ι → ι → ℕ} (self : ∀ i, dist i i = 0)
    (tri : ∀ i j k, dist i k ≤ dist i j + dist j k) {r : ℕ} {A : SiteMatrix ι}
    (hA : InRange dist r A) (m : ℕ) : InRange dist (m*r) (A^m) := by
  induction m with
  | zero => simpa using InRange.one self
  | succ m ih => simpa [pow_succ, Nat.succ_mul] using ih.mul tri hA

/-- Telescoping in normalized Hilbert–Schmidt norm costs one spatial error.
The other factors are bounded in operator norm, uniformly in volume. -/
theorem hsNorm_pow_sub [DecidableEq ι] [Nonempty ι] {A B : SiteMatrix ι} {k : ℝ} (hk : 0 ≤ k)
    (ha : ‖A‖ ≤ k) (hb : ‖B‖ ≤ k) (m : ℕ) :
    hsNorm (A^(m+1) - B^(m+1)) ≤ (m+1 : ℕ) * k^m * hsNorm (A-B) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hid : A^(m+2)-B^(m+2) = (A^(m+1)-B^(m+1))*A + B^(m+1)*(A-B) := by
      rw [pow_succ A (m+1), pow_succ B (m+1)]
      noncomm_ring
    rw [hid]
    calc
      _ ≤ hsNorm ((A^(m+1)-B^(m+1))*A) + hsNorm (B^(m+1)*(A-B)) := hsNorm_add_le _ _
      _ ≤ hsNorm (A^(m+1)-B^(m+1))*‖A‖ + ‖B^(m+1)‖*hsNorm (A-B) :=
        add_le_add (hsNorm_mul_right _ _) (hsNorm_mul_left _ _)
      _ ≤ ((m+1 : ℕ)*k^m*hsNorm (A-B))*k + k^(m+1)*hsNorm (A-B) := by
        exact add_le_add (mul_le_mul ih ha (norm_nonneg _) (mul_nonneg (by positivity) (hsNorm_nonneg _)))
          (mul_le_mul_of_nonneg_right ((norm_pow_le _ _).trans
            (pow_le_pow_left₀ (norm_nonneg _) hb _)) (hsNorm_nonneg _))
      _ = _ := by push_cast; ring

end Renyi2
