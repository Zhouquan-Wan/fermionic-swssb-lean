import FermionDephasing.Proofs.Renyi2.Gaussian

/-! The Gaussian phase channel acts by Schur multiplication. Each configuration
has a charge vector whose coordinates for patch labels are indicator functions. -/

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace FermionDephasing.Proofs

variable {n k : Type*} [Fintype k]

def phaseKernel (q : n → k → ℝ) («Σ» : Matrix k k ℝ) : Matrix n n ℂ :=
  fun x y => (Real.exp (-((q x - q y) ⬝ᵥ («Σ» *ᵥ (q x - q y))) / 2) : ℂ)

def phaseChannel (q : n → k → ℝ) («Σ» : Matrix k k ℝ) (ρ : Matrix n n ℂ) :=
  (phaseKernel q «Σ»).hadamard ρ

@[simp] theorem phaseKernel_diag (q : n → k → ℝ) («Σ» : Matrix k k ℝ) (x : n) :
    phaseKernel q «Σ» x x = 1 := by simp [phaseKernel]

theorem phaseChannel_trace [Fintype n] (q : n → k → ℝ) («Σ» : Matrix k k ℝ)
    (ρ : Matrix n n ℂ) : (phaseChannel q «Σ» ρ).trace = ρ.trace := by
  simp [trace, diag, phaseChannel, hadamard_apply]

theorem phaseChannel_add (q : n → k → ℝ) («Σ» T : Matrix k k ℝ) (ρ : Matrix n n ℂ) :
    phaseChannel q («Σ» + T) ρ = phaseChannel q T (phaseChannel q «Σ» ρ) := by
  ext x y
  simp only [phaseChannel, hadamard_apply, phaseKernel, add_mulVec, dotProduct_add,
    neg_add_rev, add_div, Real.exp_add, Complex.ofReal_mul, mul_assoc]

theorem phaseKernel_psd [Fintype n] [DecidableEq k] (q : n → k → ℝ)
    {«Σ» : Matrix k k ℝ} (hCov : Matrix.PosSemidef «Σ») : (phaseKernel q «Σ»).PosSemidef := by
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hCov.nonneg
  have hgram : «Σ» = Tᵀ * T := by simpa [Matrix.star_eq_conjTranspose] using hT
  let f (x : n) (j : k) := Real.sqrt 2 * (T *ᵥ q x) j
  convert Renyi2.gaussian_psd f using 1
  ext x y
  let z := q x - q y
  have hi (j : k) : f x j - f y j = Real.sqrt 2 * (T *ᵥ z) j := by
    simp [f, z, Matrix.mulVec_sub, mul_sub]
  have he : (T *ᵥ z) ⬝ᵥ (T *ᵥ z) = z ⬝ᵥ («Σ» *ᵥ z) := by
    rw [hgram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  have hsum : ∑ j, (f x j - f y j)^2 = 2 * (z ⬝ᵥ («Σ» *ᵥ z)) := by
    rw [← he]
    simp only [hi, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), ← Finset.mul_sum]
    simp only [dotProduct, sq]
  change (Real.exp (-(z ⬝ᵥ («Σ» *ᵥ z)) / 2) : ℂ) =
    (Real.exp (-(∑ j, (f x j - f y j)^2) / 4) : ℂ)
  rw [hsum]
  congr 2
  ring

theorem phaseChannel_psd [Fintype n] [DecidableEq k] (q : n → k → ℝ)
    {«Σ» : Matrix k k ℝ} (hCov : Matrix.PosSemidef «Σ») {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (phaseChannel q «Σ» ρ).PosSemidef := (phaseKernel_psd q hCov).hadamard hρ

/-- All nonzero matrix entries of the transition connect configurations
whose phase charges differ by the same vector. -/
def FixedChargeShift (q : n → k → ℝ) (A : Matrix n n ℂ) : Prop :=
  ∃ d : k → ℝ, ∀ x y, A x y ≠ 0 → q x - q y = d

theorem phaseChannel_transition [Fintype n] (q : n → k → ℝ) («Σ» : Matrix k k ℝ)
    {A : Matrix n n ℂ} (hA : FixedChargeShift q A) (ρ : Matrix n n ℂ) :
    phaseChannel q «Σ» (A * ρ * Aᴴ) = A * phaseChannel q «Σ» ρ * Aᴴ := by
  obtain ⟨d, hd⟩ := hA
  ext x y
  simp only [phaseChannel, hadamard_apply, mul_apply, conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases hx : A x u = 0
  · simp [hx]
  by_cases hy : A y v = 0
  · simp [hy]
  have h : q x - q y = q u - q v := by
    have h₁ := hd x u hx
    have h₂ := hd y v hy
    rw [← h₂] at h₁
    funext j
    have hxy := congrFun h₁ j
    simp only [Pi.sub_apply] at hxy ⊢
    linarith
  simp only [phaseKernel, h]
  ring

end FermionDephasing.Proofs
