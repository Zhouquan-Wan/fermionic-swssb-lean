import FermionDephasing.Proofs.Renyi2.Gaussian

/-! Schur form of the Gaussian phase channel in (S11). The feature of a
configuration is its vector of charges; a patch-label coordinate is its indicator. -/

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace FermionDephasing.Proofs

variable {n k : Type*} [Fintype k]

def phaseKernel (q : n → k → ℝ) (Γ : Matrix k k ℝ) : Matrix n n ℂ :=
  fun x y => (Real.exp (-((q x - q y) ⬝ᵥ (Γ *ᵥ (q x - q y))) / 2) : ℂ)

def phaseChannel (q : n → k → ℝ) (Γ : Matrix k k ℝ) (ρ : Matrix n n ℂ) :=
  (phaseKernel q Γ).hadamard ρ

@[simp] theorem phaseKernel_diag (q : n → k → ℝ) (Γ : Matrix k k ℝ) (x : n) :
    phaseKernel q Γ x x = 1 := by simp [phaseKernel]

theorem phaseChannel_trace [Fintype n] (q : n → k → ℝ) (Γ : Matrix k k ℝ)
    (ρ : Matrix n n ℂ) : (phaseChannel q Γ ρ).trace = ρ.trace := by
  simp [trace, diag, phaseChannel, hadamard_apply]

theorem phaseChannel_add (q : n → k → ℝ) (Γ T : Matrix k k ℝ) (ρ : Matrix n n ℂ) :
    phaseChannel q (Γ + T) ρ = phaseChannel q T (phaseChannel q Γ ρ) := by
  ext x y
  simp only [phaseChannel, hadamard_apply, phaseKernel, add_mulVec, dotProduct_add,
    neg_add_rev, add_div, Real.exp_add, Complex.ofReal_mul, mul_assoc]

theorem phaseKernel_psd [Fintype n] [DecidableEq k] (q : n → k → ℝ)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosSemidef) : (phaseKernel q Γ).PosSemidef := by
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hΓ.nonneg
  have hgram : Γ = Tᵀ * T := by simpa [Matrix.star_eq_conjTranspose] using hT
  let f (x : n) (j : k) := Real.sqrt 2 * (T *ᵥ q x) j
  convert Renyi2.gaussian_psd f using 1
  ext x y
  let z := q x - q y
  have hi (j : k) : f x j - f y j = Real.sqrt 2 * (T *ᵥ z) j := by
    simp [f, z, Matrix.mulVec_sub, mul_sub]
  have he : (T *ᵥ z) ⬝ᵥ (T *ᵥ z) = z ⬝ᵥ (Γ *ᵥ z) := by
    rw [hgram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  have hsum : ∑ j, (f x j - f y j)^2 = 2 * (z ⬝ᵥ (Γ *ᵥ z)) := by
    rw [← he]
    simp only [hi, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), ← Finset.mul_sum]
    simp only [dotProduct, sq]
  change (Real.exp (-(z ⬝ᵥ (Γ *ᵥ z)) / 2) : ℂ) =
    (Real.exp (-(∑ j, (f x j - f y j)^2) / 4) : ℂ)
  rw [hsum]
  congr 2
  ring

theorem phaseChannel_psd [Fintype n] [DecidableEq k] (q : n → k → ℝ)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosSemidef) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (phaseChannel q Γ ρ).PosSemidef := (phaseKernel_psd q hΓ).hadamard hρ

/-- An elementary transition changes the vector of phase charges by one fixed
increment on its support. This is the covariance used in Step 2 of Theorem S1. -/
def FixedChargeShift (q : n → k → ℝ) (A : Matrix n n ℂ) : Prop :=
  ∃ d : k → ℝ, ∀ x y, A x y ≠ 0 → q x - q y = d

theorem phaseChannel_transition [Fintype n] (q : n → k → ℝ) (Γ : Matrix k k ℝ)
    {A : Matrix n n ℂ} (hA : FixedChargeShift q A) (ρ : Matrix n n ℂ) :
    phaseChannel q Γ (A * ρ * Aᴴ) = A * phaseChannel q Γ ρ * Aᴴ := by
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
