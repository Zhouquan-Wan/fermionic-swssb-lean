import FermionDephasing.Proofs.Renyi2.Nambu

/-! Diagonal filtering sends the occupied Nambu subspace to its weighted image.
The normalized physical covariance is its orthogonal projector. -/

noncomputable section
open Matrix Renyi2 Renyi2.Slater
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace FermionDephasing.Proofs.Renyi2.Nambu

variable {V : ℕ}

theorem covariance_le_mass (ψ : Config V → ℂ) :
    covariance ψ ≤ mass ψ • (1 : Matrix (Mode V) (Mode V) ℂ) := by
  have he := complement_gram ψ
  rw [Complex.coe_smul] at he
  rw [Matrix.le_iff, ← he, add_sub_cancel_left]
  exact posSemidef_conjTranspose_mul_self _

theorem filteredCovariance_psd (h : Fin V → ℝ) (ψ : Config V → ℂ) :
    (filteredCovariance h ψ).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  apply smul_nonneg _ (Matrix.nonneg_iff_posSemidef.mpr (covariance_psd _))
  exact inv_nonneg.mpr (mass_nonneg _)

theorem filteredCovariance_le_one (h : Fin V → ℝ) (ψ : Config V → ℂ) (hn : mass ψ = 1) :
    filteredCovariance h ψ ≤ 1 := by
  have he := smul_le_smul_of_nonneg_left (covariance_le_mass (filterState (halfWeight h) ψ))
    (inv_nonneg.mpr (sampleMass_pos h ψ hn).le)
  change filteredCovariance h ψ ≤ (sampleMass h ψ)⁻¹ • sampleMass h ψ • 1 at he
  simpa only [smul_smul,inv_mul_cancel₀ (sampleMass_pos h ψ hn).ne',one_smul] using he

theorem filtered_occupied (h : Fin V → ℝ) (ψ : Config V → ℂ) (hn : mass ψ = 1)
    (hp : IsPureGaussian ψ) :
    filteredCovariance h ψ * (weight h * covariance ψ) = weight h * covariance ψ := by
  let φ := filterState (halfWeight h) ψ
  have hz : complementColumns φ * (weight h * covariance ψ) = 0 := by
    rw [complement_filter, ← Matrix.mul_assoc, Matrix.mul_assoc _ (weight (-h)),
      weight_inv,Matrix.mul_one,Matrix.mul_assoc,complement_zero _ hn hp,Matrix.mul_zero]
  have he := congrArg (fun A : Matrix (Mode V) (Mode V) ℂ => A * (weight h * covariance ψ))
    (complement_gram φ)
  simp only [Matrix.add_mul,Matrix.mul_assoc (complementColumns φ)ᴴ,hz,Matrix.mul_zero,add_zero,
    Matrix.smul_mul,Matrix.one_mul] at he
  rw [Complex.coe_smul] at he
  change (sampleMass h ψ)⁻¹ • covariance φ * _ = _
  rw [Matrix.smul_mul,he,smul_smul]
  change ((sampleMass h ψ)⁻¹ * sampleMass h ψ) • _ = _
  rw [inv_mul_cancel₀ (sampleMass_pos h ψ hn).ne',one_smul]

theorem filtered_support (h : Fin V → ℝ) (ψ : Config V → ℂ) (hp : IsPureGaussian ψ) :
    covariance ψ * (weight (-h) * filteredCovariance h ψ) =
      weight (-h) * filteredCovariance h ψ := by
  let φ := filterState (halfWeight h) ψ
  have hc : columns φ * weight (-h) = fockWeight h * columns ψ := by
    rw [columns_filter,Matrix.mul_assoc _ (weight h),weight_mul_inv,Matrix.mul_one]
  have he : (filteredCovariance h ψ * weight (-h)) * covariance ψ =
      filteredCovariance h ψ * weight (-h) := by
    simp only [filteredCovariance,covariance,Matrix.smul_mul]
    change _ • ((columns φ)ᴴ * columns φ * weight (-h) * covariance ψ) =
      _ • ((columns φ)ᴴ * columns φ * weight (-h))
    simp only [Matrix.mul_assoc (columns φ)ᴴ,hc,Matrix.mul_assoc (fockWeight h),columns_support _ hp]
  have ha := congrArg Matrix.conjTranspose he
  simpa only [conjTranspose_mul,weight_star,(covariance_psd ψ).isHermitian.eq,
    (filteredCovariance_psd h ψ).isHermitian.eq] using ha

/-- The weighted occupied subspace also determines the normalized covariance
on its orthogonal complement. -/
theorem filteredCovariance_idem (h : Fin V → ℝ) (ψ : Config V → ℂ) (hn : mass ψ = 1)
    (hp : IsPureGaussian ψ) :
    filteredCovariance h ψ * filteredCovariance h ψ = filteredCovariance h ψ := by
  let P := covariance ψ
  let Q := filteredCovariance h ψ
  let W := weight h
  let U := weight (-h)
  have h₁ : Q * (W * P) = W * P := filtered_occupied _ _ hn hp
  have h₂ : P * (U * Q) = U * Q := filtered_support _ _ hp
  have h₃ : (W * P) * (U * Q) = Q := by
    rw [Matrix.mul_assoc,h₂,← Matrix.mul_assoc,weight_mul_inv,Matrix.one_mul]
  change Q * Q = Q
  calc Q * Q = Q * ((W * P) * (U * Q)) := congrArg (Q * ·) h₃.symm
       _ = Q := by rw [← Matrix.mul_assoc,h₁,h₃]

/-- Pullback of the filtered covariance to the original occupied subspace. -/
def inverseGram (h : Fin V → ℝ) (ψ : Config V → ℂ) :=
  weight (-h) * filteredCovariance h ψ * weight (-h)

theorem inverseGram_psd (h : Fin V → ℝ) (ψ : Config V → ℂ) : (inverseGram h ψ).PosSemidef := by
  simpa only [inverseGram,weight_star] using
    (filteredCovariance_psd h ψ).conjTranspose_mul_mul_same (weight (-h))

theorem inverseGram_support (h : Fin V → ℝ) (ψ : Config V → ℂ) (hp : IsPureGaussian ψ) :
    covariance ψ * inverseGram h ψ = inverseGram h ψ := by
  rw [inverseGram,← Matrix.mul_assoc,filtered_support _ _ hp]

theorem inverseGram_inverse (h : Fin V → ℝ) (ψ : Config V → ℂ) (hn : mass ψ = 1)
    (hp : IsPureGaussian ψ) :
    (covariance ψ * (weight h * weight h)) * inverseGram h ψ = covariance ψ := by
  have he : inverseGram h ψ * ((weight h * weight h) * covariance ψ) = covariance ψ := by
    simp only [inverseGram,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (weight (-h)) (weight h),weight_inv,Matrix.one_mul,
      filtered_occupied _ _ hn hp,← Matrix.mul_assoc,weight_inv,Matrix.one_mul]
  simpa only [conjTranspose_mul,weight_star,(covariance_psd ψ).isHermitian.eq,
    (inverseGram_psd h ψ).isHermitian.eq] using congrArg Matrix.conjTranspose he

def transfer (H : ℝ) (h : Fin V → ℝ) (ψ : Config V → ℂ) := Real.exp H • inverseGram h ψ

def error (H : ℝ) (h : Fin V → ℝ) := 1 - Real.exp (-H) • (weight h * weight h)

theorem transfer_recurrence (H : ℝ) (h : Fin V → ℝ) (ψ : Config V → ℂ)
    (hn : mass ψ = 1) (hp : IsPureGaussian ψ) :
    transfer H h ψ = covariance ψ + (covariance ψ * error H h) * transfer H h ψ := by
  simp only [transfer,error,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,inverseGram_support _ _ hp,inverseGram_inverse _ _ hn hp,smul_sub,smul_smul,
    ← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  abel

end FermionDephasing.Proofs.Renyi2.Nambu
