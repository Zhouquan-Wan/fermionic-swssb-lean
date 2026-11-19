import Renyi2.SlaterPhysical
import Renyi2.Gaussian

/-! Positive Gaussian charge kernel and the one-hole Cauchy–Schwarz bound. -/
noncomputable section
open Matrix WithLp
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace
namespace Renyi2.Slater

variable {V : ℕ}

private def charge (X : Config V) (i : Fin V) := bit (decide (i ∈ X))

/-- A PSD rate factors the dephasing kernel as the ordinary Gaussian of the
transformed occupation vectors, even for a singular rate. -/
theorem dephasingKernel_psd {Γ : Matrix (Fin V) (Fin V) ℝ} (hΓ : Γ.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) : (Matrix.map (dephasingKernel t Γ) Complex.ofReal).PosSemidef := by
  obtain ⟨F, hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hΓ.nonneg
  have hFt : Γ = Fᵀ * F := by simpa [Matrix.star_eq_conjTranspose] using hF
  let f (X : Config V) (i : Fin V) := (2 * Real.sqrt t) * (F *ᵥ charge X) i
  convert gaussian_psd f using 1
  ext X Y
  let z := charge X - charge Y
  have h₁ (i : Fin V) : f X i - f Y i = (2 * Real.sqrt t) * (F *ᵥ z) i := by
    simp [f, z, Matrix.mulVec_sub, mul_sub]
  have hd : (F *ᵥ z) ⬝ᵥ (F *ᵥ z) = z ⬝ᵥ (Γ *ᵥ z) := by
    rw [hFt, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  have hz : ∑ i, (F *ᵥ z) i ^ 2 =
      ∑ i, ∑ j, (charge X i - charge Y i) * Γ i j * (charge X j - charge Y j) := by
    simpa only [dotProduct, pow_two, Matrix.mulVec, Finset.mul_sum, mul_assoc, z, Pi.sub_apply] using hd
  change (Real.exp (-t * ∑ i, ∑ j, (charge X i - charge Y i) * Γ i j *
    (charge X j - charge Y j)) : ℂ) = (Real.exp (-(∑ i, (f X i - f Y i)^2) / 4) : ℂ)
  simp only [h₁, mul_pow, ← Finset.mul_sum, hz, Real.sq_sqrt ht]
  congr 2
  ring

private theorem gram_bilin {K : Matrix (Config V) (Config V) ℝ}
    (hK : (K.map Complex.ofReal).PosSemidef) :
    ∃ f : (Config V → ℂ) → EuclideanSpace ℂ (Config V),
      ∀ v w, bilin K v w = ⟪f v, f w⟫_ℂ := by
  obtain ⟨F, hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.nonneg
  refine ⟨fun v => toLp 2 (F *ᵥ v), fun v w => ?_⟩
  have h : bilin K v w = star v ⬝ᵥ (K.map Complex.ofReal *ᵥ w) := by
    simp [bilin, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [h, hF, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, EuclideanSpace.inner_toLp_toLp,
    Matrix.star_mulVec, dotProduct_comm]
  rfl

theorem hopping_nonneg {K : Matrix (Config V) (Config V) ℝ} (hK : (K.map Complex.ofReal).PosSemidef)
    {ψ : Config V → ℂ} (hpur : 0 < purity K ψ) (i j : Fin V) :
    0 ≤ hopping K ψ i j := by
  obtain ⟨f, hf⟩ := gram_bilin hK
  have hre (u : EuclideanSpace ℂ (Config V)) : (inner ℂ u u).re = ‖u‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) u
  exact div_nonneg (by rw [hf, hre]; positivity) hpur.le

/-- Cauchy–Schwarz against the density vector with squared norm equal to the purity. -/
theorem oneHole_sq_le_hopping {K : Matrix (Config V) (Config V) ℝ}
    (hK : (K.map Complex.ofReal).PosSemidef) {ψ : Config V → ℂ}
    (hpur : 0 < purity K ψ) (i j : Fin V) :
    ‖oneHole K ψ i j‖^2 ≤ hopping K ψ i j := by
  obtain ⟨f, hf⟩ := gram_bilin hK
  have hre (u : EuclideanSpace ℂ (Config V)) : (inner ℂ u u).re = ‖u‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) u
  have h₁ : ‖f (density ψ)‖^2 = purity K ψ := by
    simp only [purity, hf, hre]
  have h₂ := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (f (density ψ)) (f (holeCoeff ψ i j))) 2
  simp only [mul_pow, h₁] at h₂
  simp only [oneHole, hopping, hf, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpur,
    div_pow, hre]
  rw [div_le_div_iff₀ (by positivity) hpur]
  nlinarith [mul_le_mul_of_nonneg_right h₂ hpur.le]

end Renyi2.Slater
