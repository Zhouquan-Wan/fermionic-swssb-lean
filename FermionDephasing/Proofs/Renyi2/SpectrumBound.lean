import FermionDephasing.Proofs.Renyi2.SpectrumDiagonal

/-! Spectrum theorem for onsite dephasing and arbitrary norm-one onsite odd probes. -/
open Renyi2 Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.Proofs.Renyi2Spectrum
variable {V : ℕ}

/-- The Rényi-2 matrix of onsite odd contractions lies between zero and 2 cosh(g) I in Loewner order. -/
theorem onsiteOddSpectrumBounds {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ) (α β : Fin V → ℂ)
    (hO : ∀ i, ‖onsiteOddProbe α β i‖ ≤ 1) :
    let P := renyiTwoMatrix (Slater.dephased g 1 ψ) (onsiteOddProbe α β)
    0 ≤ P ∧ P ≤ (2 * Real.cosh g) • (1 : Matrix (Fin V) (Fin V) ℂ) := by
  intro P
  let κ := Real.exp (-g)
  let Z := siteSum κ ψ 1
  let d (i : Fin V) := siteSum κ ψ (diagonalWeight κ α β i) / Z
  have hκ : 0 < κ := Real.exp_pos _
  have hκ₁ : κ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc : κ + κ⁻¹ = 2 * Real.cosh g := by
    simp [κ, Real.cosh_eq, Real.exp_neg]; ring
  obtain ⟨hP, hD⟩ : 0 ≤ P ∧ P ≤ diagonal fun i => (d i : ℂ) := physical_le_diagonal g α β ψ
  refine ⟨hP, hD.trans ?_⟩
  have hd (i) : d i ≤ 2 * Real.cosh g := by
    have hn := (siteSum_mono hκ.le ψ (diagonalWeight_le κ α β hO i)).trans (siteSum_factor_sq_le hκ hκ₁ ψ i)
    by_cases hz : Z = 0
    · simp [d, hz, (Real.cosh_pos g).le]
    · apply (div_le_iff₀ (lt_of_le_of_ne (siteSum_nonneg hκ.le ψ) (Ne.symm hz))).mpr
      rwa [← hc]
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.le_iff, Matrix.diagonal_sub]
  apply PosSemidef.diagonal
  intro i
  simpa [Complex.real_smul] using (sub_nonneg.mpr (show (d i : ℂ) ≤ (↑(2 * Real.cosh g) : ℂ) by exact_mod_cast hd i))

/-- The hopping constant bounds the Rényi-2 matrix for annihilation probes from above. -/
theorem onsiteHoppingUpper {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ) :
    renyiTwoMatrix (Slater.dephased g 1 ψ) (onsiteOddProbe 1 0) ≤
      algebraMap ℝ _ (hoppingConstant (Real.exp (-g))) := by
  let κ := Real.exp (-g)
  have hk : 0 < κ := Real.exp_pos _
  have hk1 : κ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc : 0 ≤ hoppingConstant κ := by unfold hoppingConstant; split <;> positivity
  apply (hopping_le_diagonal g ψ).2.trans
  rw [Matrix.algebraMap_eq_diagonal, Matrix.le_iff, Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  apply sub_nonneg.mpr
  apply Complex.real_le_real.mpr
  by_cases hz : siteSum κ ψ 1 = 0
  · change _ / siteSum κ ψ 1 ≤ hoppingConstant κ
    simpa [hz] using hc
  exact (div_le_iff₀ (lt_of_le_of_ne (siteSum_nonneg hk.le ψ) (Ne.symm hz))).mpr
    (siteSum_hopping_le hk hk1 ψ i)

end FermionDephasing.Proofs.Renyi2Spectrum
