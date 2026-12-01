import FermionDephasing.Proofs.Renyi2.SpectrumExchange
import FermionDephasing.Proofs.Renyi2.SpectrumSites
import Mathlib.Analysis.Matrix.Order

/-! The one-site diagonal left by the exchange identity and its physical Loewner bounds. -/

open Renyi2 Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.Proofs.Renyi2Spectrum
variable {V : ℕ}

/-- Physical and companion site weights after the simultaneous flip of both replicas. -/
def diagonalWeight (κ : ℝ) (α β : Fin V → ℂ) (i : Fin V) (X Y : Config V) : ℝ :=
  Complex.normSq (amplitude β α i X) *
    (Complex.normSq (amplitude β α i Y) + siteFactor κ i X Y ^ 2 * Complex.normSq (amplitude α β i Y))

private theorem gram_entry (B : Matrix (Config V × Config V) (Fin V) ℂ) (i : Fin V) :
    (Bᴴ * B) i i = ((∑ X, ∑ Y, Complex.normSq (B (X,Y) i) : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self, Complex.star_def]

private theorem gram_site_sum {t κ : ℝ} (ht : t*t = κ) (α β : Fin V → ℂ) (ψ : Config V → ℂ) (i : Fin V) :
    let B := physicalColumns t α β ψ
    let C := companionColumns t κ α β ψ
    (Bᴴ*B) i i + (Cᴴ*C) i i = (siteSum κ ψ (diagonalWeight κ α β i) : ℂ) := by
  intro B C
  rw [gram_entry, gram_entry, ← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  simp only [← Finset.sum_add_distrib, siteSum]
  let f (X Y : Config V) := Complex.normSq (B (X,Y) i) + Complex.normSq (C (X,Y) i)
  change ∑ X, ∑ Y, f X Y = _
  rw [← sum_flipAt i (fun X => ∑ Y, f X Y)]
  apply Finset.sum_congr rfl
  intro X _
  rw [← sum_flipAt i (f (flipAt i X))]
  apply Finset.sum_congr rfl
  intro Y _
  have hk : siteKernel t X Y * siteKernel t X Y = siteKernel κ X Y := by
    simp only [siteKernel, ← mul_pow, ht]
  simp only [f, B, C, physicalColumns, companionColumns, transition, reversedTransition, Complex.star_def,
    Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_ofReal, weight_sq, amplitude_flip,
    flipAt_invol, kernel_flip_both, factor_flip_both, diagonalWeight]
  rw [← hk]
  ring

theorem diagonalWeight_le (κ : ℝ) (α β : Fin V → ℂ) (hO : ∀ i, ‖onsiteOddProbe α β i‖ ≤ 1)
    (i : Fin V) (X Y : Config V) : diagonalWeight κ α β i X Y ≤ 1 + siteFactor κ i X Y ^ 2 := by
  have hx (X) : Complex.normSq (amplitude β α i X) ≤ 1 := by
    simpa only [amplitude_flip] using amplitude_sq_le_one α β hO i (flipAt i X)
  unfold diagonalWeight
  calc
    _ ≤ 1 * (1 + siteFactor κ i X Y ^ 2 * 1) := by
      gcongr
      · exact add_nonneg (Complex.normSq_nonneg _) (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
      · exact hx X
      · exact hx Y
      · exact amplitude_sq_le_one α β hO i Y
    _ = _ := by ring

theorem hopping_diagonalWeight (κ : ℝ) (i : Fin V) (X Y : Config V) :
    diagonalWeight κ 1 0 i X Y =
      if i ∈ X ∧ i ∈ Y then 1 else if i ∈ X ∧ i ∉ Y then κ⁻¹ ^ 2 else 0 := by
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;>
    simp [diagonalWeight, amplitude, siteFactor, hx, hy]

theorem siteSum_mono {κ : ℝ} (hκ : 0 ≤ κ) (ψ : Config V → ℂ) {f f' : Config V → Config V → ℝ}
    (hf : ∀ X Y, f X Y ≤ f' X Y) : siteSum κ ψ f ≤ siteSum κ ψ f' := by
  unfold siteSum
  gcongr with X _ Y _
  · exact mul_nonneg (mul_nonneg (pow_nonneg hκ _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  · exact hf X Y

theorem siteSum_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (ψ : Config V → ℂ) :
    0 ≤ siteSum κ ψ 1 := by
  apply Finset.sum_nonneg
  intro X _
  apply Finset.sum_nonneg
  intro Y _
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hκ _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)) zero_le_one

/-- The normalized exchange identity. Its companion Gram matrix is positive semidefinite. -/
theorem normalized_companion (g : ℝ) (α β : Fin V → ℂ) (ψ : Config V → ℂ) :
    let κ := Real.exp (-g)
    let C := companionColumns (Real.exp (-(g/2))) κ α β ψ
    let Z := siteSum κ ψ 1
    renyiTwoMatrix (Slater.dephased g 1 ψ) (onsiteOddProbe α β) + Z⁻¹ • (Cᴴ*C) =
      diagonal (fun i => ((siteSum κ ψ (diagonalWeight κ α β i) / Z : ℝ) : ℂ)) := by
  intro κ C Z
  have ht : Real.exp (-(g/2)) * Real.exp (-(g/2)) = κ := by
    dsimp [κ]; rw [← Real.exp_add]; congr 1; ring
  rw [renyiTwoMatrix_gram]
  change Z⁻¹ • _ + Z⁻¹ • _ = _
  rw [← smul_add, companion_eq ht (Real.exp_ne_zero _) α β ψ]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, gram_site_sum ht, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_inv]
    ring
  · simp [Matrix.diagonal_apply_ne _ h]

theorem physical_le_diagonal (g : ℝ) (α β : Fin V → ℂ) (ψ : Config V → ℂ) :
    let κ := Real.exp (-g)
    let P := renyiTwoMatrix (Slater.dephased g 1 ψ) (onsiteOddProbe α β)
    0 ≤ P ∧ P ≤ diagonal (fun i => ((siteSum κ ψ (diagonalWeight κ α β i) / siteSum κ ψ 1 : ℝ) : ℂ)) := by
  intro κ P
  have hz := inv_nonneg.mpr (siteSum_nonneg (Real.exp_pos (-g)).le ψ)
  constructor
  · rw [show P = _ from renyiTwoMatrix_gram g α β ψ]
    exact ((posSemidef_conjTranspose_mul_self _).smul hz).nonneg
  · rw [← normalized_companion g α β ψ]
    exact le_add_of_nonneg_right ((posSemidef_conjTranspose_mul_self _).smul hz).nonneg

theorem hopping_le_diagonal (g : ℝ) (ψ : Config V → ℂ) :
    let κ := Real.exp (-g)
    let P := renyiTwoMatrix (Slater.dephased g 1 ψ) (onsiteOddProbe 1 0)
    0 ≤ P ∧ P ≤ diagonal (fun i => ((siteSum κ ψ
      (fun X Y => if i ∈ X ∧ i ∈ Y then 1 else if i ∈ X ∧ i ∉ Y then κ⁻¹ ^ 2 else 0) / siteSum κ ψ 1 : ℝ) : ℂ)) := by
  simpa only [show ∀ i : Fin V, diagonalWeight (Real.exp (-g)) 1 0 i = _ from
    fun i => funext (fun X => funext (hopping_diagonalWeight (Real.exp (-g)) i X))]
    using physical_le_diagonal g (1 : Fin V → ℂ) 0 ψ

end FermionDephasing.Proofs.Renyi2Spectrum
