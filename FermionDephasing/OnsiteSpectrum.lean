import FermionDephasing.Proofs.Renyi2.SpectrumBound

/-! Onsite Rényi-2 spectral bounds for odd probes and the sharper hopping bound. -/

noncomputable section
open Matrix Renyi2 Renyi2.Slater
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace FermionDephasing
open Proofs Proofs.Renyi2Spectrum

/-- For any onsite odd contractions, the complex spectrum lies in the real interval [0, 2 cosh g].
For annihilation probes the upper bound improves to one when 2κ² ≥ 1 and
to 1/(2κ√(1−κ²)) otherwise, where κ = exp(−g). -/
theorem renyiTwoSpectrum {V : ℕ} {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ)
    (α β : Fin V → ℂ) (hO : ∀ i, ‖onsiteOddProbe α β i‖ ≤ 1) :
    let O := onsiteOddProbe α β
    let ρg := dephased g 1 ψ
    let P₂ := renyiTwoMatrix ρg O
    let κ := Real.exp (-g)
    ∀ z ∈ spectrum ℂ P₂, z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 2 * Real.cosh g ∧
      (O = annih → z.re ≤ hoppingConstant κ) := by
  intro O ρg P₂ κ z hz
  obtain ⟨h₀, h₁⟩ := onsiteOddSpectrumBounds hg ψ α β hO
  have hP : P₂.IsHermitian := h₀.posSemidef.isHermitian
  obtain ⟨x, hx, hxz⟩ := hP.spectrum_eq_image_range ▸ hz
  have hx' : x ∈ spectrum ℝ P₂ := hP.spectrum_real_eq_range_eigenvalues.symm ▸ hx
  have upper (r : ℝ) (h : P₂ ≤ algebraMap ℝ _ r) : x ≤ r :=
    (le_algebraMap_iff_spectrum_le hP.isSelfAdjoint).mp h x hx'
  rw [← show (x : ℂ) = z from hxz]
  refine ⟨rfl, spectrum_nonneg_of_nonneg h₀ hx', upper _ ?_, fun hhop => upper _ ?_⟩
  · simpa only [Algebra.algebraMap_eq_smul_one] using h₁
  · have ha : onsiteOddProbe (V := V) 1 0 = annih := by
      funext i
      simp [onsiteOddProbe]
    change renyiTwoMatrix _ O ≤ _
    rw [hhop, ← ha]
    exact onsiteHoppingUpper hg ψ

end FermionDephasing
