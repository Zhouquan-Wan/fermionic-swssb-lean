import FermionDephasing.Proofs.Renyi2.SpectrumKernel
import FermionDephasing.Proofs.OnsiteProbe
import Mathlib.LinearAlgebra.Matrix.Hermitian
import QICLean.Analysis.JordanBlockPower

/-! Sparse occupation-basis entries of an arbitrary one-mode odd probe. -/

open Renyi2 Matrix
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.Proofs.Renyi2Spectrum

variable {V : ℕ}

def amplitude (α β : Fin V → ℂ) (i : Fin V) (X : Config V) : ℂ :=
  if i ∈ X then β i else α i

def weight (α β : Fin V → ℂ) (i : Fin V) (X : Config V) : ℂ :=
  phase i X * amplitude α β i X

theorem probe_apply (α β : Fin V → ℂ) (i : Fin V) (X Y : Config V) :
    onsiteOddProbe α β i X Y = if flipAt i X = Y then weight α β i X else 0 := by
  change (α i • Fock.annih i + β i • (Fock.annih i)ᴴ) X Y = _
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, adjoint_annih_apply]
  by_cases hi : i ∈ X <;>
    simp [weight, amplitude, Fock.annih, flipAt, hi, mul_ite, mul_comm]

theorem phase_flipAt (i j : Fin V) (X : Config V) :
    phase i (flipAt j X) = siteSign i j * phase i X := by
  by_cases hj : j ∈ X <;> simp [flipAt, hj, phase_erase, phase_insert]

theorem amplitude_flip (α β : Fin V → ℂ) (i : Fin V) (X : Config V) :
    amplitude α β i (flipAt i X) = amplitude β α i X := by
  by_cases h : i ∈ X <;> simp [amplitude, h]

theorem amplitude_flip_ne (α β : Fin V → ℂ) {i j : Fin V} (h : i ≠ j) (X : Config V) :
    amplitude α β i (flipAt j X) = amplitude α β i X := by simp [amplitude, h]

theorem weight_flip_pair (α β : Fin V → ℂ) {i j : Fin V} (h : i ≠ j) (X : Config V) :
    weight α β i (flipAt i (flipAt j X)) = siteSign i j * weight β α i X := by
  simp [weight, phase_flipAt, amplitude_flip, amplitude_flip_ne _ _ h, mul_assoc]

theorem weight_exchange (α β : Fin V → ℂ) {i j : Fin V} (h : i ≠ j) (X : Config V) :
    weight α β i (flipAt i (flipAt j X)) * star (weight α β j (flipAt i (flipAt j X))) =
      -(weight β α i X * star (weight β α j X)) := by
  rw [weight_flip_pair α β h, flipAt_comm i j, weight_flip_pair α β h.symm]
  rcases lt_or_gt_of_ne h with hij | hij <;> simp [siteSign, hij, not_lt_of_gt hij]

theorem weight_sq (α β : Fin V → ℂ) (i : Fin V) (X : Config V) :
    Complex.normSq (weight α β i X) = Complex.normSq (amplitude α β i X) := by
  have hs : Complex.normSq (phase i X) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self]
    change star (phase i X) * phase i X = 1
    simp
  simp [weight, Complex.normSq_mul, hs]

theorem amplitude_sq_le_one (α β : Fin V → ℂ) (h : ∀ i, ‖onsiteOddProbe α β i‖ ≤ 1)
    (i : Fin V) (X : Config V) : Complex.normSq (amplitude α β i X) ≤ 1 := by
  have hn := (Matrix.norm_apply_le_l2_opNorm (onsiteOddProbe α β i) X (flipAt i X)).trans (h i)
  simp only [probe_apply, ite_true] at hn
  rw [← weight_sq]
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (weight α β i X)]

/-- The trace ratio of Eq. (11), in the index convention Aᵢⱼ = Oᵢ†Oⱼ. -/
def renyiTwoMatrix (ρ : Matrix (Config V) (Config V) ℂ) (O : Fin V → Matrix (Config V) (Config V) ℂ) :
    Matrix (Fin V) (Fin V) ℂ := fun i j =>
  (ρ * ((O i)ᴴ * O j) * ρ * ((O i)ᴴ * O j)ᴴ).trace / (ρ * ρ).trace

theorem probe_sandwich_apply (α β : Fin V → ℂ) (ρ : Matrix (Config V) (Config V) ℂ)
    (i : Fin V) (X Y : Config V) :
    (onsiteOddProbe α β i * ρ * (onsiteOddProbe α β i)ᴴ) X Y =
      weight α β i X * ρ (flipAt i X) (flipAt i Y) * star (weight α β i Y) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, probe_apply, apply_ite star,
    mul_ite, ite_mul, Finset.sum_ite_eq]

theorem density_entry (g : ℝ) (ψ : Config V → ℂ) (X Y : Config V) :
    Slater.dephased g 1 ψ X Y = ψ X * star (ψ Y) * (siteKernel (Real.exp (-(g/2))) X Y : ℂ) := by
  rw [Slater.dephased, dephasingKernel_onsite]

theorem density_hermitian (g : ℝ) (ψ : Config V → ℂ) : (Slater.dephased g 1 ψ).IsHermitian := by
  ext X Y
  simp [Matrix.conjTranspose_apply, density_entry, siteKernel_symm _ Y X, mul_comm, mul_left_comm, mul_assoc]

end FermionDephasing.Proofs.Renyi2Spectrum
