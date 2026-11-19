module

public import Renyi2.SlaterPhysical
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! The merged occupation sum is the physical trace-ratio Rényi-2 correlator. -/
@[expose] public section
noncomputable section
open Matrix
open scoped Matrix
namespace Renyi2.Slater

variable {V : ℕ}

/-- The exact dephased density matrix in the occupation-number basis. -/
def dephased (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ) (ψ : Config V → ℂ) :
    Matrix (Config V) (Config V) ℂ := fun X Y =>
  ψ X * star (ψ Y) * (dephasingKernel (t/2) Γ X Y : ℂ)

/-- Opposite-insertion Hilbert–Schmidt trace ratio, in the convention of Eq. (renyi). -/
def renyiHopping (ρ : Matrix (Config V) (Config V) ℂ) (i j : Fin V) : ℝ :=
  (ρ * hop i j * ρ * (hop i j)ᴴ).trace.re / (ρ * ρ).trace.re

private theorem dephasingKernel_symm (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ)
    (X Y : Config V) : dephasingKernel t Γ Y X = dephasingKernel t Γ X Y := by
  unfold dephasingKernel
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem dephasingKernel_half (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ)
    (X Y : Config V) :
    (dephasingKernel (t/2) Γ X Y : ℂ) * (dephasingKernel (t/2) Γ Y X : ℂ) =
      (dephasingKernel t Γ X Y : ℂ) := by
  rw [dephasingKernel_symm (t/2) Γ X Y, ← Complex.ofReal_mul]
  unfold dephasingKernel
  rw [← Real.exp_add]
  congr 2
  ring

private theorem dephasingKernel_insert (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ)
    (i : Fin V) (X Y : Config V) (hx : i ∉ X) (hy : i ∉ Y) :
    dephasingKernel t Γ (insert i X) (insert i Y) = dephasingKernel t Γ X Y := by
  have hv (p : Fin V) :
      bit (decide (p ∈ insert i X)) - bit (decide (p ∈ insert i Y)) =
      bit (decide (p ∈ X)) - bit (decide (p ∈ Y)) := by
    by_cases h : p=i <;> simp [h,hx,hy]
  simp only [dephasingKernel, hv]

private theorem lowered_entry (A : Matrix (Config V) (Config V) ℂ)
    (i : Fin V) (X Y : Config V) :
    (annih i * A * (annih i)ᴴ) X Y =
      if i ∉ X ∧ i ∉ Y then phase i X * phase i Y * A (insert i X) (insert i Y) else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, annih]
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;>
    simp [hx,hy, ite_mul, apply_ite, eq_comm]
  ring

private theorem lowered_dephased (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ) (ψ : Config V → ℂ)
    (i : Fin V) (X Y : Config V) :
    (annih i * dephased t Γ ψ * (annih i)ᴴ) X Y =
      lower i ψ X * star (lower i ψ Y) * (dephasingKernel (t/2) Γ X Y : ℂ) := by
  rw [lowered_entry]
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;>
    simp [hx,hy, lower, dephased, dephasingKernel_insert]
  ring

private theorem dephased_purity (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ) (ψ : Config V → ℂ) :
    (dephased t Γ ψ * dephased t Γ ψ).trace.re = purity (dephasingKernel t Γ) ψ := by
  apply congrArg Complex.re
  simp only [Matrix.trace, diag, Matrix.mul_apply, dephased, bilin, density,
    Complex.normSq_eq_conj_mul_self, Complex.star_def, map_mul, Complex.conj_conj]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  linear_combination (norm := ring) dephasingKernel_half t Γ X Y *
    (ψ X * (starRingEnd ℂ) (ψ X) * ψ Y * (starRingEnd ℂ) (ψ Y))

private theorem lowered_trace (ρ : Matrix (Config V) (Config V) ℂ) (i j : Fin V) :
    (ρ * hop i j * ρ * (hop i j)ᴴ).trace =
    ((annih i * ρ * (annih i)ᴴ) * (annih j * ρ * (annih j)ᴴ)).trace := by
  simp only [hop, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (annih i)]
  simp only [Matrix.mul_assoc]

theorem renyiHopping_eq_hopping (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ)
    (ψ : Config V → ℂ) (i j : Fin V) :
    renyiHopping (dephased t Γ ψ) i j = hopping (dephasingKernel t Γ) ψ i j := by
  unfold renyiHopping hopping
  rw [dephased_purity, lowered_trace]
  congr 2
  change (∑ X, ∑ Y, (annih i * dephased t Γ ψ * (annih i)ᴴ) X Y *
      (annih j * dephased t Γ ψ * (annih j)ᴴ) Y X) = _
  simp only [lowered_dephased, bilin, holeCoeff, star_mul', star_star]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  linear_combination (norm := ring) dephasingKernel_half t Γ X Y *
    (lower i ψ X * star (lower j ψ X) * star (lower i ψ Y) * lower j ψ Y)

end Renyi2.Slater
