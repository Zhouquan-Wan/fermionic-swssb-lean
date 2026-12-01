import FermionDephasing.Proofs.Renyi2.SpectrumProbe

/-! Single-replica exchange: after reversing the second occupation transition,
the off-diagonal physical Gram entries change sign, giving Eq. (S29). -/

open Renyi2 Matrix
open scoped Matrix ComplexOrder
noncomputable section
namespace FermionDephasing.Proofs.Renyi2Spectrum
variable {V : ℕ}

def transition (α β : Fin V → ℂ) (ψ : Config V → ℂ) (i : Fin V) (X Y : Config V) : ℂ :=
  weight α β i X * star (weight α β i Y) * ψ (flipAt i X) * star (ψ (flipAt i Y))

def reversedTransition (α β : Fin V → ℂ) (ψ : Config V → ℂ) (i : Fin V) (X Y : Config V) : ℂ :=
  weight α β i X * star (weight β α i Y) * ψ (flipAt i X) * ψ (flipAt i Y)

def physicalColumns (t : ℝ) (α β : Fin V → ℂ) (ψ : Config V → ℂ) :
    Matrix (Config V × Config V) (Fin V) ℂ :=
  fun p i => (siteKernel t p.1 p.2 : ℂ) * transition α β ψ i p.1 p.2

def companionColumns (t κ : ℝ) (α β : Fin V → ℂ) (ψ : Config V → ℂ) :
    Matrix (Config V × Config V) (Fin V) ℂ :=
  fun p i => (siteKernel t p.1 p.2 : ℂ) * (siteFactor κ i p.1 p.2 : ℂ) * reversedTransition α β ψ i p.1 p.2

theorem kernel_squared {t κ : ℝ} (ht : t*t = κ) (X Y : Config V) :
    (siteKernel t X Y : ℂ) * (siteKernel t X Y : ℂ) = (siteKernel κ X Y : ℂ) := by
  rw [← Complex.ofReal_mul]
  congr 1
  simp only [siteKernel, ← mul_pow, ht]

theorem exchanged_term (α β : Fin V → ℂ) (ψ : Config V → ℂ) {i j : Fin V} (h : i ≠ j)
    (X Y : Config V) :
    let Y' := flipAt i (flipAt j Y)
    star (transition α β ψ i X Y') * transition α β ψ j X Y' =
      -(star (reversedTransition α β ψ i X Y) * reversedTransition α β ψ j X Y) := by
  dsimp only
  have hcancel : flipAt j (flipAt i (flipAt j Y)) = flipAt i Y := by
    rw [flipAt_comm i j Y, flipAt_invol]
  simp only [transition, reversedTransition, star_mul', star_star, flipAt_invol, hcancel]
  linear_combination (norm := ring) weight_exchange α β h Y *
    (star (weight α β i X) * weight α β j X * star (ψ (flipAt i X)) * ψ (flipAt j X) *
      star (ψ (flipAt i Y)) * ψ (flipAt j Y))

theorem physical_offdiag {t κ : ℝ} (ht : t*t = κ) (hκ : κ ≠ 0)
    (α β : Fin V → ℂ) (ψ : Config V → ℂ) {i j : Fin V} (h : i ≠ j) :
    let B := physicalColumns t α β ψ
    let C := companionColumns t κ α β ψ
    (Bᴴ * B) i j = -(Cᴴ * C) i j := by
  dsimp only
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro X _
  let f (Y : Config V) := star (physicalColumns t α β ψ (X,Y) i) * physicalColumns t α β ψ (X,Y) j
  change ∑ Y, f Y = _
  rw [← sum_flipAt i f, ← sum_flipAt j (fun Y => f (flipAt i Y))]
  apply Finset.sum_congr rfl
  intro Y _
  dsimp only [f, physicalColumns, companionColumns]
  let Y' := flipAt i (flipAt j Y)
  change star ((siteKernel t X Y' : ℂ) * _) * ((siteKernel t X Y' : ℂ) * _) = _
  have hkernel := congrArg Complex.ofReal (kernel_flip_pair hκ h X Y)
  simp only [Complex.ofReal_mul] at hkernel
  have he := exchanged_term α β ψ h X Y
  change star (transition α β ψ i X Y') * transition α β ψ j X Y' = _ at he
  calc
    _ = (siteKernel κ X Y' : ℂ) * (star (transition α β ψ i X Y') * transition α β ψ j X Y') := by
      rw [← kernel_squared ht]; simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    _ = _ := by
      rw [he, show (siteKernel κ X Y' : ℂ) = _ from hkernel, ← kernel_squared ht]
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; ring

theorem companion_eq {t κ : ℝ} (ht : t*t = κ) (hκ : κ ≠ 0)
    (α β : Fin V → ℂ) (ψ : Config V → ℂ) :
    let B := physicalColumns t α β ψ
    let C := companionColumns t κ α β ψ
    Bᴴ * B + Cᴴ * C = diagonal (fun i => (Bᴴ * B) i i + (Cᴴ * C) i i) := by
  intro B C
  ext i j
  by_cases h : i = j
  · subst j; simp
  · simp [Matrix.diagonal_apply_ne _ h, B, C, physical_offdiag ht hκ α β ψ h]

theorem trace_eq_columns (g : ℝ) (α β : Fin V → ℂ) (ψ : Config V → ℂ) (i j : Fin V) :
    let ρ := Slater.dephased g 1 ψ
    let O := onsiteOddProbe α β
    let B := physicalColumns (Real.exp (-(g/2))) α β ψ
    (ρ * ((O i)ᴴ * O j) * ρ * ((O i)ᴴ * O j)ᴴ).trace = (Bᴴ * B) i j := by
  intro ρ O B
  let L (k : Fin V) := O k * ρ * (O k)ᴴ
  have hL (k X Y) : L k X Y = B (X,Y) k := by
    simp only [L, O, ρ, B, physicalColumns, transition, probe_sandwich_apply, density_entry,
      kernel_flip_both]
    ring
  have hh (k) : (L k).IsHermitian := by
    simp [L, IsHermitian, Matrix.mul_assoc, (density_hermitian g ψ).eq, ρ]
  have htrace : (ρ * ((O i)ᴴ * O j) * ρ * ((O i)ᴴ * O j)ᴴ).trace = (L i * L j).trace := by
    simp only [L, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (O i)]
    simp only [Matrix.mul_assoc]
  rw [htrace, ← (hh i).eq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, hL]
  exact Finset.sum_comm

theorem purity_eq_siteSum (g : ℝ) (ψ : Config V → ℂ) :
    let ρ := Slater.dephased g 1 ψ
    (ρ*ρ).trace = (siteSum (Real.exp (-g)) ψ 1 : ℂ) := by
  intro ρ
  have ht : Real.exp (-(g/2)) * Real.exp (-(g/2)) = Real.exp (-g) := by rw [← Real.exp_add]; congr 1; ring
  simp only [ρ, Matrix.trace, Matrix.diag, Matrix.mul_apply, siteSum, Complex.ofReal_sum,
    Complex.ofReal_mul, Pi.one_apply, mul_one, density_entry]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  rw [← kernel_squared ht, siteKernel_symm (Real.exp (-(g/2))) Y X, Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def]
  ring

theorem renyiTwoMatrix_gram (g : ℝ) (α β : Fin V → ℂ) (ψ : Config V → ℂ) :
    let B := physicalColumns (Real.exp (-(g/2))) α β ψ
    renyiTwoMatrix (Slater.dephased g 1 ψ) (onsiteOddProbe α β) =
      (siteSum (Real.exp (-g)) ψ 1)⁻¹ • (Bᴴ * B) := by
  ext i j
  change _ / _ = _
  rw [trace_eq_columns, purity_eq_siteSum]
  simp [div_eq_inv_mul, Complex.real_smul]

end FermionDephasing.Proofs.Renyi2Spectrum
