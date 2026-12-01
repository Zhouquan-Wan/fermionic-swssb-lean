import FermionDephasing.Proofs.Renyi2.Dephased
import Mathlib.Tactic

/-! Occupation weights and single-site changes in the doubled state of Eq. (S28). -/

open Renyi2 Matrix
noncomputable section
namespace FermionDephasing.Proofs.Renyi2Spectrum

variable {V : ℕ}

def siteKernel (κ : ℝ) (X Y : Config V) : ℝ := κ ^ (symmDiff X Y).card

def siteSum (κ : ℝ) (ψ : Config V → ℂ) (f : Config V → Config V → ℝ) : ℝ :=
  ∑ X, ∑ Y, siteKernel κ X Y * Complex.normSq (ψ X) * Complex.normSq (ψ Y) * f X Y

def siteFactor (κ : ℝ) (i : Fin V) (X Y : Config V) : ℝ :=
  if i ∈ X ↔ i ∈ Y then κ else κ⁻¹

def flipAt (i : Fin V) (X : Config V) : Config V := if i ∈ X then X.erase i else insert i X

@[simp] theorem flipAt_mem (i : Fin V) (X : Config V) : i ∈ flipAt i X ↔ i ∉ X := by
  by_cases h : i ∈ X <;> simp [flipAt, h]

@[simp] theorem flipAt_mem_ne {i j : Fin V} (h : i ≠ j) (X : Config V) :
    i ∈ flipAt j X ↔ i ∈ X := by
  by_cases hj : j ∈ X <;> simp [flipAt, hj, h]

@[simp] theorem flipAt_invol (i : Fin V) (X : Config V) : flipAt i (flipAt i X) = X := by
  ext k
  by_cases hk : k = i
  · subst k; simp
  · simp [hk]

theorem flipAt_comm (i j : Fin V) (Y : Config V) :
    flipAt i (flipAt j Y) = flipAt j (flipAt i Y) := by
  by_cases h : i = j
  · subst j; rfl
  ext k
  by_cases hi : k = i
  · subst k; simp [h]
  by_cases hj : k = j
  · subst k; simp [Ne.symm h]
  simp [hi, hj]

def flipPerm (i : Fin V) : Config V ≃ Config V :=
  ⟨flipAt i, flipAt i, flipAt_invol i, flipAt_invol i⟩

theorem sum_flipAt {M : Type*} [AddCommMonoid M] (i : Fin V) (f : Config V → M) :
    ∑ X, f (flipAt i X) = ∑ X, f X := (flipPerm i).sum_comp f

theorem kernel_flip_both (κ : ℝ) (i : Fin V) (X Y : Config V) :
    siteKernel κ (flipAt i X) (flipAt i Y) = siteKernel κ X Y := by
  apply congrArg (fun S : Config V => κ ^ S.card)
  ext k
  by_cases hk : k = i
  · subst k; simp [Finset.mem_symmDiff]; tauto
  · simp [Finset.mem_symmDiff, hk]

theorem kernel_flip_right {κ : ℝ} (hκ : κ ≠ 0) (i : Fin V) (X Y : Config V) :
    siteKernel κ X (flipAt i Y) = siteFactor κ i X Y * siteKernel κ X Y := by
  classical
  let S := symmDiff X Y
  have H : symmDiff X (flipAt i Y) = flipAt i S := by
    ext k
    by_cases hk : k = i
    · subst k; simp [S, Finset.mem_symmDiff]; tauto
    · simp [S, Finset.mem_symmDiff, hk]
  change κ ^ (symmDiff X (flipAt i Y)).card = _ * κ ^ S.card
  rw [H]
  by_cases h : i ∈ X ↔ i ∈ Y
  · have hi : i ∉ S := by simp only [S, Finset.mem_symmDiff]; tauto
    simp [siteFactor, h, flipAt, hi, pow_succ, mul_comm]
  · have hi : i ∈ S := by simp only [S, Finset.mem_symmDiff]; tauto
    have hcard : S.card = (S.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
    simp only [siteFactor, ite_eq_right h, flipAt, ite_eq_left hi, hcard, pow_succ]
    field_simp

@[simp] theorem factor_flip_both (κ : ℝ) (i : Fin V) (X Y : Config V) :
    siteFactor κ i (flipAt i X) (flipAt i Y) = siteFactor κ i X Y := by
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [siteFactor, hx, hy]

theorem kernel_flip_pair {κ : ℝ} (hκ : κ ≠ 0) {i j : Fin V} (h : i ≠ j) (X Y : Config V) :
    siteKernel κ X (flipAt i (flipAt j Y)) =
      siteFactor κ i X Y * siteFactor κ j X Y * siteKernel κ X Y := by
  simp [kernel_flip_right hκ, siteFactor, h, mul_assoc]

theorem siteKernel_symm (κ : ℝ) (X Y : Config V) : siteKernel κ Y X = siteKernel κ X Y := by
  simp [siteKernel, symmDiff_comm]

theorem dephasingKernel_onsite (t : ℝ) (X Y : Config V) :
    Slater.dephasingKernel t 1 X Y = siteKernel (Real.exp (-t)) X Y := by
  have hc (i : Fin V) : (Slater.bit (decide (i ∈ X)) - Slater.bit (decide (i ∈ Y))) ^ 2 =
      (if i ∈ symmDiff X Y then (1 : ℝ) else 0) := by
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [Slater.bit, hx, hy, Finset.mem_symmDiff]
  simp [Slater.dephasingKernel, Matrix.one_apply, ite_mul, ← sq, hc, siteKernel, ← Real.exp_nat_mul, mul_comm]

end FermionDephasing.Proofs.Renyi2Spectrum
