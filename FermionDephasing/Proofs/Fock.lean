module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! The common finite occupation basis and Jordan–Wigner operators. -/

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace FermionDephasing.Fock

/-- The occupied sites, in the site order on `Fin V`. -/
abbrev Config (V : ℕ) := Finset (Fin V)

variable {V : ℕ}

/-- Jordan–Wigner sign contributed by one spectator. -/
def siteSign (i k : Fin V) : ℂ := if k < i then -1 else 1

/-- The product is minus one to the number of occupied sites below `i`. -/
def phase (i : Fin V) (X : Config V) : ℂ := ∏ k ∈ X, siteSign i k

@[simp] theorem siteSign_self (i : Fin V) : siteSign i i = 1 := by
  simp [siteSign]

@[simp] theorem siteSign_sq (i k : Fin V) : siteSign i k * siteSign i k = 1 := by
  unfold siteSign
  split <;> simp

@[simp] theorem phase_sq (i : Fin V) (X : Config V) : phase i X * phase i X = 1 := by
  simp [phase, ← Finset.prod_mul_distrib]

@[simp] theorem star_phase (i : Fin V) (X : Config V) : star (phase i X) = phase i X := by
  simp [phase, siteSign, apply_ite star]

theorem phase_insert (i k : Fin V) (X : Config V) (hk : k ∉ X) :
    phase i (insert k X) = siteSign i k * phase i X := by
  simp [phase, hk]

theorem phase_erase (i k : Fin V) (X : Config V) (hk : k ∈ X) :
    phase i (X.erase k) = siteSign i k * phase i X := by
  have h := phase_insert i k (X.erase k) (Finset.notMem_erase k X)
  rw [Finset.insert_erase hk] at h
  calc
    phase i (X.erase k) = (siteSign i k * siteSign i k) * phase i (X.erase k) := by simp
    _ = siteSign i k * phase i X := by rw [mul_assoc, ← h]

/-- Annihilation acting on occupation-basis amplitudes. -/
def lower (i : Fin V) (ψ : Config V → ℂ) (X : Config V) : ℂ :=
  if i ∈ X then 0 else phase i X * ψ (insert i X)

/-- Creation acting on occupation-basis amplitudes. -/
def raise (i : Fin V) (ψ : Config V → ℂ) (X : Config V) : ℂ :=
  if i ∈ X then phase i X * ψ (X.erase i) else 0

/-- The finite Fock matrix of the annihilation operator. -/
def annih (i : Fin V) : Matrix (Config V) (Config V) ℂ :=
  fun X Y => if i ∉ X ∧ insert i X = Y then phase i X else 0

/-- The hopping operator in the occupation basis. -/
def hop (i j : Fin V) : Matrix (Config V) (Config V) ℂ := (annih i)ᴴ * annih j

theorem annih_mulVec (i : Fin V) (ψ : Config V → ℂ) :
    (annih i).mulVec ψ = lower i ψ := by
  classical
  funext X
  by_cases hi : i ∈ X <;> simp [Matrix.mulVec, dotProduct, annih, lower, hi, ite_mul]

theorem adjoint_annih_apply (i : Fin V) (X Y : Config V) :
    (annih i)ᴴ X Y = if i ∈ X ∧ X.erase i = Y then phase i X else 0 := by
  classical
  simp only [Matrix.conjTranspose_apply, annih]
  by_cases h : i ∉ Y ∧ insert i Y = X
  · obtain ⟨hy, rfl⟩ := h
    simp [hy, phase_insert]
  · rw [ite_eq_right h, star_zero, ite_eq_right]
    rintro ⟨hi, rfl'⟩
    apply h
    rw [← rfl']
    exact ⟨Finset.notMem_erase _ _, Finset.insert_erase hi⟩

theorem adjoint_annih_mulVec (i : Fin V) (ψ : Config V → ℂ) :
    (annih i)ᴴ.mulVec ψ = raise i ψ := by
  classical
  funext X
  simp only [Matrix.mulVec, dotProduct, adjoint_annih_apply]
  by_cases hi : i ∈ X <;> simp [raise, hi, ite_mul]

theorem lower_raise_same (i : Fin V) (ψ : Config V → ℂ) (X : Config V) :
    lower i (raise i ψ) X + raise i (lower i ψ) X = ψ X := by
  by_cases hi : i ∈ X
  · simp [lower, raise, hi, phase_erase, Finset.insert_erase hi, ← mul_assoc]
  · simp [lower, raise, hi, phase_insert, ← mul_assoc]

private theorem opposite_siteSign {i j : Fin V} (h : i ≠ j) :
    siteSign i j + siteSign j i = 0 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [siteSign, hlt, not_lt_of_gt hlt]
  · simp [siteSign, hgt, not_lt_of_gt hgt]

theorem lower_raise_distinct {i j : Fin V} (hij : i ≠ j)
    (ψ : Config V → ℂ) (X : Config V) :
    lower i (raise j ψ) X + raise j (lower i ψ) X = 0 := by
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;>
    simp [lower, raise, hi, hj, hij, Ne.symm hij, Finset.erase_insert_of_ne,
      phase_insert, phase_erase];
    linear_combination (phase i X * phase j X * ψ (insert i (X.erase j))) *
      opposite_siteSign hij

theorem lower_lower (i j : Fin V) (ψ : Config V → ℂ) (X : Config V) :
    lower i (lower j ψ) X + lower j (lower i ψ) X = 0 := by
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ X <;> simp [lower, hi]
  · by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;>
      simp [lower, hi, hj, hij, Ne.symm hij, phase_insert, Finset.insert_comm i j];
      linear_combination (phase i X * phase j X * ψ (insert j (insert i X))) *
        opposite_siteSign hij

end FermionDephasing.Fock

-- Both Rényi namespaces share the same occupation basis and annihilation operators.
namespace Renyi1

abbrev Config (V : ℕ) := FermionDephasing.Fock.Config V
abbrev annih {V : ℕ} (i : Fin V) : Matrix (Config V) (Config V) ℂ := FermionDephasing.Fock.annih i

export FermionDephasing.Fock
  (siteSign phase siteSign_self siteSign_sq phase_sq star_phase phase_insert phase_erase
   lower raise hop annih_mulVec adjoint_annih_apply adjoint_annih_mulVec lower_raise_same
   lower_raise_distinct lower_lower)

end Renyi1

namespace Renyi2

abbrev Config (V : ℕ) := FermionDephasing.Fock.Config V
abbrev annih {V : ℕ} (i : Fin V) : Matrix (Config V) (Config V) ℂ := FermionDephasing.Fock.annih i

export FermionDephasing.Fock
  (siteSign phase siteSign_self siteSign_sq phase_sq star_phase phase_insert phase_erase
   lower raise hop annih_mulVec adjoint_annih_apply adjoint_annih_mulVec lower_raise_same
   lower_raise_distinct lower_lower)

end Renyi2
