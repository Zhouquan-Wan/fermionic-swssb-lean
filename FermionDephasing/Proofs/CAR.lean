module

public import FermionDephasing.Proofs.Fock
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

/-! Canonical anticommutation relations and the occupied and vacant one-body Gram matrices. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace FermionDephasing.Fock

variable {V : ℕ}

/-- The mixed canonical anticommutator as a Fock-space matrix. -/
theorem mixedCAR (i j : Fin V) :
    annih i * (annih j)ᴴ + (annih j)ᴴ * annih i = if i = j then 1 else 0 := by
  classical
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    annih_mulVec, adjoint_annih_mulVec, adjoint_annih_mulVec, annih_mulVec]
  funext X
  by_cases h : i = j
  · subst j
    simpa using lower_raise_same i ψ X
  · simpa [h] using lower_raise_distinct h ψ X

/-- The annihilators anticommute, including nilpotence at equal sites. -/
theorem annihCAR (i j : Fin V) : annih i * annih j + annih j * annih i = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext X
  simpa [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, annih_mulVec] using lower_lower i j ψ X

/-- Taking the adjoint gives the anticommutator of two creators. -/
theorem creationCAR (i j : Fin V) :
    (annih i)ᴴ * (annih j)ᴴ + (annih j)ᴴ * (annih i)ᴴ = 0 := by
  simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_zero]
    using congrArg Matrix.conjTranspose (annihCAR j i)

/-- Column matrix associated to a complex amplitude vector. -/
def ket (ψ : Config V → ℂ) : Matrix (Config V) Unit ℂ := fun X _ => ψ X

/-- The unnormalized pure-state expectation. -/
def expect (ψ : Config V → ℂ) (A : Matrix (Config V) (Config V) ℂ) : ℂ :=
  ((ket ψ)ᴴ * A * ket ψ) () ()

/-- Columns are the annihilated states. -/
def occupiedColumns (ψ : Config V → ℂ) : Matrix (Config V) (Fin V) ℂ :=
  fun X i => (annih i * ket ψ) X ()

/-- Conjugated columns of created states. The conjugation puts the complementary
Gram matrix in the same convention as the one-body density matrix. -/
def vacantColumns (ψ : Config V → ℂ) : Matrix (Config V) (Fin V) ℂ :=
  fun X i => star (((annih i)ᴴ * ket ψ) X ())

/-- The one-particle correlation matrix in the convention Gᵢⱼ = ⟨cᵢ†cⱼ⟩. -/
def oneBody (ψ : Config V → ℂ) := (occupiedColumns ψ)ᴴ * occupiedColumns ψ

theorem oneBody_eq_expect (ψ : Config V → ℂ) (i j : Fin V) :
    oneBody ψ i j = expect ψ (hop i j) := by
  change ((annih i * ket ψ)ᴴ * (annih j * ket ψ)) () () = _
  simp [expect, hop, Matrix.mul_assoc]

theorem vacantGram_eq_expect (ψ : Config V → ℂ) (i j : Fin V) :
    ((vacantColumns ψ)ᴴ * vacantColumns ψ) i j =
    expect ψ (annih j * (annih i)ᴴ) := by
  calc
    _ = ((((annih j)ᴴ * ket ψ)ᴴ * ((annih i)ᴴ * ket ψ)) () ()) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vacantColumns, star_star]
      apply Finset.sum_congr rfl
      intro X _
      ring
    _ = _ := by simp [expect, Matrix.mul_assoc]

theorem expect_one (ψ : Config V → ℂ) :
    expect ψ 1 = ((∑ X, Complex.normSq (ψ X) : ℝ) : ℂ) := by
  simp [expect, ket, Matrix.mul_apply, Complex.normSq_eq_conj_mul_self]

/-- CAR decomposes the identity into the occupied and vacant Gram matrices. -/
theorem oneBody_add_vacantGram (ψ : Config V → ℂ)
    (hψ : ∑ X, Complex.normSq (ψ X) = 1) :
    oneBody ψ + (vacantColumns ψ)ᴴ * vacantColumns ψ = 1 := by
  classical
  ext i j
  simp only [Matrix.add_apply, oneBody_eq_expect, vacantGram_eq_expect, hop]
  have h : ∀ A B, expect ψ (A + B) = expect ψ A + expect ψ B := by
    intro A B
    simp [expect, Matrix.mul_add, Matrix.add_mul]
  rw [← h, add_comm, mixedCAR]
  by_cases he : j = i
  · subst j
    simp [expect_one, hψ]
  · simp [he, expect, Ne.symm he]

/-- For a normalized vector, the spectrum of the one-body matrix lies in [0,1]. -/
theorem oneBody_psd (ψ : Config V → ℂ) : (oneBody ψ).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

theorem one_sub_oneBody_psd (ψ : Config V → ℂ)
    (hψ : ∑ X, Complex.normSq (ψ X) = 1) : (1 - oneBody ψ).PosSemidef := by
  have h := oneBody_add_vacantGram ψ hψ
  rw [← h, add_sub_cancel_left]
  exact Matrix.posSemidef_conjTranspose_mul_self _

end FermionDephasing.Fock

namespace Renyi1

export FermionDephasing.Fock
  (mixedCAR annihCAR creationCAR ket expect occupiedColumns vacantColumns oneBody oneBody_eq_expect
   vacantGram_eq_expect expect_one oneBody_add_vacantGram oneBody_psd one_sub_oneBody_psd)

end Renyi1

namespace Renyi2

export FermionDephasing.Fock
  (mixedCAR annihCAR creationCAR ket expect occupiedColumns vacantColumns oneBody oneBody_eq_expect
   vacantGram_eq_expect expect_one oneBody_add_vacantGram oneBody_psd one_sub_oneBody_psd)

end Renyi2
