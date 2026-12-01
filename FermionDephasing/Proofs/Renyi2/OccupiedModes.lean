module

public import FermionDephasing.Proofs.Renyi2.Dephased
public import FermionDephasing.Proofs.CAR
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic

/-! Occupation amplitudes, filtered-state norms, and the action of a filled orbital. -/
@[expose] public section
noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder
namespace Renyi2.Slater

variable {V : ℕ}

/-- Squared Euclidean norm, also used for occupation-basis amplitudes. -/
def mass {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

theorem mass_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Coefficients of the annihilator are in the fixed site order. -/
def annMode (u : Fin V → ℂ) : Matrix (Config V) (Config V) ℂ :=
  ∑ i, u i • annih i

theorem annMode_car (u : Fin V → ℂ) :
    annMode u * (annMode u)ᴴ + (annMode u)ᴴ * annMode u =
      (mass u : ℂ) • (1 : Matrix (Config V) (Config V) ℂ) := by
  classical
  simp only [annMode, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i, ∑ j, (u j * star (u i)) •
        (annih j * (annih i)ᴴ + (annih i)ᴴ * annih j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_add, mul_comm (star (u i))]
    _ = _ := by
      simp [mixedCAR, smul_ite, ← Finset.sum_smul, mass,
        Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, mul_comm]

private theorem expect_gram (ψ : Config V → ℂ) (A : Matrix (Config V) (Config V) ℂ) :
    expect ψ (Aᴴ * A) = (mass (A.mulVec ψ) : ℂ) := by
  have he : expect ψ (Aᴴ * A) = ((A * ket ψ)ᴴ * (A * ket ψ)) () () := by
    simp [expect, Matrix.mul_assoc]
  simp only [he, Matrix.mul_apply, Matrix.conjTranspose_apply, mass, Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self, ket, Matrix.mulVec, dotProduct]
  rfl

/-- The two squared Fock norms add to the canonical scalar. -/
theorem mode_mass_car (u : Fin V → ℂ) (ψ : Config V → ℂ) :
    mass (((annMode u)ᴴ).mulVec ψ) + mass ((annMode u).mulVec ψ) = mass u * mass ψ := by
  have ht := congrArg (expect ψ) (annMode_car u)
  have ha (A B : Matrix (Config V) (Config V) ℂ) :
      expect ψ (A+B) = expect ψ A + expect ψ B := by
    simp [expect, Matrix.add_mul, Matrix.mul_add]
  have hs (a : ℂ) (A : Matrix (Config V) (Config V) ℂ) :
      expect ψ (a • A) = a * expect ψ A := by
    simp [expect, Matrix.mul_smul, Matrix.smul_mul]
  have h1 := expect_gram ψ (annMode u)ᴴ
  rw [Matrix.conjTranspose_conjTranspose] at h1
  rw [ha, hs, expect_one, h1, expect_gram] at ht
  exact_mod_cast ht

/-- The exterior action of a real one-body diagonal filter. -/
def filterState (w : Fin V → ℝ) (ψ : Config V → ℂ) (X : Config V) : ℂ :=
  (∏ i ∈ X, (w i : ℂ)) * ψ X

theorem mode_raise (u : Fin V → ℂ) (ψ : Config V → ℂ) (X : Config V) :
    (annMode u)ᴴ.mulVec ψ X = ∑ i, star (u i) * raise i ψ X := by
  simp [annMode, Matrix.conjTranspose_sum, Matrix.sum_mulVec, Matrix.smul_mulVec,
    adjoint_annih_mulVec]

theorem filter_raise (w : Fin V → ℝ) (u : Fin V → ℂ) (ψ : Config V → ℂ) :
    filterState w ((annMode u)ᴴ.mulVec ψ) =
      (annMode (fun i ↦ u i * (w i : ℂ)))ᴴ.mulVec (filterState w ψ) := by
  funext X
  simp only [mode_raise, filterState, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ X
  · simp only [raise, hi, ite_true, filterState, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [← Finset.mul_prod_erase _ _ hi]
    ring
  · simp [raise, hi]

def bilin (K : Matrix (Config V) (Config V) ℝ) (v w : Config V → ℂ) : ℂ :=
  ∑ X, ∑ Y, star (v X) * (K X Y : ℂ) * w Y

def density (ψ : Config V → ℂ) (X : Config V) : ℂ := (Complex.normSq (ψ X) : ℂ)

def holeCoeff (ψ : Config V → ℂ) (i j : Fin V) (X : Config V) : ℂ :=
  star (lower i ψ X) * lower j ψ X

def purity (K : Matrix (Config V) (Config V) ℝ) (ψ : Config V → ℂ) : ℝ :=
  (bilin K (density ψ) (density ψ)).re

def fieldEnergy (h : Fin V → ℝ) (X : Config V) : ℝ := ∑ i ∈ X, h i

def weightedMass (K : Matrix (Config V) (Config V) ℝ) (ψ φ : Config V → ℂ) : ℝ :=
  ∑ X, ∑ Y, Complex.normSq (ψ X) * K X Y * Complex.normSq (φ Y)

theorem purity_eq_weightedMass (K : Matrix (Config V) (Config V) ℝ) (ψ : Config V → ℂ) :
    purity K ψ = weightedMass K ψ ψ := by
  simp [purity, bilin, density, weightedMass, ← Complex.ofReal_mul, ← Complex.ofReal_sum]

theorem weightedMass_pos (K : Matrix (Config V) (Config V) ℝ) (hK : ∀ X Y, 0 < K X Y)
    (ψ : Config V → ℂ) (hn : mass ψ = 1) : 0 < weightedMass K ψ ψ := by
  obtain ⟨X, hX⟩ : ∃ X, ψ X ≠ 0 := by
    by_contra! h
    simp [mass, h] at hn
  have hp := Complex.normSq_pos.mpr hX
  apply Finset.sum_pos'
  · intro X _
    exact Finset.sum_nonneg fun Y _ ↦ mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (hK X Y).le) (Complex.normSq_nonneg _)
  · refine ⟨X, Finset.mem_univ _, Finset.sum_pos' (fun Y _ ↦ ?_) ⟨X, Finset.mem_univ _, ?_⟩⟩
    · exact mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (hK X Y).le) (Complex.normSq_nonneg _)
    · positivity [hK X X]

theorem mass_field (h : Fin V → ℝ) (φ : Config V → ℂ) :
    mass (filterState (fun i ↦ Real.exp (h i/2)) φ) =
      ∑ Y, Real.exp (fieldEnergy h Y) * Complex.normSq (φ Y) := by
  apply Finset.sum_congr rfl
  intro Y _
  simp only [filterState, Complex.normSq_mul, map_prod, Complex.normSq_ofReal,
    fieldEnergy, Real.exp_sum, ← Real.exp_add, add_halves]

theorem real_mass_dot {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (mass v : ℂ) = star v ⬝ᵥ v := by
  simp [mass, dotProduct, Complex.normSq_eq_conj_mul_self]

theorem occupiedColumns_apply (ψ : Config V → ℂ) (X : Config V) (i : Fin V) :
    occupiedColumns ψ X i = lower i ψ X := congrFun (annih_mulVec i ψ) X

theorem annMode_apply_columns (u : Fin V → ℂ) (ψ : Config V → ℂ) :
    (annMode u).mulVec ψ = (occupiedColumns ψ).mulVec u := by
  funext X
  simp only [annMode, Matrix.sum_mulVec, Matrix.smul_mulVec, annih_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp [Matrix.mulVec, dotProduct, occupiedColumns_apply, mul_comm]

theorem mode_mass_oneBody (u : Fin V → ℂ) (ψ : Config V → ℂ) :
    (mass ((annMode u).mulVec ψ) : ℂ) = star u ⬝ᵥ (oneBody ψ *ᵥ u) := by
  simp only [real_mass_dot, annMode_apply_columns, Matrix.star_mulVec, oneBody,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]

theorem creator_zero_of_occupied (ψ : Config V → ℂ) (hψ : mass ψ = 1)
    (u : Fin V → ℂ) (hu : oneBody ψ *ᵥ u = u) : (annMode u)ᴴ *ᵥ ψ = 0 := by
  have he := mode_mass_oneBody u ψ
  rw [hu, ← real_mass_dot] at he
  have hc := mode_mass_car u ψ
  rw [Complex.ofReal_inj.mp he, hψ, mul_one] at hc
  have hz : mass ((annMode u)ᴴ *ᵥ ψ) = 0 := by linarith
  apply dotProduct_star_self_eq_zero.mp
  rw [← real_mass_dot, hz, Complex.ofReal_zero]

/-- The columns of the annihilated reference are supported on its occupied projector. -/
theorem bare_support (ψ : Config V → ℂ) (hp : oneBody ψ * oneBody ψ = oneBody ψ) :
    occupiedColumns ψ * oneBody ψ = occupiedColumns ψ := by
  have he : oneBody ψ * (1 - oneBody ψ) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hp, sub_self]
  have hz := (Matrix.conjTranspose_mul_self_mul_eq_zero (occupiedColumns ψ) _).mp he
  rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm] at hz

end Renyi2.Slater
