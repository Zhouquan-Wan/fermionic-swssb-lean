module

public import Renyi2.CAR
public import Mathlib.Tactic

/-! The occupied-mode identity and its two-sided one-hole comparison in the
occupation basis. The filter is diagonal on each exterior power. -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix ComplexOrder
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

/-- A fully occupied orbital obeys the exact creator–annihilator recovery law. -/
theorem occupied_mode_recovery (u : Fin V → ℂ) (ψ : Config V → ℂ)
    (hocc : (annMode u)ᴴ.mulVec ψ = 0) :
    (annMode u)ᴴ.mulVec ((annMode u).mulVec ψ) = (mass u : ℂ) • ψ := by
  have h := congrArg (fun M : Matrix (Config V) (Config V) ℂ ↦ M.mulVec ψ) (annMode_car u)
  simpa [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hocc, Matrix.smul_mulVec] using h

/-- The exterior action of a real one-body diagonal filter. -/
def filterState (w : Fin V → ℝ) (ψ : Config V → ℂ) (X : Config V) : ℂ :=
  (∏ i ∈ X, (w i : ℂ)) * ψ X

private theorem mode_lower (u : Fin V → ℂ) (ψ : Config V → ℂ) (X : Config V) :
    (annMode u).mulVec ψ X = ∑ i, u i * lower i ψ X := by
  simp [annMode, Matrix.sum_mulVec, Matrix.smul_mulVec, annih_mulVec]

theorem mode_raise (u : Fin V → ℂ) (ψ : Config V → ℂ) (X : Config V) :
    (annMode u)ᴴ.mulVec ψ X = ∑ i, star (u i) * raise i ψ X := by
  simp [annMode, Matrix.conjTranspose_sum, Matrix.sum_mulVec, Matrix.smul_mulVec,
    adjoint_annih_mulVec]

private theorem filter_lower (w : Fin V → ℝ) (hw : ∀ i, 0 < w i) (u : Fin V → ℂ)
    (ψ : Config V → ℂ) :
    filterState w ((annMode u).mulVec ψ) =
      (annMode (fun i ↦ u i / (w i : ℂ))).mulVec (filterState w ψ) := by
  funext X
  simp only [mode_lower, filterState, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ X
  · simp [lower, hi]
  · have hn : (w i : ℂ) ≠ 0 := by exact_mod_cast (hw i).ne'
    simp [lower, hi, filterState, Finset.prod_insert]
    field_simp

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

private theorem mode_weights (w : Fin V → ℝ) (hw : ∀ i, 0 < w i)
    (u : Fin V → ℂ) {b : ℝ} (hle : ∀ i, 1 ≤ b * (w i)^2)
    (hge : ∀ i, (w i)^2 ≤ b) :
    mass (fun i ↦ u i / (w i : ℂ)) ≤ b * mass u ∧
      mass (fun i ↦ u i * (w i : ℂ)) ≤ b * mass u := by
  simp only [mass, Finset.mul_sum, Complex.normSq_div, Complex.normSq_mul,
    Complex.normSq_ofReal]
  constructor <;> apply Finset.sum_le_sum <;> intro i _
  · apply (div_le_iff₀ (mul_pos (hw i) (hw i))).mpr
    calc
      Complex.normSq (u i) ≤ Complex.normSq (u i) * (b * (w i)^2) :=
        le_mul_of_one_le_right (Complex.normSq_nonneg _) (hle i)
      _ = _ := by ring
  · simpa [sq, mul_comm] using
      mul_le_mul_of_nonneg_left (hge i) (Complex.normSq_nonneg (u i))

/-- A diagonal Fock filter compares an occupied orbital to its one-hole state.
The constant uses only the largest and smallest *single-site* weights. -/
theorem filtered_hole_bounds (w : Fin V → ℝ) (hw : ∀ i, 0 < w i)
    (u : Fin V → ℂ) (ψ : Config V → ℂ) (hocc : (annMode u)ᴴ.mulVec ψ = 0)
    {b : ℝ} (hb : 0 < b) (hle : ∀ i, 1 ≤ b * (w i)^2)
    (hge : ∀ i, (w i)^2 ≤ b) :
    b⁻¹ * mass u * mass (filterState w ψ) ≤
      mass (filterState w ((annMode u).mulVec ψ)) ∧
    mass (filterState w ((annMode u).mulVec ψ)) ≤ b * mass u * mass (filterState w ψ) := by
  let χ := filterState w ((annMode u).mulVec ψ)
  have hweights := mode_weights w hw u hle hge
  have hu := mode_mass_car (fun i ↦ u i / (w i : ℂ)) (filterState w ψ)
  have hl := mode_mass_car (fun i ↦ u i * (w i : ℂ)) χ
  have hrec : (annMode (fun i ↦ u i * (w i : ℂ)))ᴴ.mulVec χ =
      (fun X ↦ (mass u : ℂ) * filterState w ψ X) := by
    rw [← filter_raise, occupied_mode_recovery _ _ hocc]
    funext X
    simp [filterState, mul_left_comm]
  rw [hrec] at hl
  have hf (a : ℝ) (v : Config V → ℂ) :
      mass (fun X ↦ (a : ℂ) * v X) = a^2 * mass v := by
    simp [mass, Complex.normSq_mul, Finset.mul_sum, sq]
  rw [hf] at hl
  constructor
  · by_cases h0 : mass u = 0
    · simpa [h0] using mass_nonneg χ
    · have hp : 0 < mass u := lt_of_le_of_ne (mass_nonneg _) (Ne.symm h0)
      have hlow : mass u ^ 2 * mass (filterState w ψ) ≤ (b * mass u) * mass χ :=
        (le_add_of_nonneg_right (mass_nonneg _)).trans (hl.le.trans
          (mul_le_mul_of_nonneg_right hweights.2 (mass_nonneg _)))
      change b⁻¹ * mass u * mass (filterState w ψ) ≤ mass χ
      rw [mul_assoc, inv_mul_le_iff₀ hb]
      apply (mul_le_mul_iff_right₀ hp).mp
      nlinarith only [hlow]
  · rw [filter_lower w hw]
    exact (le_add_of_nonneg_left (mass_nonneg _)).trans (hu.le.trans
      (mul_le_mul_of_nonneg_right hweights.1 (mass_nonneg _)))

end Renyi2.Slater
