module

public import Renyi2.SlaterPhysical
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic

/-! The physical positive one-hole quadratic form and its uniform occupied gap. -/

@[expose] public section
noncomputable section
open scoped Matrix BigOperators MatrixOrder ComplexOrder
namespace Renyi2.Slater
variable {V : ℕ} {Ω : Type*} [Fintype Ω]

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

private theorem weightedMass_expansion (K : Matrix (Config V) (Config V) ℝ)
    (α : Ω → ℝ) (up dn : Ω → Fin V → ℝ) (hexp : IsRealFieldExpansion K α up dn)
    (ψ φ : Config V → ℂ) :
    weightedMass K ψ φ = ∑ X, ∑ s,
      (Complex.normSq (ψ X) * α s * Real.exp (fieldEnergy (up s) X)) *
        mass (filterState (fun i ↦ Real.exp (dn s i / 2)) φ) := by
  unfold weightedMass
  apply Finset.sum_congr rfl
  intro X _
  simp only [hexp X, Finset.mul_sum, Finset.sum_mul, Real.exp_add, mass_field]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro Y _
  ring

theorem weighted_hole_bounds (K : Matrix (Config V) (Config V) ℝ)
    (α : Ω → ℝ) (up dn : Ω → Fin V → ℝ) (hα : ∀ s, 0 ≤ α s)
    (hexp : IsRealFieldExpansion K α up dn) {H : ℝ} (hH : ∀ s i, |dn s i| ≤ H)
    (u : Fin V → ℂ) (ψ : Config V → ℂ) (hocc : (annMode u)ᴴ.mulVec ψ = 0) :
    Real.exp (-H) * mass u * weightedMass K ψ ψ ≤ weightedMass K ψ ((annMode u).mulVec ψ) ∧
    weightedMass K ψ ((annMode u).mulVec ψ) ≤ Real.exp H * mass u * weightedMass K ψ ψ := by
  have hh s := filtered_hole_bounds (fun i ↦ Real.exp (dn s i/2)) (fun i ↦ Real.exp_pos _)
    u ψ hocc (Real.exp_pos H)
    (fun i ↦ by rw [sq, ← Real.exp_add, add_halves, ← Real.exp_add];
                exact Real.one_le_exp (by linarith [(abs_le.mp (hH s i)).1]))
    (fun i ↦ by rw [sq, ← Real.exp_add, add_halves]; exact Real.exp_le_exp.mpr (abs_le.mp (hH s i)).2)
  rw [weightedMass_expansion K α up dn hexp, weightedMass_expansion K α up dn hexp]
  simp only [Finset.mul_sum, Real.exp_neg]
  constructor <;> apply Finset.sum_le_sum <;> intro X _ <;> apply Finset.sum_le_sum <;> intro s _
  · simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hh s).1
      (mul_nonneg (mul_nonneg (Complex.normSq_nonneg (ψ X)) (hα s)) (Real.exp_pos _).le)
  · simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hh s).2
      (mul_nonneg (mul_nonneg (Complex.normSq_nonneg (ψ X)) (hα s)) (Real.exp_pos _).le)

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

def holeWeight (K : Matrix (Config V) (Config V) ℝ) (ψ : Config V → ℂ) (Y : Config V) : ℝ :=
  (∑ X, Complex.normSq (ψ X) * K X Y) / purity K ψ

theorem oneHole_gram (K : Matrix (Config V) (Config V) ℝ) (ψ : Config V → ℂ) :
    oneHole K ψ = (occupiedColumns ψ)ᴴ *
      Matrix.diagonal (fun Y ↦ (holeWeight K ψ Y : ℂ)) * occupiedColumns ψ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [oneHole, bilin, density, holeCoeff, Matrix.mul_diagonal,
    Matrix.conjTranspose_apply, occupiedColumns_apply, holeWeight, Complex.ofReal_inv,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal,
    div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Y _
  apply Finset.sum_congr rfl
  intro X _
  ring

theorem oneHole_form (K : Matrix (Config V) (Config V) ℝ) (ψ : Config V → ℂ)
    (u : Fin V → ℂ) :
    star u ⬝ᵥ (oneHole K ψ *ᵥ u) =
      ((weightedMass K ψ ((annMode u).mulVec ψ) / purity K ψ : ℝ) : ℂ) := by
  rw [oneHole_gram, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec, ← annMode_apply_columns]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, holeWeight, weightedMass, div_eq_mul_inv,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv, Finset.sum_mul, Finset.mul_sum,
    Complex.normSq_eq_conj_mul_self, Complex.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  ring

/-- The physical normalized one-hole matrix has a volume-uniform quadratic
gap on every occupied vector. No lower bound on purity uniform in the
volume appears in this conclusion. -/
theorem physical_occupied_gap (K : Matrix (Config V) (Config V) ℝ) (hk : ∀ X Y, 0 < K X Y)
    (α : Ω → ℝ) (up dn : Ω → Fin V → ℝ) (hα : ∀ s, 0 ≤ α s)
    (hexp : IsRealFieldExpansion K α up dn) {H : ℝ} (hH : ∀ s i, |dn s i| ≤ H)
    (ψ : Config V → ℂ) (hn : mass ψ = 1) (u : Fin V → ℂ) (hu : oneBody ψ *ᵥ u = u) :
    Real.exp (-H) * mass u ≤ (star u ⬝ᵥ (oneHole K ψ *ᵥ u)).re ∧
      (star u ⬝ᵥ (oneHole K ψ *ᵥ u)).re ≤ Real.exp H * mass u := by
  have hz := weightedMass_pos K hk ψ hn
  obtain ⟨hl, hr⟩ := weighted_hole_bounds K α up dn hα hexp hH u ψ
    (creator_zero_of_occupied ψ hn u hu)
  rw [oneHole_form, Complex.ofReal_re, purity_eq_weightedMass]
  exact ⟨(le_div_iff₀ hz).mpr hl, (div_le_iff₀ hz).mpr hr⟩

/-- The columns of the annihilated reference are supported on its occupied projector. -/
theorem bare_support (ψ : Config V → ℂ) (hp : oneBody ψ * oneBody ψ = oneBody ψ) :
    occupiedColumns ψ * oneBody ψ = occupiedColumns ψ := by
  have he : oneBody ψ * (1 - oneBody ψ) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hp, sub_self]
  have hz := (Matrix.conjTranspose_mul_self_mul_eq_zero (occupiedColumns ψ) _).mp he
  rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm] at hz

end Renyi2.Slater
