import FermionDephasing.Proofs.CAR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-! Occupation and Pauli row estimates for the Rényi-1 hopping bound. -/

open scoped BigOperators Matrix ComplexOrder
noncomputable section
namespace Renyi1
variable {V : ℕ}

/-- A decomposition into two positive sandwiches proves G² ≤ G without any
strict-positivity or invertibility assumption. -/
theorem oneBody_sub_sq_psd (ψ : Config V → ℂ)
    (hψ : ∑ X, Complex.normSq (ψ X) = 1) :
    (oneBody ψ - oneBody ψ * oneBody ψ).PosSemidef := by
  let G := oneBody ψ
  let H := 1 - G
  have hg : G.PosSemidef := oneBody_psd ψ
  have hh : H.PosSemidef := one_sub_oneBody_psd ψ hψ
  have hp := (hg.conjTranspose_mul_mul_same H).add (hh.conjTranspose_mul_mul_same G)
  rw [hg.isHermitian.eq, hh.isHermitian.eq] at hp
  convert hp using 1
  change G - G * G = (1 - G) * G * (1 - G) + G * (1 - G) * G
  noncomm_ring

/-- Occupation probability at the anchor in the input vector. -/
def occupation (ψ : Config V → ℂ) (i : Fin V) : ℝ :=
  ∑ X, if i ∈ X then Complex.normSq (ψ X) else 0

theorem expect_apply (ψ : Config V → ℂ) (A : Matrix (Config V) (Config V) ℂ) :
    expect ψ A = ∑ X, star (ψ X) * (A.mulVec ψ) X := by
  rw [expect, Matrix.mul_assoc]
  rfl

theorem occupation_projection (i : Fin V) (ψ : Config V → ℂ) (X : Config V) :
    ((hop i i).mulVec ψ) X = if i ∈ X then ψ X else 0 := by
  rw [hop, ← Matrix.mulVec_mulVec, annih_mulVec, adjoint_annih_mulVec]
  by_cases h : i ∈ X <;> simp [raise, lower, h, phase_erase, ← mul_assoc]

theorem oneBody_diag (ψ : Config V → ℂ) (i : Fin V) :
    oneBody ψ i i = (occupation ψ i : ℂ) := by
  rw [oneBody_eq_expect, expect_apply, occupation, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro X _
  rw [occupation_projection]
  by_cases h : i ∈ X <;> simp [h, Complex.normSq_eq_conj_mul_self]

/-- The off-diagonal Pauli row estimate, valid for each normalized conditional
pure state individually, including complex-number and parity superpositions. -/
theorem pauli_row (ψ : Config V → ℂ) (hψ : ∑ X, Complex.normSq (ψ X) = 1)
    (i : Fin V) :
    ∑ j ∈ Finset.univ.erase i, Complex.normSq (oneBody ψ i j) ≤
      occupation ψ i * (1 - occupation ψ i) := by
  classical
  have hp := (oneBody_sub_sq_psd ψ hψ).diag_nonneg (i := i)
  have hconj (j : Fin V) : oneBody ψ j i = star (oneBody ψ i j) :=
    ((oneBody_psd ψ).isHermitian.apply j i).symm
  have hsq : (oneBody ψ * oneBody ψ) i i =
      ((∑ j, Complex.normSq (oneBody ψ i j) : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hconj, Complex.normSq_eq_conj_mul_self, mul_comm]
    rfl
  rw [Matrix.sub_apply, oneBody_diag, hsq] at hp
  have hreal : 0 ≤ occupation ψ i - ∑ j, Complex.normSq (oneBody ψ i j) := by
    exact_mod_cast hp
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), oneBody_diag] at hreal
  simp only [Complex.normSq_ofReal] at hreal
  linarith

/-- A spectator coefficient, extended by zero to all configurations. -/
def hopCoefficient (ψ : Config V → ℂ) (i j : Fin V) (Y : Config V) : ℂ :=
  star (lower i ψ Y) * lower j ψ Y

theorem hopCoefficient_apply (ψ : Config V → ℂ) (i j : Fin V) (Y : Config V) :
    hopCoefficient ψ i j Y = if i ∉ Y ∧ j ∉ Y then
      phase i Y * phase j Y * ψ (insert j Y) * star (ψ (insert i Y)) else 0 := by
  by_cases hi : i ∈ Y <;> by_cases hj : j ∈ Y <;>
    simp [hopCoefficient, lower, hi, hj]
  ring

theorem oneBody_eq_sum_coefficients (ψ : Config V → ℂ) (i j : Fin V) :
    oneBody ψ i j = ∑ Y, hopCoefficient ψ i j Y := by
  have hc (k : Fin V) (Y : Config V) :
      occupiedColumns ψ Y k = lower k ψ Y :=
    congrFun (annih_mulVec k ψ) Y
  simp only [oneBody, Matrix.mul_apply, Matrix.conjTranspose_apply, hc, hopCoefficient]

/-- Unnormalized projection of the input onto one exact occupation pattern. -/
def project (K z : Config V) (ψ : Config V → ℂ) (X : Config V) : ℂ :=
  if X ∩ K = z then ψ X else 0

theorem projected_coefficient (K z : Config V) (ψ : Config V → ℂ)
    {i j : Fin V} (hi : i ∉ K) (hj : j ∉ K) (Y : Config V) :
    hopCoefficient (project K z ψ) i j Y =
    if Y ∩ K = z then hopCoefficient ψ i j Y else 0 := by
  by_cases h : Y ∩ K = z <;> by_cases hbit : i ∉ Y ∧ j ∉ Y <;>
    simp [hopCoefficient_apply, hbit, project, Finset.insert_inter_of_notMem,
      hi, hj, h]

/-- The masked signed sum is the (unnormalized) projected hopping expectation. -/
theorem projected_oneBody (K z : Config V) (ψ : Config V → ℂ)
    {i j : Fin V} (hi : i ∉ K) (hj : j ∉ K) :
    oneBody (project K z ψ) i j =
      ∑ Y, if Y ∩ K = z then hopCoefficient ψ i j Y else 0 := by
  simp only [oneBody_eq_sum_coefficients, projected_coefficient K z ψ hi hj]

/-- Squared norm, equal to the outcome probability for an unnormalized projection. -/
def mass (ψ : Config V → ℂ) : ℝ := ∑ X, Complex.normSq (ψ X)

theorem mass_nonneg (ψ : Config V → ℂ) : 0 ≤ mass ψ :=
  Finset.sum_nonneg fun X _ => Complex.normSq_nonneg (ψ X)

theorem eq_zero_of_mass_zero {ψ : Config V → ℂ} (h : mass ψ = 0) :
    ψ = 0 := by
  funext X
  have hle := Finset.single_le_sum (fun Y (_ : Y ∈ (Finset.univ : Finset (Config V))) =>
    Complex.normSq_nonneg (ψ Y)) (Finset.mem_univ X)
  change Complex.normSq (ψ X) ≤ mass ψ at hle
  rw [h] at hle
  exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))

/-- Total normalization. On an impossible outcome the projected vector is zero. -/
def normalize (ψ : Config V → ℂ) (X : Config V) : ℂ :=
  ψ X / (Real.sqrt (mass ψ) : ℂ)

private theorem sum_div_right {α k : Type*} [Fintype α] [Field k] (f : α → k) (c : k) :
    (∑ x, f x) / c = ∑ x, f x / c := by simp [div_eq_mul_inv, Finset.sum_mul]

theorem mass_normalize {ψ : Config V → ℂ} (h : 0 < mass ψ) :
    mass (normalize ψ) = 1 := by
  have hn : Real.sqrt (mass ψ) * Real.sqrt (mass ψ) = mass ψ :=
    Real.mul_self_sqrt (mass_nonneg ψ)
  change (∑ X, Complex.normSq (ψ X / (Real.sqrt (mass ψ) : ℂ))) = 1
  simp only [Complex.normSq_div, Complex.normSq_ofReal, hn, ← sum_div_right]
  exact div_self h.ne'

theorem occupation_normalize (ψ : Config V → ℂ) (i : Fin V) :
    occupation (normalize ψ) i = occupation ψ i / mass ψ := by
  simp only [occupation, normalize, sum_div_right, Complex.normSq_div, Complex.normSq_ofReal,
    Real.mul_self_sqrt (mass_nonneg ψ)]
  apply Finset.sum_congr rfl
  intro X _
  split <;> simp

theorem oneBody_normalize (ψ : Config V → ℂ) (i j : Fin V) :
    oneBody (normalize ψ) i j = oneBody ψ i j / (mass ψ : ℂ) := by
  simp only [oneBody_eq_sum_coefficients, sum_div_right]
  apply Finset.sum_congr rfl
  intro Y _
  simp only [hopCoefficient_apply, normalize]
  split
  · rw [star_div₀]
    have hs : star (Real.sqrt (mass ψ) : ℂ) = (Real.sqrt (mass ψ) : ℂ) := by simp
    have hp : (Real.sqrt (mass ψ) : ℂ) * (Real.sqrt (mass ψ) : ℂ) = (mass ψ : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (mass_nonneg ψ)
    rw [hs, ← hp]
    ring
  · simp

theorem mass_mul_normalized_oneBody (ψ : Config V → ℂ) (i j : Fin V) :
    (mass ψ : ℂ) * oneBody (normalize ψ) i j = oneBody ψ i j := by
  rw [oneBody_normalize]
  by_cases hm : mass ψ = 0
  · obtain rfl := eq_zero_of_mass_zero hm
    simp [oneBody_eq_sum_coefficients, hopCoefficient_apply, mass]
  · have hn : (mass ψ : ℂ) ≠ 0 := by exact_mod_cast hm
    field_simp

/-- The two diagonal masses at the anchor sum to the squared norm. -/
theorem occupation_nonneg (ψ : Config V → ℂ) (i : Fin V) : 0 ≤ occupation ψ i := by
  apply Finset.sum_nonneg
  intro X _
  split <;> simp [Complex.normSq_nonneg]

theorem occupation_le_mass (ψ : Config V → ℂ) (i : Fin V) : occupation ψ i ≤ mass ψ := by
  apply Finset.sum_le_sum
  intro X _
  split <;> simp [Complex.normSq_nonneg]

end Renyi1
