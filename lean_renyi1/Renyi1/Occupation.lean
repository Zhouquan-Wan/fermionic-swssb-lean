import Renyi1.CAR
import Renyi1.Conditioning

open scoped BigOperators
noncomputable section
namespace Renyi1

variable {V : ℕ}

def jointOne (K z : Config V) (ψ : Config V → ℂ) (i : Fin V) :=
  occupation (project K z ψ) i

def jointZero (K z : Config V) (ψ : Config V → ℂ) (i : Fin V) :=
  mass (project K z ψ) - jointOne K z ψ i

/-- The two masses are the input probabilities of the joint events on K and i. -/
theorem jointOne_eq_sum (K z : Config V) (ψ : Config V → ℂ) (i : Fin V) :
    jointOne K z ψ i = ∑ X, if X ∩ K = z ∧ i ∈ X then Complex.normSq (ψ X) else 0 := by
  unfold jointOne occupation
  apply Finset.sum_congr rfl
  intro X _
  by_cases hz : X ∩ K = z <;> by_cases hi : i ∈ X <;> simp [project, hz, hi]

theorem jointZero_eq_sum (K z : Config V) (ψ : Config V → ℂ) (i : Fin V) :
    jointZero K z ψ i = ∑ X, if X ∩ K = z ∧ i ∉ X then Complex.normSq (ψ X) else 0 := by
  unfold jointZero mass jointOne occupation
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro X _
  by_cases hz : X ∩ K = z <;> by_cases hi : i ∈ X <;> simp [project, hz, hi]

def affinity (K : Config V) (ψ : Config V → ℂ) (i : Fin V) :=
  ∑ z ∈ K.powerset, Real.sqrt (jointZero K z ψ i * jointOne K z ψ i)

theorem jointZero_nonneg (K z : Config V) (ψ : Config V → ℂ) (i : Fin V) :
    0 ≤ jointZero K z ψ i := sub_nonneg.mpr (occupation_le_mass _ _)

theorem sum_by_pattern {M : Type*} [AddCommMonoid M] (K : Config V) (f : Config V → M) :
    ∑ z ∈ K.powerset, ∑ X, (if X ∩ K = z then f X else 0) = ∑ X, f X := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  simp [Finset.inter_subset_right]

theorem projected_mass_sum (K : Config V) (ψ : Config V → ℂ) :
    ∑ z ∈ K.powerset, mass (project K z ψ) = mass ψ := by
  unfold mass
  simpa only [project, apply_ite Complex.normSq, map_zero] using
    sum_by_pattern K (fun X => Complex.normSq (ψ X))

theorem jointOne_sum (K : Config V) (ψ : Config V → ℂ) (i : Fin V) :
    ∑ z ∈ K.powerset, jointOne K z ψ i = occupation ψ i := by
  unfold jointOne occupation
  rw [← sum_by_pattern K (fun X => if i ∈ X then Complex.normSq (ψ X) else 0)]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro X _
  by_cases h : X ∩ K = z <;> by_cases he : i ∈ X <;> simp [project, h, he]

theorem jointZero_sum (K : Config V) (ψ : Config V → ℂ) (i : Fin V) :
    ∑ z ∈ K.powerset, jointZero K z ψ i = mass ψ - occupation ψ i := by
  simp only [jointZero, Finset.sum_sub_distrib, projected_mass_sum, jointOne_sum]

theorem affinity_le_sd (K : Config V) (ψ : Config V → ℂ) (i : Fin V) (hψ : mass ψ = 1) :
    affinity K ψ i ≤ Real.sqrt (occupation ψ i * (1 - occupation ψ i)) := by
  have h := jointAffinity_le K.powerset (fun z => jointZero K z ψ i) (fun z => jointOne K z ψ i)
    (fun z _ => jointZero_nonneg _ _ _ _) (fun z _ => occupation_nonneg _ _)
  simpa only [jointAffinity, affinity, jointZero_sum, jointOne_sum, hψ, mul_comm (1 - occupation ψ i)] using h

private theorem sum_lower_sq (ψ : Config V → ℂ) (i : Fin V) :
    ∑ Y, ‖lower i ψ Y‖^2 = occupation ψ i := by
  have h := congrArg Complex.re (oneBody_diag ψ i)
  rw [oneBody_eq_sum_coefficients] at h
  simpa [hopCoefficient, Complex.re_sum, ← Complex.normSq_eq_conj_mul_self,
    Complex.sq_norm] using h

/-- Cauchy--Schwarz on the two endpoints in one conditioned input. The j-endpoint
may be restricted to configurations vacant at i before applying the bound. -/
theorem sum_norm_coefficients_le (ψ : Config V → ℂ) {i j : Fin V} (hij : i ≠ j) :
    ∑ Y, ‖hopCoefficient ψ i j Y‖ ≤ Real.sqrt ((mass ψ - occupation ψ i) * occupation ψ i) := by
  let φ : Config V → ℂ := fun X => if i ∈ X then 0 else ψ X
  have hm : mass φ = mass ψ - occupation ψ i := by
    simp only [mass, occupation, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro X _
    by_cases h : i ∈ X <;> simp [φ, h]
  have hc (Y) : ‖hopCoefficient ψ i j Y‖ = ‖lower j φ Y‖ * ‖lower i ψ Y‖ := by
    by_cases hi : i ∈ Y <;> by_cases hj : j ∈ Y <;>
      simp [hopCoefficient, lower, φ, hi, hj, hij, mul_comm]
  simp only [hc]
  calc
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun Y => ‖lower j φ Y‖) (fun Y => ‖lower i ψ Y‖)
    _ ≤ Real.sqrt (mass φ) * Real.sqrt (occupation ψ i) := by
      rw [sum_lower_sq, sum_lower_sq]
      gcongr
      exact occupation_le_mass _ _
    _ = _ := by rw [← Real.sqrt_mul (mass_nonneg φ), hm]

/-- Endpoint comparison for a partially revealed record. Occupation patterns are
grouped before Cauchy--Schwarz so the bound contains the affinity on K. -/
theorem sum_norm_coefficients_le_affinity (K : Config V) (ψ : Config V → ℂ)
    {i j : Fin V} (hij : i ≠ j) (hi : i ∉ K) (hj : j ∉ K) :
    ∑ Y, ‖hopCoefficient ψ i j Y‖ ≤ affinity K ψ i := by
  unfold affinity
  rw [← sum_by_pattern K (fun Y => ‖hopCoefficient ψ i j Y‖)]
  apply Finset.sum_le_sum
  intro z _
  have h := sum_norm_coefficients_le (project K z ψ) hij
  simpa only [projected_coefficient K z ψ hi hj, apply_ite norm, norm_zero, jointOne, jointZero] using h

end Renyi1
