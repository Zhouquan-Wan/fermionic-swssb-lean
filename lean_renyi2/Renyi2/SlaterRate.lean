module

public import Renyi2.SlaterPhysical
public import Mathlib.Tactic

/-! Doubled finite-range rate matrices as directed signed density bonds. -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
namespace Renyi2.Slater
variable {V : ℕ}

abbrev Replica (V : ℕ) := Bool × Fin V
abbrev Sample (V : ℕ) := (Replica V × Replica V) → Bool

def replicaK (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ) (e : Replica V × Replica V) : ℝ :=
  -t * ising e.1.1 * ising e.2.1 * Γ e.1.2 e.2.2

def replicaField (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ) (s : Sample V) (b : Bool)
    (i : Fin V) : ℝ := siteField Prod.fst Prod.snd (replicaK t Γ) s (b,i)

def rateProbability (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ) (s : Sample V) : ℝ :=
  fieldProb (replicaK t Γ) s

private theorem energy_mask (h : Fin V → ℝ) (X : Config V) :
    ∑ i, h i * bit (decide (i ∈ X)) = fieldEnergy h X := by
  simp [fieldEnergy, bit, mul_ite]

theorem rate_field_expansion (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ) :
    IsRealFieldExpansion (dephasingKernel t Γ) (rateProbability t Γ)
      (fun s ↦ replicaField t Γ s true) (fun s ↦ replicaField t Γ s false) := by
  intro X Y
  let n (p : Replica V) : Bool := if p.1 then decide (p.2 ∈ X) else decide (p.2 ∈ Y)
  have he := real_field_expansion Prod.fst Prod.snd (replicaK t Γ) n
  have hbond : ∑ e, replicaK t Γ e * bit (n e.1) * bit (n e.2) =
      -t * ∑ i, ∑ j, (bit (decide (i ∈ X)) - bit (decide (i ∈ Y))) * Γ i j *
        (bit (decide (j ∈ X)) - bit (decide (j ∈ Y))) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, replicaK, n, ising, ite_true,
      Bool.false_eq_true, ite_false, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hbond] at he
  unfold dephasingKernel
  rw [he]
  apply Finset.sum_congr rfl
  intro s _
  congr 2
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, n, ite_true, Bool.false_eq_true,
    ite_false, energy_mask]
  rfl

/-- A worst-case single-bond field, including its deterministic shift. -/
def incidenceCost (c : ℝ) : ℝ := |c|/2 + bondRadius c

private theorem cost_mono {c J : ℝ} (hc : |c| ≤ J) :
    incidenceCost c ≤ J / 2 + Real.arcosh (Real.exp (J/2)) := by
  apply add_le_add (by linarith)
  exact (Real.arcosh_le_arcosh (Real.exp_pos _) (Real.exp_pos _)).mpr
    (Real.exp_le_exp.mpr (by linarith))

private theorem cost_zero : incidenceCost 0 = 0 := by
  simp [incidenceCost, bondRadius, Real.arcosh]

private theorem left_cost (K : ℝ) (s : Bool) : |bondLeft K s| ≤ incidenceCost K := by
  apply (abs_add_le _ _).trans
  have hm : |ising s| = 1 := by cases s <;> simp [ising]
  have hr : 0 ≤ bondRadius K := Real.arcosh_nonneg (Real.one_le_exp (by positivity))
  simp [incidenceCost, abs_mul, hm, abs_of_nonneg hr, abs_div]

private theorem right_cost (K : ℝ) (s : Bool) : |bondRight K s| ≤ incidenceCost K := by
  apply (abs_add_le _ _).trans
  have hm : |ising s| = 1 := by cases s <;> simp [ising]
  have hr : 0 ≤ bondRadius K := Real.arcosh_nonneg (Real.one_le_exp (by positivity))
  by_cases hk : 0 < K <;> simp [hk, incidenceCost, abs_mul, hm, abs_of_nonneg hr, abs_div]

private theorem replica_cost (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ) (p q : Replica V) :
    incidenceCost (replicaK t Γ (p,q)) = incidenceCost (t * Γ p.2 q.2) := by
  rcases p with ⟨b,i⟩
  rcases q with ⟨c,j⟩
  cases b <;> cases c <;> simp [replicaK, incidenceCost, bondRadius, ising, abs_mul]

private theorem row_cost (t : ℝ) (ht : 0 ≤ t) (Γ : Matrix (Fin V) (Fin V) ℝ)
    (i : Fin V) {J : ℝ} (hJ : 0 ≤ J) (hrow : ∑ j, |Γ i j| ≤ J) {z : ℕ}
    (hz : (Finset.univ.filter (fun j ↦ Γ i j ≠ 0)).card ≤ z) :
    ∑ j, incidenceCost (t * Γ i j) ≤ z * (t*J/2 + Real.arcosh (Real.exp (t*J/2))) := by
  let nz := Finset.univ.filter (fun j ↦ Γ i j ≠ 0)
  have hre : ∑ j, incidenceCost (t * Γ i j) = ∑ j ∈ nz, incidenceCost (t * Γ i j) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : Γ i j = 0 <;> simp [h, cost_zero]
  rw [hre]
  have hc : 0 ≤ t*J/2 + Real.arcosh (Real.exp (t*J/2)) :=
    add_nonneg (by positivity) (Real.arcosh_nonneg (Real.one_le_exp (by positivity)))
  calc
    _ ≤ ∑ _j ∈ nz, (t*J/2 + Real.arcosh (Real.exp (t*J/2))) := by
      apply Finset.sum_le_sum
      intro j _
      apply cost_mono
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (Γ i j))
        (Finset.mem_univ j)).trans hrow) ht
    _ ≤ _ := by simpa only [Finset.sum_const, nsmul_eq_mul] using mul_le_mul_of_nonneg_right
                  (show (nz.card : ℝ) ≤ z by exact_mod_cast hz) hc

/-- Four directed replica incidences per nonzero rate suffice. Thus the field
bound is uniform in volume whenever each interaction ball has at most z sites. -/
theorem replicaField_bound (t : ℝ) (ht : 0 ≤ t) (Γ : Matrix (Fin V) (Fin V) ℝ)
    (hs : ∀ i j, Γ i j = Γ j i) {J : ℝ} (hJ : 0 ≤ J) (hrow : ∀ i, ∑ j, |Γ i j| ≤ J)
    {z : ℕ} (hz : ∀ i, (Finset.univ.filter (fun j ↦ Γ i j ≠ 0)).card ≤ z)
    (s : Sample V) (b : Bool) (i : Fin V) :
    |replicaField t Γ s b i| ≤ 4*z*(t*J/2 + Real.arcosh (Real.exp (t*J/2))) := by
  unfold replicaField siteField
  apply (abs_add_le _ _).trans
  apply (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans
  apply (add_le_add (Finset.sum_le_sum (fun e _ ↦ left_cost _ _))
    (Finset.sum_le_sum (fun e _ ↦ right_cost _ _))).trans
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [replica_cost, Fintype.sum_bool, hs _ i]
  linarith only [row_cost t ht Γ i hJ (hrow i) (hz i)]

end Renyi2.Slater
