module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Tactic

/-! Exact bounded positive real Hubbard–Stratonovich fields for finite density bonds. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace Renyi2.Slater

/-- Binary density and auxiliary Ising field. -/
def bit (m : Bool) : ℝ := if m then 1 else 0

def ising (η : Bool) : ℝ := if η then 1 else -1

def bondRadius (K : ℝ) : ℝ := Real.arcosh (Real.exp (|K| / 2))

def bondLeft (K : ℝ) (η : Bool) : ℝ := K / 2 + ising η * bondRadius K

def bondRight (K : ℝ) (η : Bool) : ℝ :=
  K / 2 + (if 0 < K then 1 else -1) * ising η * bondRadius K

def bondProb (K : ℝ) (η : Bool) : ℝ :=
  if 0 < K then Real.exp (-K / 2 - ising η * bondRadius K) / 2 else 1 / 2

theorem bondProb_pos (K : ℝ) (η : Bool) : 0 < bondProb K η := by
  unfold bondProb
  split <;> positivity

private theorem aux_sum (a y : ℝ) :
    Real.exp (a - y) / 2 + Real.exp (a + y) / 2 = Real.exp a * Real.cosh y := by
  rw [Real.cosh_eq, sub_eq_add_neg, Real.exp_add, Real.exp_add]
  ring

/-- Eq. (HSsignedbond), valid also at zero coupling. -/
theorem signed_bond (K : ℝ) (m n : Bool) :
    ∑ η, bondProb K η * Real.exp (bondLeft K η * bit m + bondRight K η * bit n)
    = Real.exp (K * bit m * bit n) := by
  have hc : Real.cosh (bondRadius K) = Real.exp (|K| / 2) :=
    Real.cosh_arcosh (Real.one_le_exp (by positivity))
  let a := bondRadius K
  have hp (v : ℝ) : Real.exp (K / 2 - v) / 2 + Real.exp (K / 2 + v) / 2 =
      Real.exp (K / 2) * Real.cosh v := aux_sum _ _
  have hn (v : ℝ) : Real.exp (-K / 2 - v) / 2 + Real.exp (-K / 2 + v) / 2 =
      Real.exp (-K / 2) * Real.cosh v := aux_sum _ _
  by_cases hK : 0 < K
  · rw [abs_of_pos hK] at hc
    have h0 : Real.exp (-K / 2 - a) / 2 + Real.exp (-K / 2 + a) / 2 = 1 := by
      rw [hn, show Real.cosh a = _ from hc, ← Real.exp_add]
      simp; ring
    have h1 : Real.exp (K / 2 - a) / 2 + Real.exp (K / 2 + a) / 2 = Real.exp K := by
      rw [hp, show Real.cosh a = _ from hc, ← Real.exp_add]
      congr 1
      ring
    cases m <;> cases n <;> simp only [Fintype.sum_bool, bondProb, bondLeft, bondRight,
      hK, ite_true, ising, bit, Bool.false_eq_true, ite_false, one_mul, neg_one_mul,
      mul_one, mul_zero, add_zero, zero_add, Real.exp_zero, show bondRadius K = a from rfl] <;>
      try simp only [div_mul_eq_mul_div, ← Real.exp_add]
    all_goals ring_nf at h0 h1 ⊢
    all_goals first | assumption | linarith [Real.exp_zero]
  · rw [abs_of_nonpos (le_of_not_gt hK)] at hc
    have h1 : Real.exp (K / 2 - a) / 2 + Real.exp (K / 2 + a) / 2 = 1 := by
      rw [hp, show Real.cosh a = _ from hc, ← Real.exp_add]
      simp; ring
    cases m <;> cases n <;> simp only [Fintype.sum_bool, bondProb, bondLeft, bondRight,
      hK, ite_false, ising, bit, Bool.false_eq_true, ite_true, one_mul, neg_one_mul,
      mul_one, mul_zero, add_zero, zero_add, Real.exp_zero, show bondRadius K = a from rfl] <;>
      ring_nf at h1 ⊢ <;> assumption

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

/-- The positive product law over all auxiliary fields. -/
def fieldProb (K : E → ℝ) (s : E → Bool) : ℝ := ∏ e, bondProb (K e) (s e)

omit [DecidableEq E] in
theorem fieldProb_pos (K : E → ℝ) (s : E → Bool) : 0 < fieldProb K s :=
  Finset.prod_pos fun _ _ ↦ bondProb_pos _ _

/-- Linear fields induced at a vertex by all incident density bonds. -/
def siteField (source target : E → I) (K : E → ℝ) (s : E → Bool) (i : I) : ℝ :=
  (∑ e ∈ Finset.univ.filter (fun e ↦ source e = i), bondLeft (K e) (s e)) +
  ∑ e ∈ Finset.univ.filter (fun e ↦ target e = i), bondRight (K e) (s e)

omit [DecidableEq E] in
private theorem field_energy (source target : E → I) (K : E → ℝ) (s : E → Bool)
    (n : I → Bool) :
    ∑ i, siteField source target K s i * bit (n i) =
      ∑ e, (bondLeft (K e) (s e) * bit (n (source e)) +
        bondRight (K e) (s e) * bit (n (target e))) := by
  simp only [siteField, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  congr 1 <;> simp [Finset.sum_filter, Finset.sum_comm (s := Finset.univ (α := I))]

/-- The real-field expansion is exact on all Boolean occupations, including
one-hole configurations and pairs of equal endpoints. -/
theorem real_field_expansion (source target : E → I) (K : E → ℝ) (n : I → Bool) :
    Real.exp (∑ e, K e * bit (n (source e)) * bit (n (target e))) =
      ∑ s : E → Bool, fieldProb K s *
        Real.exp (∑ i, siteField source target K s i * bit (n i)) := by
  rw [Real.exp_sum]
  simp_rw [← signed_bond, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [field_energy, Real.exp_sum, fieldProb, Finset.prod_mul_distrib]

theorem fieldProb_total (K : E → ℝ) : ∑ s, fieldProb K s = 1 := by
  simp only [fieldProb, ← Fintype.prod_sum]
  have h (e : E) := signed_bond (K e) false false
  simp [bit] at h
  simp [h]

end Renyi2.Slater
