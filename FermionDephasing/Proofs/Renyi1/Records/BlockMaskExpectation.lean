import FermionDephasing.Proofs.Renyi1.FiniteOutcomeMask

/-! Expectations over a shared erasure mask and measurement outcomes.
Revealing a column removes it from the surviving targets and conditions
the state on the measured outcome. Erasing a column leaves both the
target set and the conditional state unchanged. -/

noncomputable section
open Renyi1

namespace FermionDephasing.Proofs.Renyi1

variable {M : ℕ} {σ : Type} {β : Fin M → Type} [∀ k, Fintype (β k)]

/-- Average a function of the surviving targets and state over the independent
erasure decisions and the outcomes measured on the revealed blocks. -/
def maskExpectation (p : (k : Fin M) → σ → β k → ℝ) (branch : (k : Fin M) → σ → β k → σ)
    (r : Fin M → ℝ) (terminal : Finset (Fin M) → σ → ℝ) :
    List (Fin M) → Finset (Fin M) → σ → ℝ
  | [], J, φ => terminal J φ
  | k::L, J, φ =>
    (1-r k)*(∑ x, p k φ x * maskExpectation p branch r terminal L (J.erase k) (branch k φ x)) +
      r k * maskExpectation p branch r terminal L J φ

private theorem weightedSquare {b : Type} [Fintype b] (p f : b → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    (∑ x, p x * f x)^2 ≤ ∑ x, p x * f x^2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := fun x => p x) (g := fun x => p x * (f x)^2) (r := fun x => p x * f x)
    (fun x _ => hp x) (fun x _ => mul_nonneg (hp _) (sq_nonneg _)) (fun _ _ => le_of_eq (by ring))
  simpa only [hs, one_mul] using h

/-- The weighted sum of squared fidelities is bounded by the expected sum
over surviving targets after all erasures and measurements. Conditional
states may be pure or mixed, and erasure rates may vary by column. -/
theorem sharedMaskExpectation
    (Q : List (Fin M) → σ → Fin M → ℝ) (p : (k : Fin M) → σ → β k → ℝ)
    (branch : (k : Fin M) → σ → β k → σ) {ε : ℝ} (hε₁ : ε ≤ 1)
    (hp : ∀ k φ x, 0 ≤ p k φ x) (hprob : ∀ k φ, ∑ x, p k φ x = 1)
    (hn : ∀ L φ j, 0 ≤ Q L φ j)
    (hself : ∀ L φ k, Q (k::L) φ k = Q L φ k)
    (hstep : ∀ L φ k j, k ≠ j → ∀ u : ℝ, 0 ≤ u → u < ε →
      Q (k::L) φ j * √(1-u^2/ε^2) ≤
        (1-u)*(∑ x, p k φ x * Q L (branch k φ x) j) + u*Q L φ j)
    (L : List (Fin M)) (J : Finset (Fin M)) (r : Fin M → ℝ)
    (hr : ∀ k ∈ L, 0 ≤ r k ∧ r k < ε) (φ : σ) :
    ∑ j ∈ J, maskWeight L r ε j * Q L φ j ^ 2 ≤
      maskExpectation p branch r (fun T ψ => ∑ j ∈ T, Q [] ψ j^2) L J φ := by
  induction L generalizing J φ with
  | nil => simp [maskWeight,maskExpectation]
  | cons k L ih =>
    let w := maskWeight L r ε
    let u := r k
    have ⟨hu, huε⟩ := hr k (by simp)
    have hr' : ∀ l ∈ L, 0 ≤ r l ∧ r l < ε := fun l hl => hr l (by simp [hl])
    have hw (j) : 0 ≤ w j := maskWeight_nonneg hr' j
    have hu₁ : 0 ≤ 1-u := sub_nonneg.mpr (huε.le.trans hε₁)
    let A := fun j => ∑ x, p k φ x * (w j * Q L (branch k φ x) j^2)
    let B := fun j => w j * Q L φ j^2
    have perColumn (j : Fin M) :
        maskWeight (k::L) r ε j * Q (k::L) φ j^2 ≤
        (1-u)*(if k ≠ j then A j else 0) + u*B j := by
      change (if k = j then u else 1-u^2/ε^2) * w j * Q (k::L) φ j^2 ≤ _
      by_cases h : k = j
      · subst j
        simp [hself, B, mul_assoc]
      · rw [ite_eq_right h, ite_eq_left h]
        let a := ∑ x, p k φ x * Q L (branch k φ x) j
        let b := Q L φ j
        have hs := pow_le_pow_left₀ (mul_nonneg (hn _ _ _) (Real.sqrt_nonneg _))
          (hstep L φ k j h u hu huε) 2
        rw [mul_pow, Real.sq_sqrt (attenuation_nonneg hu huε)] at hs
        have convex : ((1-u)*a+u*b)^2 ≤ (1-u)*a^2+u*b^2 := by
          nlinarith only [mul_nonneg (mul_nonneg hu hu₁) (sq_nonneg (a-b))]
        have hj := weightedSquare (p k φ) (fun x => Q L (branch k φ x) j) (hp k φ) (hprob k φ)
        have hsq : (1-u^2/ε^2)*Q (k::L) φ j^2 ≤
            (1-u)*(∑ x, p k φ x * Q L (branch k φ x) j^2) + u*b^2 := by
          have h := add_le_add_right (mul_le_mul_of_nonneg_left hj hu₁) (u*b^2)
          linarith only [hs, convex, h]
        have wa : w j * (∑ x, p k φ x * Q L (branch k φ x) j^2) = A j := by
          simp only [A, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
        have scaled := mul_le_mul_of_nonneg_left hsq (hw j)
        rw [mul_add, mul_left_comm _ (1-u), wa, mul_left_comm _ u] at scaled
        change _ ≤ (1-u)*A j + u*(w j*b^2)
        linarith only [scaled]
    have revealSum : (∑ j ∈ J, if k ≠ j then A j else 0) =
        ∑ x, p k φ x * ∑ j ∈ J.erase k, w j * Q L (branch k φ x) j^2 := by
      rw [← Finset.sum_filter, Finset.filter_ne]
      simp only [A, Finset.mul_sum]
      exact Finset.sum_comm
    calc
      _ ≤ ∑ j ∈ J, ((1-u)*(if k ≠ j then A j else 0) + u*B j) := Finset.sum_le_sum fun j _ => perColumn j
      _ = (1-u)*(∑ x, p k φ x * ∑ j ∈ J.erase k, w j*Q L (branch k φ x) j^2) +
          u*(∑ j ∈ J, w j*Q L φ j^2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, revealSum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (ih _ hr' _) (hp k φ x)) hu₁)
        (mul_le_mul_of_nonneg_left (ih _ hr' _) hu)

end FermionDephasing.Proofs.Renyi1
