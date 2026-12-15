import FermionDephasing.Proofs.Renyi1.Records.BlockMaskExpectation

/-! Cardinality and entropy moments of the shared erasure mask. -/

noncomputable section
namespace FermionDephasing.Proofs.Renyi1

variable {M : ℕ} {σ : Type} {β : Fin M → Type} [∀ k, Fintype (β k)]
variable (p : (k : Fin M) → σ → β k → ℝ) (branch : (k : Fin M) → σ → β k → σ)
variable (r : Fin M → ℝ)
local notation "E" => maskExpectation p branch r

private theorem maskExpectation_nonneg (hp : ∀ k φ x, 0 ≤ p k φ x)
    (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (f : Finset (Fin M) → σ → ℝ) (hf : ∀ J φ, 0 ≤ f J φ)
    (L : List (Fin M)) (J : Finset (Fin M)) (φ : σ) : 0 ≤ E f L J φ := by
  induction L generalizing J φ with
  | nil => exact hf J φ
  | cons k L ih =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hr k).2)
      (Finset.sum_nonneg fun x _ => mul_nonneg (hp ..) (ih ..)))
      (mul_nonneg (hr k).1 (ih ..))

private theorem maskExpectation_smul (c : ℝ) (f : Finset (Fin M) → σ → ℝ)
    (L : List (Fin M)) (J : Finset (Fin M)) (φ : σ) :
    E (fun J φ => c * f J φ) L J φ = c * E f L J φ := by
  induction L generalizing J φ with
  | nil => rfl
  | cons k L ih =>
    simp only [maskExpectation, ih]
    simp_rw [mul_left_comm (p k φ _) c, ← Finset.mul_sum]
    ring

/-- Cauchy–Schwarz for an expectation taken over an entire tree of masks and
measurement outcomes. Conditional probabilities can depend on the state. -/
theorem maskExpectation_cauchy (hp : ∀ k φ x, 0 ≤ p k φ x) (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1)
    (f g h : Finset (Fin M) → σ → ℝ) (hf : ∀ J φ, 0 ≤ f J φ) (hg : ∀ J φ, 0 ≤ g J φ)
    (hs : ∀ J φ, (h J φ)^2 ≤ f J φ * g J φ)
    (L : List (Fin M)) (J : Finset (Fin M)) (φ : σ) :
    (E h L J φ)^2 ≤ E f L J φ * E g L J φ := by
  induction L generalizing J φ with
  | nil => exact hs J φ
  | cons k L ih =>
    let w : Option (β k) → ℝ := fun o => o.elim (r k) (fun x => (1-r k)*p k φ x)
    let val := fun (z : Finset (Fin M) → σ → ℝ) (o : Option (β k)) =>
      o.elim (E z L J φ) (fun x => E z L (J.erase k) (branch k φ x))
    have hw (o) : 0 ≤ w o := by
      cases o with
      | none => exact (hr k).1
      | some x => exact mul_nonneg (sub_nonneg.mpr (hr k).2) (hp ..)
    have vn (z) (hz : ∀ T ψ, 0 ≤ z T ψ) (o) : 0 ≤ val z o := by
      cases o <;> exact maskExpectation_nonneg p branch r hp hr z hz _ _ _
    have vh (o) : (val h o)^2 ≤ val f o * val g o := by cases o <;> exact ih _ _
    have pack (z) : ∑ o, w o * val z o = E z (k::L) J φ := by
      simp [w, val, Fintype.sum_option, maskExpectation, Finset.mul_sum, mul_assoc, add_comm]
    rw [← pack h, ← pack f, ← pack g]
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun o _ => mul_nonneg (hw o) (vn _ hf o)) (fun o _ => mul_nonneg (hw o) (vn _ hg o))
    intro o _
    calc
      _ = (w o)^2 * (val h o)^2 := mul_pow ..
      _ ≤ (w o)^2 * (val f o * val g o) := mul_le_mul_of_nonneg_left (vh o) (sq_nonneg _)
      _ = _ := by ring

/-- Conditional information that decreases on average under each revealed
measurement also decreases under the random mask. -/
theorem maskExpectation_conditional (hp : ∀ k φ x, 0 ≤ p k φ x)
    (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (H : σ → ℝ)
    (hcond : ∀ k ψ, ∑ x, p k ψ x * H (branch k ψ x) ≤ H ψ)
    (L : List (Fin M)) (J : Finset (Fin M)) (φ : σ) :
    E (fun _ ψ => H ψ) L J φ ≤ H φ := by
  induction L generalizing J φ with
  | nil => exact le_rfl
  | cons k L ih =>
    calc
      _ ≤ (1-r k)*H φ + r k*H φ := add_le_add
        (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (ih (J.erase k) (branch k φ x)) (hp k φ x)).trans (hcond k φ)) (sub_nonneg.mpr (hr k).2))
        (mul_le_mul_of_nonneg_left (ih J φ) (hr k).1)
      _ = _ := by ring

private def retention (L : List (Fin M)) (r : Fin M → ℝ) (j : Fin M) :=
  (L.map fun k => if k = j then r k else 1).prod

private theorem survivor_count (hprob : ∀ k φ, ∑ x, p k φ x = 1)
    (L : List (Fin M)) (J : Finset (Fin M)) (φ : σ) :
    E (fun T _ => (T.card : ℝ)) L J φ = ∑ j ∈ J, retention L r j := by
  induction L generalizing J φ with
  | nil => simp [maskExpectation, retention]
  | cons k L ih =>
    simp only [maskExpectation, ih, ← Finset.sum_mul, hprob, one_mul]
    rw [← Finset.filter_ne J k, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : k = j
    · simp [retention, e]
    · simp [retention, e]
      ring

/-- The expected number of erased targets equals the sum of their erasure
probabilities. The result is independent of quantum measurement outcomes. -/
theorem maskExpectation_card (hprob : ∀ k φ, ∑ x, p k φ x = 1)
    (J : Finset (Fin M)) (φ : σ) :
    E (fun T _ => (T.card : ℝ)) J.toList J φ = ∑ j ∈ J, r j := by
  rw [survivor_count p branch r hprob]
  apply Finset.sum_congr rfl
  intro j hj
  simp [retention, Finset.prod_map_toList, hj]

private theorem maskExpectation_affine_bound (hp : ∀ k φ x, 0 ≤ p k φ x)
    (hprob : ∀ k φ, ∑ x, p k φ x = 1) (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1)
    (f g : Finset (Fin M) → σ → ℝ) (hf : ∀ T ψ, f T ψ ≤ 1 + 2*g T ψ)
    (L : List (Fin M)) (T : Finset (Fin M)) (ψ : σ) :
    E f L T ψ ≤ 1 + 2 * E g L T ψ := by
  induction L generalizing T ψ with
  | nil => exact hf T ψ
  | cons k L ih =>
    simp only [maskExpectation]
    have hb := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
      mul_le_mul_of_nonneg_left (ih (T.erase k) (branch k ψ x)) (hp k ψ x)
    simp only [mul_add, mul_one, mul_left_comm (p k ψ _) 2, Finset.sum_add_distrib,
      ← Finset.mul_sum, hprob] at hb
    linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (hr k).2),
      mul_le_mul_of_nonneg_left (ih T ψ) (hr k).1]

/-- Average the entropy bound on a row over the common mask and measurement outcomes.
Cauchy–Schwarz separates the number of survivors from their conditional entropy. -/
theorem maskEntropyRow (hp : ∀ k φ x, 0 ≤ p k φ x) (hprob : ∀ k φ, ∑ x, p k φ x = 1)
    (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1)
    (H : σ → ℝ) (hH : ∀ ψ, 0 ≤ H ψ)
    (hcond : ∀ k ψ, ∑ x, p k ψ x * H (branch k ψ x) ≤ H ψ)
    (q : σ → Fin M → ℝ)
    (hrow : ∀ T ψ, (∑ j ∈ T, q ψ j^2) ≤ 1 + 2*√(2*(T.card : ℝ)*H ψ))
    (J : Finset (Fin M)) (φ : σ) :
    E (fun T ψ => ∑ j ∈ T, q ψ j^2) J.toList J φ ≤
      1 + 2*√(2*(∑ j ∈ J, r j)*H φ) := by
  let g := fun (T : Finset (Fin M)) ψ => √(2*(T.card : ℝ)*H ψ)
  have cauchy := maskExpectation_cauchy p branch r hp hr
    (fun T _ => 2*(T.card : ℝ)) (fun _ ψ => H ψ) g
    (fun T _ => by positivity) (fun _ ψ => hH ψ)
    (fun T ψ => (Real.sq_sqrt (mul_nonneg (by positivity : 0 ≤ 2*(T.card : ℝ)) (hH ψ))).le) J.toList J φ
  rw [maskExpectation_smul p branch r 2 (fun T _ => (T.card : ℝ)),
    maskExpectation_card p branch r hprob J φ] at cauchy
  have h := cauchy.trans (mul_le_mul_of_nonneg_left
    (maskExpectation_conditional p branch r hp hr H hcond _ _ _)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => (hr j).1)))
  exact (maskExpectation_affine_bound p branch r hp hprob hr _ g hrow _ _ _).trans
    (by linarith only [Real.le_sqrt_of_sq_le h])

end FermionDephasing.Proofs.Renyi1
