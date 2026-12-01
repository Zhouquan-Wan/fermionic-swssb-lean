import FermionDephasing.Proofs.Fock
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators Matrix

noncomputable section

namespace Renyi1

variable {V : ℕ}

/-- `maskWeight` is the coefficient of a column after processing the listed sites:
erasure at its endpoint and squared attenuation at each spectator. -/
def maskWeight (L : List (Fin V)) (r : Fin V → ℝ) (t : ℝ) (j : Fin V) : ℝ :=
  (L.map (fun k => if k = j then r k else 1 - r k ^ 2 / t ^ 2)).prod

theorem attenuation_nonneg {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t) :
    0 ≤ 1 - r ^ 2 / t ^ 2 := by
  have ht := hr.trans_lt hrt
  apply sub_nonneg.mpr
  apply (div_le_one (sq_pos_of_pos ht)).mpr
  exact pow_le_pow_left₀ hr hrt.le 2

theorem maskWeight_nonneg {L : List (Fin V)} {r : Fin V → ℝ} {t : ℝ}
    (hr : ∀ k ∈ L, 0 ≤ r k ∧ r k < t) (j : Fin V) : 0 ≤ maskWeight L r t j := by
  induction L with
  | nil => simp [maskWeight]
  | cons k L ih =>
    simp only [maskWeight, List.map_cons, List.prod_cons] at *
    apply mul_nonneg _ (ih (fun a h => hr a (by simp [h])))
    obtain ⟨h₁, h₂⟩ := hr k (by simp)
    split
    · exact h₁
    · exact attenuation_nonneg h₁ h₂

/-- Squared Minkowski followed by two-dimensional Cauchy–Schwarz. All four masses
may vanish. -/
private theorem split_row_bound {ι : Type*} (J : Finset ι) (w A B : ι → ℝ)
    (hw : ∀ j ∈ J, 0 ≤ w j) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hA : ∑ j ∈ J, w j * A j ^ 2 ≤ a*c)
    (hB : ∑ j ∈ J, w j * B j ^ 2 ≤ b*d) :
    ∑ j ∈ J, w j * (A j + B j)^2 ≤ (a+b)*(c+d) := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul J
    (f := fun j => w j * A j ^ 2) (g := fun j => w j * B j ^ 2)
    (r := fun j => w j * A j * B j)
    (fun j hj => mul_nonneg (hw j hj) (sq_nonneg _))
    (fun j hj => mul_nonneg (hw j hj) (sq_nonneg _))
    (fun j _ => by apply le_of_eq; ring)
  have hprod := mul_le_mul hA hB
    (Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (sq_nonneg _)) (mul_nonneg ha hc)
  let C := ∑ j ∈ J, w j * A j * B j
  have hcross : C ^ 2 ≤ a*c*(b*d) := hcs.trans hprod
  have htwo : 2 * C ≤ a*d+b*c := by
    by_contra! h
    have := mul_self_lt_mul_self (add_nonneg (mul_nonneg ha hd) (mul_nonneg hb hc)) h
    nlinarith [sq_nonneg (a*d-b*c)]
  calc
    _ = (∑ j ∈ J, w j * A j ^ 2) + (∑ j ∈ J, w j * B j ^ 2) + 2*C := by
      simp only [C, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by nlinarith

/-- A finite-outcome split preserves a homogeneous row bound when the two
nonnegative factors partition across outcomes. Zero branches require no
normalization. -/
private theorem sum_split_row_bound {ι β : Type*} [Fintype β] (J : Finset ι)
    (w : ι → ℝ) (f : β → ι → ℝ) (a b : β → ℝ)
    (hw : ∀ j ∈ J, 0 ≤ w j) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hf : ∀ x, ∑ j ∈ J, w j * f x j ^ 2 ≤ a x * b x) :
    ∑ j ∈ J, w j * (∑ x, f x j)^2 ≤ (∑ x, a x) * (∑ x, b x) := by
  classical
  suffices ∀ s : Finset β, ∑ j ∈ J, w j * (∑ x ∈ s, f x j)^2 ≤
      (∑ x ∈ s, a x) * (∑ x ∈ s, b x) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact split_row_bound J w (f x) (fun j => ∑ y ∈ s, f y j) hw
      (ha x) (Finset.sum_nonneg fun y _ => ha y) (hb x) (Finset.sum_nonneg fun y _ => hb y)
      (hf x) ih

/-- Shared-mask induction for arbitrary finite outcome alphabets, for the
spectator steps of Supplemental Eq. (S21). The same branch projections enter
every column. The base row bound and one-record comparison are the two
physical inputs. -/
theorem finiteOutcomeMaskBound {σ : Type*} {β : Fin V → Type*}
    [∀ k, Fintype (β k)] (J : Finset (Fin V)) (allowed : Fin V → Prop)
    (Q : List (Fin V) → σ → Fin V → ℝ) (branch : (k : Fin V) → σ → β k → σ)
    (a b : σ → ℝ) (t : ℝ) (ht₁ : t ≤ 1)
    (ha : ∀ ψ, 0 ≤ a ψ) (hb : ∀ ψ, 0 ≤ b ψ)
    (ha_split : ∀ k ψ, ∑ x, a (branch k ψ x) = a ψ)
    (hb_split : ∀ k ψ, ∑ x, b (branch k ψ x) = b ψ)
    (hn : ∀ L ψ j, 0 ≤ Q L ψ j)
    (hbase : ∀ ψ, ∑ j ∈ J, Q [] ψ j ^ 2 ≤ a ψ * b ψ)
    (hself : ∀ L ψ j, Q (j::L) ψ j = Q L ψ j)
    (hstep : ∀ L ψ k j, allowed k → j ∈ J → k ≠ j → ∀ u : ℝ, 0 ≤ u → u < t →
      Q (k::L) ψ j * √(1-u^2/t^2) ≤
        (1-u) * (∑ x, Q L (branch k ψ x) j) + u * Q L ψ j)
    (L : List (Fin V)) (r : Fin V → ℝ) (hL : ∀ k ∈ L, allowed k)
    (hr : ∀ k ∈ L, 0 ≤ r k ∧ r k < t) (ψ : σ) :
    ∑ j ∈ J, maskWeight L r t j * Q L ψ j ^ 2 ≤ a ψ * b ψ := by
  induction L generalizing ψ with
  | nil => simpa [maskWeight] using hbase ψ
  | cons k L ih =>
    have hrt : ∀ l ∈ L, 0 ≤ r l ∧ r l < t := fun l hl => hr l (by simp [hl])
    have ⟨hr₀, hrk⟩ := hr k (by simp)
    have hr₁ : 0 ≤ 1 - r k := sub_nonneg.mpr (hrk.le.trans ht₁)
    have hatt := attenuation_nonneg hr₀ hrk
    let w := maskWeight L r t
    let X := fun j => ∑ x, Q L (branch k ψ x) j
    have hw (j) : 0 ≤ w j := maskWeight_nonneg hrt j
    have old (φ) : ∑ j ∈ J, w j * Q L φ j ^ 2 ≤ a φ * b φ :=
      ih (fun l hl => hL l (by simp [hl])) hrt φ
    have reveal := sum_split_row_bound J w (fun x => Q L (branch k ψ x))
      (fun x => a (branch k ψ x)) (fun x => b (branch k ψ x))
      (fun j _ => hw j) (fun _ => ha _) (fun _ => hb _) (fun _ => old _)
    rw [ha_split, hb_split] at reveal
    calc
      _ ≤ ∑ j ∈ J, ((1-r k) * (w j * X j ^ 2) + r k * (w j * Q L ψ j ^ 2)) := by
        apply Finset.sum_le_sum
        intro j hj
        change (if k = j then r k else 1-r k^2/t^2) * w j * Q (k::L) ψ j ^ 2 ≤ _
        by_cases he : k = j
        · subst j
          simp only [ite_true, hself]
          nlinarith only [mul_nonneg hr₁ (mul_nonneg (hw k) (sq_nonneg (X k)))]
        · rw [ite_eq_right he]
          have hlocal := hstep L ψ k j (hL _ (by simp)) hj he (r k) hr₀ hrk
          change Q (k::L) ψ j * √(1-r k^2/t^2) ≤ (1-r k)*X j + r k * Q L ψ j at hlocal
          have hsq := pow_le_pow_left₀ (mul_nonneg (hn _ _ _) (Real.sqrt_nonneg _)) hlocal 2
          have hconv : ((1-r k)*X j + r k*Q L ψ j)^2 ≤ (1-r k)*X j^2 + r k*(Q L ψ j)^2 := by
            nlinarith only [mul_nonneg (mul_nonneg hr₀ hr₁) (sq_nonneg (X j-Q L ψ j))]
          rw [mul_pow, Real.sq_sqrt hatt] at hsq
          have h := mul_le_mul_of_nonneg_left (hsq.trans hconv) (hw j)
          linarith only [h]
      _ = (1-r k) * (∑ j ∈ J, w j * X j^2) + r k * ∑ j ∈ J, w j * Q L ψ j^2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ (1-r k)*(a ψ*b ψ) + r k*(a ψ*b ψ) :=
        add_le_add (mul_le_mul_of_nonneg_left reveal hr₁) (mul_le_mul_of_nonneg_left (old ψ) hr₀)
      _ = _ := by ring

theorem maskWeight_toList (J : Config V) (r : Fin V → ℝ) (t : ℝ)
    {j : Fin V} (hj : j ∈ J) :
    maskWeight J.toList r t j = r j * ∏ k ∈ J.erase j, (1-r k^2/t^2) := by
  rw [maskWeight, Finset.prod_map_toList, ← J.mul_prod_erase _ hj, ite_eq_left rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  simp [(Finset.mem_erase.mp hk).1]

end Renyi1
