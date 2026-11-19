import Renyi1.CAR
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators Matrix

noncomputable section

namespace Renyi1

variable {V : ℕ}

/-- Splitting on one site's occupation partitions every configuration exactly once. -/
theorem mass_project_split (k : Fin V) (ψ : Config V → ℂ) :
    mass (project {k} ∅ ψ) + mass (project {k} {k} ψ) = mass ψ := by
  rw [mass, mass, mass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  by_cases hk : k ∈ X <;> simp [project, Finset.inter_singleton_of_mem,
    Finset.inter_singleton_of_notMem, hk]

theorem occupation_project_split (k i : Fin V) (ψ : Config V → ℂ) :
    occupation (project {k} ∅ ψ) i + occupation (project {k} {k} ψ) i = occupation ψ i := by
  simp only [occupation, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  by_cases hi : i ∈ X <;> by_cases hk : k ∈ X <;> simp [project,
    Finset.inter_singleton_of_mem, Finset.inter_singleton_of_notMem, hi, hk]

/-- Homogeneous Pauli bound for a projected, possibly zero vector. -/
theorem pauli_row_homogeneous (ψ : Config V → ℂ) (i : Fin V) (J : Config V) (hi : i ∉ J) :
    ∑ j ∈ J, ‖oneBody ψ i j‖ ^ 2 ≤ occupation ψ i * (mass ψ - occupation ψ i) := by
  have hsub : J ⊆ Finset.univ.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hj hi, Finset.mem_univ _⟩
  rcases (mass_nonneg ψ).eq_or_lt with hm | hm
  · obtain rfl := eq_zero_of_mass_zero hm.symm
    simp [oneBody_eq_sum_coefficients, hopCoefficient_apply, occupation]
  have hp := pauli_row (normalize ψ) (mass_normalize hm) i
  have hsum := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => Complex.normSq_nonneg (oneBody (normalize ψ) i j))).trans hp
  rw [occupation_normalize] at hsum
  have hscale (j : Fin V) : ‖oneBody ψ i j‖ ^ 2 =
      mass ψ ^ 2 * Complex.normSq (oneBody (normalize ψ) i j) := by
    conv_lhs => rw [← mass_mul_normalized_oneBody ψ i j]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, mul_pow,
      Complex.sq_norm]
  simp only [hscale, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg (mass ψ))).trans_eq ?_
  field_simp [hm.ne']

/-- `maskWeight` is the coefficient of a column after processing the listed sites:
erasure at its endpoint and squared attenuation at each spectator. -/
def maskWeight (L : List (Fin V)) (r : Fin V → ℝ) (t : ℝ) (j : Fin V) : ℝ :=
  (L.map (fun k => if k = j then r k else 1 - r k ^ 2 / t ^ 2)).prod

private theorem attenuation_nonneg {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t) :
    0 ≤ 1 - r ^ 2 / t ^ 2 := by
  have ht := hr.trans_lt hrt
  apply sub_nonneg.mpr
  apply (div_le_one (sq_pos_of_pos ht)).mpr
  exact pow_le_pow_left₀ hr hrt.le 2

private theorem maskWeight_nonneg {L : List (Fin V)} {r : Fin V → ℝ} {t : ℝ}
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

/-- Iterating the one-site erasure comparison on a whole row. The proof uses the
same split states in every column, and makes no division by a branch probability. -/
theorem commonMask_bound (Q : List (Fin V) → (Config V → ℂ) → Fin V → ℝ)
    (i : Fin V) (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hn : ∀ L ψ j, 0 ≤ Q L ψ j)
    (hbase : ∀ ψ j, Q [] ψ j = ‖oneBody ψ i j‖)
    (hself : ∀ L ψ j, Q (j::L) ψ j = Q L ψ j)
    (hstep : ∀ L ψ k j, k ≠ i → k ≠ j → j ≠ i → ∀ u : ℝ, 0 ≤ u → u < t →
      Q (k::L) ψ j * Real.sqrt (1-u^2/t^2) ≤
        (1-u) * (Q L (project {k} ∅ ψ) j + Q L (project {k} {k} ψ) j) + u * Q L ψ j)
    (L : List (Fin V)) (J : Config V) (r : Fin V → ℝ)
    (hi : i ∉ J) (hiL : i ∉ L) (hr : ∀ k ∈ L, 0 ≤ r k ∧ r k < t)
    (ψ : Config V → ℂ) :
    ∑ j ∈ J, maskWeight L r t j * Q L ψ j ^ 2 ≤ occupation ψ i * (mass ψ - occupation ψ i) := by
  induction L generalizing ψ with
  | nil => simpa [maskWeight, hbase] using pauli_row_homogeneous ψ i J hi
  | cons k L ih =>
    have hk : k ≠ i := fun h => hiL (by simp [h])
    have hit : i ∉ L := fun h => hiL (by simp [h])
    have hrt : ∀ l ∈ L, 0 ≤ r l ∧ r l < t := fun l hl => hr l (by simp [hl])
    have ⟨hr₀, hrk⟩ := hr k (by simp)
    have hr₁ : 0 ≤ 1 - r k := sub_nonneg.mpr (hrk.le.trans ht₁)
    have hatt := attenuation_nonneg hr₀ hrk
    let A := project {k} ∅ ψ
    let B := project {k} {k} ψ
    let w := maskWeight L r t
    let bound := fun (φ : Config V → ℂ) => occupation φ i * (mass φ - occupation φ i)
    have hw (j) : 0 ≤ w j := maskWeight_nonneg hrt j
    have old (φ) : ∑ j ∈ J, w j * Q L φ j ^ 2 ≤ bound φ := ih hit hrt φ
    have splitBound : ∑ j ∈ J, w j * (Q L A j + Q L B j)^2 ≤ bound ψ := by
      have h := split_row_bound J w (Q L A) (Q L B) (fun j _ => hw j)
        (occupation_nonneg A i) (occupation_nonneg B i)
        (sub_nonneg.mpr (occupation_le_mass A i)) (sub_nonneg.mpr (occupation_le_mass B i))
        (old A) (old B)
      have hmass : mass A + mass B = mass ψ := mass_project_split k ψ
      have hocc : occupation A i + occupation B i = occupation ψ i := occupation_project_split k i ψ
      have hfree : (mass A - occupation A i) + (mass B - occupation B i) =
          mass ψ - occupation ψ i := by linarith
      rw [hocc, hfree] at h
      exact h
    calc
      _ ≤ ∑ j ∈ J, ((1-r k) * (w j * (Q L A j + Q L B j)^2) +
          r k * (w j * Q L ψ j ^ 2)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hji := ne_of_mem_of_not_mem hj hi
        simp only [maskWeight, List.map_cons, List.prod_cons]
        change (if k = j then r k else 1-r k^2/t^2) * w j * Q (k::L) ψ j ^ 2 ≤ _
        by_cases he : k = j
        · subst j
          simp only [ite_true, hself]
          nlinarith only [mul_nonneg hr₁ (mul_nonneg (hw k) (sq_nonneg (Q L A k + Q L B k)))]
        · rw [ite_eq_right he]
          let x := Q L A j + Q L B j
          let y := Q L ψ j
          have hlocal : Q (k::L) ψ j * Real.sqrt (1 - r k^2/t^2) ≤ (1-r k)*x + r k*y :=
            hstep L ψ k j hk he hji (r k) hr₀ hrk
          have hsq := pow_le_pow_left₀ (mul_nonneg (hn _ _ _) (Real.sqrt_nonneg _)) hlocal 2
          have hconv : ((1-r k)*x + r k*y)^2 ≤ (1-r k)*x^2 + r k*y^2 := by
            nlinarith only [mul_nonneg (mul_nonneg hr₀ hr₁) (sq_nonneg (x-y))]
          rw [mul_pow, Real.sq_sqrt hatt] at hsq
          have h := mul_le_mul_of_nonneg_left (hsq.trans hconv) (hw j)
          dsimp [x,y] at h
          linarith only [h]
      _ = (1-r k) * (∑ j ∈ J, w j * (Q L A j + Q L B j)^2) +
          r k * ∑ j ∈ J, w j * Q L ψ j^2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ (1-r k)*bound ψ + r k * bound ψ :=
        add_le_add (mul_le_mul_of_nonneg_left splitBound hr₁)
          (mul_le_mul_of_nonneg_left (old ψ) hr₀)
      _ = _ := by dsimp [bound]; ring

theorem maskWeight_toList (J : Config V) (r : Fin V → ℝ) (t : ℝ)
    {j : Fin V} (hj : j ∈ J) :
    maskWeight J.toList r t j = r j * ∏ k ∈ J.erase j, (1-r k^2/t^2) := by
  rw [maskWeight, Finset.prod_map_toList, ← J.mul_prod_erase _ hj, ite_eq_left rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  simp [(Finset.mem_erase.mp hk).1]

/-- The inhomogeneous finite-mask inequality in the product form used in optimization. -/
theorem commonMask_finset (Q : List (Fin V) → (Config V → ℂ) → Fin V → ℝ)
    (i : Fin V) (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hn : ∀ L ψ j, 0 ≤ Q L ψ j)
    (hbase : ∀ ψ j, Q [] ψ j = ‖oneBody ψ i j‖)
    (hself : ∀ L ψ j, Q (j::L) ψ j = Q L ψ j)
    (hstep : ∀ L ψ k j, k ≠ i → k ≠ j → j ≠ i → ∀ u : ℝ, 0 ≤ u → u < t →
      Q (k::L) ψ j * Real.sqrt (1-u^2/t^2) ≤
        (1-u) * (Q L (project {k} ∅ ψ) j + Q L (project {k} {k} ψ) j) + u * Q L ψ j)
    (J : Config V) (r : Fin V → ℝ) (hi : i ∉ J)
    (hr : ∀ k ∈ J, 0 ≤ r k ∧ r k < t) (ψ : Config V → ℂ) :
    ∑ j ∈ J, r j * Q J.toList ψ j ^ 2 * ∏ k ∈ J.erase j, (1-r k^2/t^2) ≤
      occupation ψ i * (mass ψ - occupation ψ i) := by
  apply le_trans _ (commonMask_bound Q i t ht ht₁ hn hbase hself hstep J.toList J r hi
    (by simpa using hi) (fun k hk => hr k (by simpa using hk)) ψ)
  apply Finset.sum_le_sum
  intro j hj
  rw [maskWeight_toList J r t hj]
  exact le_of_eq (by ring)

end Renyi1
