import FermionDephasing.Proofs.Renyi1.FiniteOutcomeMask
import FermionDephasing.Proofs.Renyi1.Pauli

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
  let branch := fun k (φ : Config V → ℂ) (x : Bool) =>
    project {k} (if x then {k} else ∅) φ
  apply finiteOutcomeMaskBound (β := fun _ => Bool) J (fun k => k ≠ i) Q branch
    (fun φ => occupation φ i) (fun φ => mass φ - occupation φ i) t ht₁
    (fun φ => occupation_nonneg φ i) (fun φ => sub_nonneg.mpr (occupation_le_mass φ i))
  · intro k φ
    simpa [branch, Fintype.sum_bool, add_comm] using occupation_project_split k i φ
  · intro k φ
    have hm := mass_project_split k φ
    have ho := occupation_project_split k i φ
    simp [branch]
    linarith
  · exact hn
  · intro φ
    simpa [hbase] using pauli_row_homogeneous φ i J hi
  · exact hself
  · intro L φ k j hk hj hkj u hu hut
    simpa [branch, Fintype.sum_bool, add_comm] using
      hstep L φ k j hk hkj (ne_of_mem_of_not_mem hj hi) u hu hut
  · exact fun k hk he => hiL (he ▸ hk)
  · exact hr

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
