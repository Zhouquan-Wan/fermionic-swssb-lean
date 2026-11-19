import Renyi1.Comparison
import Renyi1.CommonMask
import Renyi1.Optimization
import Renyi1.PhysicalCorrelation

/-! The physical fourth-power inequality and its finite-volume and thermodynamic
consequences. All entries here use the actual dephased state on occupation subsets. -/
noncomputable section
open Matrix Filter
open scoped Matrix ComplexOrder MatrixOrder BigOperators Topology
namespace Renyi1
variable {V : ℕ}

/-- Equation (inhom) on the physical hopping row. The homogeneous form includes
zero-probability projected branches. -/
theorem physical_mask {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ψ : Config V → ℂ)
    (i : Fin V) (r : Fin V → ℝ) (hr : ∀ k ∈ Finset.univ.erase i, 0 ≤ r k ∧ r k < t) :
    ∑ j ∈ Finset.univ.erase i, r j * F t ψ i j ^ 2 *
      ∏ k ∈ (Finset.univ.erase i).erase j, (1-r k^2/t^2) ≤
        occupation ψ i * (mass ψ - occupation ψ i) := by
  let Q := fun L φ j => rowQ t L φ i j
  have hm := commonMask_finset Q i t ht ht'
    (fun L φ j => rowQ_nonneg t L φ i j) (fun φ j => rowQ_nil t φ i j)
    (fun L φ j => rowQ_cons_self t L φ i j)
    (fun L φ k j hki hkj _ _ hu hut => rowQ_cons_le ht ht' hu hut L φ hki hkj)
    (Finset.univ.erase i) r (Finset.notMem_erase i _) hr ψ
  apply le_trans _ hm
  apply Finset.sum_le_sum
  intro j hj
  rw [F_eq_rowQ ht.le ht' ψ i j (Finset.mem_erase.mp hj).1.symm]
  exact le_rfl

theorem unconditional_homogeneous {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ψ : Config V → ℂ)
    (i : Fin V) : t^2 * ∑ j ∈ Finset.univ.erase i, F t ψ i j ^ 4 ≤
      2 * Real.exp 1 * (occupation ψ i * (mass ψ - occupation ψ i))^2 :=
  optimize_mask _ _ _ _ ht (mul_nonneg (occupation_nonneg _ _) (sub_nonneg.mpr
    (occupation_le_mass _ _))) (physical_mask ht ht' ψ i)

theorem unconditional_fourth {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ψ : Config V → ℂ)
    (hψ : mass ψ = 1) (i : Fin V) : t^2 * ∑ j ∈ Finset.univ.erase i, F t ψ i j ^ 4 ≤
      2 * Real.exp 1 * (occupation ψ i * (1 - occupation ψ i))^2 := by
  simpa only [hψ] using unconditional_homogeneous ht ht' ψ i

/-- Conditioning is carried out on unnormalized projected vectors. Their two
occupation masses multiply to exactly the joint-probability product in H. -/
theorem conditional_row_norm {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ψ : Config V → ℂ)
    (i : Fin V) (J K : Config V) (hi : i ∉ K) (hJi : i ∉ J) (hJK : Disjoint J K) :
    rowL4 J (F t ψ i) ≤ rowConstant t * affinity K ψ i := by
  let f := fun z => F t (project K z ψ) i
  have htri (j) (hj : j ∈ J) : F t ψ i j ≤ ∑ z ∈ K.powerset, f z j :=
    F_project_le ht.le ht' ψ K i j hi (Finset.disjoint_left.mp hJK hj)
      (fun h => hJi (h ▸ hj))
  calc
    _ ≤ _ := rowL4_mono (fun j _ => F_nonneg _ _ _ _) htri
    _ ≤ ∑ z ∈ K.powerset, rowL4 J (f z) :=
      rowL4_sum_le J K.powerset f (fun _ _ _ _ => F_nonneg _ _ _ _)
    _ ≤ ∑ z ∈ K.powerset, rowConstant t * Real.sqrt (jointZero K z ψ i * jointOne K z ψ i) := by
      apply Finset.sum_le_sum
      intro z _
      let φ := project K z ψ
      have hw := unconditional_homogeneous ht ht' φ i
      have hs : J ⊆ Finset.univ.erase i := fun j hj => Finset.mem_erase.mpr
        ⟨fun he => hJi (he ▸ hj), Finset.mem_univ _⟩
      have hs' := Finset.sum_le_sum_of_subset_of_nonneg hs
        (f := fun j => F t φ i j ^ 4) (fun _ _ _ => by positivity)
      have hz := row_of_fourth J (F t φ i) ht
        (mul_nonneg (occupation_nonneg _ _) (sub_nonneg.mpr (occupation_le_mass _ _)))
        ((mul_le_mul_of_nonneg_left hs' (sq_nonneg t)).trans hw)
      simpa only [jointZero, jointOne, f, φ, mul_comm (mass _ - occupation _ _)] using hz
    _ = _ := (Finset.mul_sum ..).symm

/-- Theorem 1, in the division-free form for normalized arbitrary complex pure inputs. -/
theorem conditional_fourth {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ψ : Config V → ℂ)
    (_hψ : mass ψ = 1) (i : Fin V) (J K : Config V)
    (hi : i ∉ K) (hJi : i ∉ J) (hJK : Disjoint J K) :
    t^2 * ∑ j ∈ J, F t ψ i j ^ 4 ≤ 2 * Real.exp 1 * affinity K ψ i ^ 4 := by
  have h := pow_le_pow_left₀ (rowL4_nonneg _ _)
    (conditional_row_norm ht ht' ψ i J K hi hJi hJK) 4
  rw [rowL4_fourth, mul_pow, rowConstant_fourth] at h
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg t)
    _ = _ := by field_simp [ht.ne']

theorem F_le_affinity {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ψ : Config V → ℂ)
    (K : Config V) {i j : Fin V} (hi : i ∉ K) (hj : j ∉ K) (hij : i ≠ j) :
    F t ψ i j ≤ affinity K ψ i := by
  rw [F_eq_rowQ ht.le ht' _ _ _ hij]
  exact (recordSum_le ht.le ht' _ _).trans (sum_norm_coefficients_le_affinity K ψ hij hi hj)

theorem P_le_affinity {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ψ : Config V → ℂ)
    (K : Config V) {i j : Fin V} (hi : i ∉ K) (hj : j ∉ K) (hij : i ≠ j) :
    P t ψ i j ≤ affinity K ψ i :=
  (P_le_F _ _ _ _).trans (F_le_affinity ht ht' ψ K hi hj hij)

/-- Fourth-norm chain in the statement of Theorem 1. -/
theorem theorem_one {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ψ : Config V → ℂ)
    (hψ : mass ψ = 1) (i : Fin V) (J K : Config V)
    (hi : i ∉ K) (hJi : i ∉ J) (hJK : Disjoint J K) :
    rowL4 J (P t ψ i) ≤ rowL4 J (F t ψ i) ∧
    rowL4 J (F t ψ i) ≤ rowConstant t * affinity K ψ i ∧
    rowConstant t * affinity K ψ i ≤ rowConstant t * Real.sqrt (occupation ψ i * (1-occupation ψ i)) :=
  ⟨rowL4_mono (fun _ _ => P_nonneg _ _ _ _) (fun _ _ => P_le_F _ _ _ _),
    conditional_row_norm ht ht' ψ i J K hi hJi hJK,
    mul_le_mul_of_nonneg_left (affinity_le_sd K ψ i hψ) (rowConstant_nonneg _)⟩

theorem spectral_bound [NeZero V] {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ψ : Config V → ℂ)
    (hψ : mass ψ = 1) :
    0 ≤ largestEigenvalue (P_posSemidef t ψ).isHermitian ∧
    largestEigenvalue (P_posSemidef t ψ).isHermitian ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i => occupation ψ i +
        ((V-1 : ℕ) : ℝ)^(3/4 : ℝ) * (rowConstant t * Real.sqrt (occupation ψ i * (1-occupation ψ i)))) := by
  have hr (i : Fin V) : rowL4 (Finset.univ.erase i) (P t ψ i) ≤
      rowConstant t * Real.sqrt (occupation ψ i * (1-occupation ψ i)) := by
    have h := theorem_one ht ht' ψ hψ i (Finset.univ.erase i) ∅ (by simp) (by simp) (by simp)
    exact h.1.trans (h.2.1.trans h.2.2)
  simpa only [Fintype.card_fin] using
    largestEigenvalue_le (P t ψ) (P_posSemidef t ψ) (occupation ψ)
      (fun i => rowConstant t * Real.sqrt (occupation ψ i * (1-occupation ψ i)))
      (P_nonneg t ψ) (P_diag_le ht.le ht' ψ) hr

/-- The zero-mode matrix has no spectrum. We set its volume observable to zero. -/
def maximalHopping (t : ℝ) {n : ℕ} (ψ : Config n → ℂ) : ℝ :=
  if h : n = 0 then 0 else
    letI : NeZero n := ⟨h⟩
    largestEigenvalue (P_posSemidef t ψ).isHermitian

/-- No macroscopic hopping eigenvalue along any sequence of volumes diverging
to infinity at fixed positive record overlap. -/
theorem no_LRO {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (vol : ℕ → ℕ)
    (hvol : Tendsto vol atTop atTop) (ψ : ∀ n, Config (vol n) → ℂ)
    (hψ : ∀ n, mass (ψ n) = 1) :
    Tendsto (fun n => maximalHopping t (ψ n) / (vol n : ℝ)) atTop (𝓝 0) := by
  apply tendsto_div_volume vol _ (rowConstant t) hvol
  · intro n
    by_cases hz : vol n = 0
    · simp [maximalHopping, hz]
    · let _ : NeZero (vol n) := ⟨hz⟩
      simpa [maximalHopping, hz] using (spectral_bound ht ht' _ (hψ n)).1
  · intro n
    by_cases hz : vol n = 0
    · simp [maximalHopping, hz]
    · let _ : NeZero (vol n) := ⟨hz⟩
      rw [maximalHopping, dite_eq_right hz]
      apply (spectral_bound ht ht' _ (hψ n)).2.trans
      rw [Finset.sup'_le_iff]
      intro i _
      have hn := occupation_nonneg (ψ n) i
      have ho := occupation_le_mass (ψ n) i
      rw [hψ n] at ho
      have hsd : Real.sqrt (occupation (ψ n) i * (1-occupation (ψ n) i)) ≤ 1 := by
        apply Real.sqrt_le_iff.mpr
        exact ⟨zero_le_one, by nlinarith [sq_nonneg (occupation (ψ n) i)]⟩
      rw [mul_comm (rowConstant t) ((vol n : ℝ)^(3/4 : ℝ))]
      apply add_le_add ho
      apply mul_le_mul _ (mul_le_of_le_one_right (rowConstant_nonneg _) hsd)
          (mul_nonneg (rowConstant_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      exact_mod_cast Nat.sub_le (vol n) 1

end Renyi1
