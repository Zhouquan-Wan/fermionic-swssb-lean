import FermionDephasing.Proofs.Renyi1.RowL4
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin

open scoped BigOperators

namespace Renyi1

/-- Largest eigenvalue of a finite, nonempty, real symmetric matrix. -/
noncomputable def largestEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hP.eigenvalues

/-- Hölder on the target set, with its actual cardinality (also valid if it is empty). -/
theorem sum_le_card_three_quarters {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ≤ (s.card : ℝ) ^ (3/4 : ℝ) * rowL4 s f := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s
    (f := fun _ => (1 : ℝ)) (g := f)
    (p := (4/3 : ℝ)) (q := (4 : ℝ)) (by constructor <;> norm_num)
    (by simp) hf
  simpa [rowL4, show (1 : ℝ) / (4/3) = 3/4 by norm_num] using h

/-- Apply Gershgorin to the actual maximal eigenvalue, then finite Hölder to its row. -/
theorem largestEigenvalue_le_of_rowL4 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (hP : P.IsHermitian) (d a : ι → ℝ)
    (hpos : ∀ i j, 0 ≤ P i j) (hd : ∀ i, P i i ≤ d i)
    (hr : ∀ i, rowL4 (Finset.univ.erase i) (P i) ≤ a i) :
    largestEigenvalue hP ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i => d i + (↑(Fintype.card ι - 1) : ℝ) ^ (3/4 : ℝ) * a i) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hP.eigenvalues
  change Finset.univ.sup' _ _ ≤ _
  rw [hj]
  have heig : Module.End.HasEigenvalue P.toLin' (hP.eigenvalues j) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
    exact hP.eigenvalues_mem_spectrum_real j
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall, Real.dist_eq] at hi
  simp only [Real.norm_eq_abs, abs_of_nonneg (hpos _ _)] at hi
  have hholder := sum_le_card_three_quarters (Finset.univ.erase i) (P i) (fun k _ => hpos i k)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hholder
  apply Finset.le_sup'_of_le _ (Finset.mem_univ i)
  calc
    hP.eigenvalues j ≤ P i i + ∑ k ∈ Finset.univ.erase i, P i k := by
      linarith [(abs_le.mp hi).2]
    _ ≤ _ := add_le_add (hd i) (hholder.trans (mul_le_mul_of_nonneg_left (hr i) (by positivity)))

section
open Matrix
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
/-- Entrywise comparison of finite, real symmetric, nonnegative matrices. -/
theorem largestEigenvalue_mono_entries {A B : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hpos : ∀ i j, 0 ≤ A i j) (hle : ∀ i j, A i j ≤ B i j) :
    largestEigenvalue hA ≤ largestEigenvalue hB := by
  let b := largestEigenvalue hB
  have hcap : B ≤ algebraMap ℝ (Matrix ι ι ℝ) b := by
    apply le_algebraMap_of_spectrum_le _ hB
    rw [hB.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact Finset.le_sup' hB.eigenvalues (Finset.mem_univ i)
  apply Finset.sup'_le
  intro k _
  let v : ι → ℝ := ⇑(hA.eigenvectorBasis k)
  let w : ι → ℝ := fun i => |v i|
  have hn : v ⬝ᵥ v = 1 := by
    have h := EuclideanSpace.inner_eq_star_dotProduct (hA.eigenvectorBasis k) (hA.eigenvectorBasis k)
    simpa [v, real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 k] using h.symm
  have hw : w ⬝ᵥ w = 1 := by
    simpa only [w, dotProduct, ← sq, sq_abs] using hn
  have hm : v ⬝ᵥ A *ᵥ v ≤ w ⬝ᵥ B *ᵥ w := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    calc
      _ ≤ |v i * (A i j * v j)| := le_abs_self _
      _ = w i * (A i j * w j) := by rw [abs_mul, abs_mul, abs_of_nonneg (hpos i j)]
      _ ≤ _ := by
        gcongr
        exact hle i j
  have hform := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hcap)).dotProduct_mulVec_nonneg w
  simp only [star_trivial, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hw, mul_one, sub_nonneg] at hform
  calc
    hA.eigenvalues k = v ⬝ᵥ A *ᵥ v := by simpa [v] using hA.eigenvalues_eq k
    _ ≤ w ⬝ᵥ B *ᵥ w := hm
    _ ≤ _ := hform

end

end Renyi1
