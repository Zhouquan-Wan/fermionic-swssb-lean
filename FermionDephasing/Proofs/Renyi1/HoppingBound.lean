import FermionDephasing.Proofs.Renyi1.Comparison
import FermionDephasing.Proofs.Renyi1.CommonMask
import FermionDephasing.Proofs.Renyi1.Optimization

/-! The physical mask and unconditional fourth-power hopping bound. -/

noncomputable section
open scoped BigOperators
namespace Renyi1
variable {V : ℕ}

/-- Weighted fidelity bound for a hopping row under a shared erasure mask.
The homogeneous form also covers projected branches of zero probability. -/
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

end Renyi1
