import Renyi2.PeriodicCutoff
import Renyi2.Thermodynamic

/-! Cell averaging of a finite physical pair kernel on the periodic lattice. -/

noncomputable section
namespace Renyi2

variable {d L orb : ℕ} [NeZero L]

/-- Each periodic displacement is represented in the half-open centered box. -/
def displacement (i j : TorusSite d L orb) : Fin d → ℤ :=
  fun μ => (j.1 μ - i.1 μ).valMinAbs

omit [NeZero L] in
theorem displacement_mem_box (i j : TorusSite d L orb) (R : ℕ) :
    displacement i j ∈ cellBox d R ↔ torusDist i j ≤ R := by
  rw [torusDist, cellDist_symm, cellDist_le]
  simp only [displacement, cellBox, Fintype.mem_piFinset, Finset.mem_Icc]
  apply forall_congr'
  intro μ
  omega

/-- Average over all sites and orbitals, extended by zero at unused integer
displacements. The normalization is by the full number of modes. -/
def cellAverage (P : TorusSite d L orb → TorusSite d L orb → ℝ) (r : Fin d → ℤ) : ℝ :=
  ∑ i, ∑ j, if r = displacement i j then P i j / Fintype.card (TorusSite d L orb) else 0

theorem cellAverage_nonneg {P : TorusSite d L orb → TorusSite d L orb → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (r : Fin d → ℤ) : 0 ≤ cellAverage P r := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split
  · exact div_nonneg (hP i j) (Nat.cast_nonneg _)
  · exact le_rfl

theorem cellAverage_finiteSupport (P : TorusSite d L orb → TorusSite d L orb → ℝ) :
    (Function.support (cellAverage P)).Finite := by
  classical
  let sites := TorusSite d L orb
  let reps : Finset (Fin d → ℤ) :=
    Finset.univ.image (fun p : sites × sites => displacement p.1 p.2)
  apply reps.finite_toSet.subset
  intro r hr
  by_contra h
  have hne (i j : sites) : r ≠ displacement i j := by
    rintro rfl
    exact h (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩)
  exact hr (by simp [cellAverage, hne])

theorem cellAverage_summable (P : TorusSite d L orb → TorusSite d L orb → ℝ) :
    Summable (cellAverage P) := summable_of_hasFiniteSupport (cellAverage_finiteSupport P)

private theorem hasSum_exterior_single {α : Type*} [DecidableEq α] (s : Finset α)
    (a : α) (c : ℝ) :
    HasSum (fun x : ↑((s : Set α)ᶜ) => if x.val = a then c else 0)
      (if a ∈ s then 0 else c) := by
  classical
  by_cases ha : a ∈ s
  · have hz (x : ↑((s : Set α)ᶜ)) : x.val ≠ a := fun he => x.property (he ▸ ha)
    simp [ha, hz]
  · let x : ↑((s : Set α)ᶜ) := ⟨a, ha⟩
    have he (y : ↑((s : Set α)ᶜ)) : y.val = a ↔ y = x := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simpa only [he, ite_eq_right ha] using hasSum_ite_eq x c

/-- The tensor of orbital averages has the same exterior mass as the
site-pair sum, including at the finite-volume wrap-around boundary. -/
theorem cellTail_cellAverage (P : TorusSite d L orb → TorusSite d L orb → ℝ) (R : ℕ) :
    cellTail (cellAverage P) R = (∑ i, ∑ j, if R < torusDist i j then P i j else 0) /
      Fintype.card (TorusSite d L orb) := by
  classical
  let v : ℝ := Fintype.card (TorusSite d L orb)
  have hp (i j : TorusSite d L orb) :=
    hasSum_exterior_single (cellBox d R) (displacement i j) (P i j / v)
  have h := hasSum_sum (s := Finset.univ) (fun i _ =>
    hasSum_sum (s := Finset.univ) (fun j _ => hp i j))
  calc
    _ = ∑ i, ∑ j, if displacement i j ∈ cellBox d R then 0 else P i j / v := h.tsum_eq
    _ = _ := by
      simp only [div_eq_mul_inv, Finset.sum_mul, ite_mul, zero_mul, v, displacement_mem_box]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : R < torusDist i j <;> simp [hij, le_of_not_gt, not_le_of_gt]

end Renyi2
