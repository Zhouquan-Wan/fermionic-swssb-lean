import FermionDephasing.Proofs.Renyi2.TailGeometry
import FermionDephasing.Proofs.Renyi2.Volume

/-! The Euclidean exterior mass of a pointwise thermodynamic limit, as in SM S3.2. -/
noncomputable section
open Filter Topology Renyi2 Renyi2.Slater
open FermionDephasing.Proofs.TailGeometry
namespace FermionDephasing.Proofs.TailGeometry

/-- The closed Euclidean ball of integer cell displacements. -/
def euclideanBall (d R : ℕ) :=
  (cellBox d R).filter fun x => (∑ μ, ((x μ).natAbs : ℝ)^2) ≤ (R : ℝ)^2

def euclideanExterior {d : ℕ} (f : (Fin d → ℤ) → ℝ) (R : ℕ) := exterior (euclideanBall d R) f

private theorem displacement_mem_euclidean {d L orb : ℕ} (i j : TorusSite d L orb) (R : ℕ) :
    displacement i j ∈ euclideanBall d R ↔ euclideanCellDist i.1 j.1 ≤ R := by
  have he (μ : Fin d) : (displacement i j μ).natAbs = ((i.1 μ - j.1 μ).valMinAbs).natAbs := by
    rw [displacement,← neg_sub (i.1 μ) (j.1 μ),ZMod.natAbs_valMinAbs_neg]
  rw [euclideanBall,Finset.mem_filter,displacement_mem_box]
  simp only [he]
  have hE := not_congr (euclidean_exterior_iff R i.1 j.1)
  simp only [not_lt] at hE
  exact ⟨fun h => hE.mpr h.2, fun h => ⟨(cellDist_le_euclidean _ _).trans h, hE.mp h⟩⟩

theorem euclideanExterior_modeAverage {d orb n : ℕ} (P : Modes d orb n → Modes d orb n → ℝ) (R : ℕ) :
    euclideanExterior (modeAverage P) R = finiteExterior (@euclideanModeDist d orb n) R P := by
  rw [euclideanExterior,modeAverage,exterior_cellAverage]
  simp only [finiteExterior,Fintype.card_fin]
  congr 1
  let e := siteLabel d orb n
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [← e.sum_comp]
  simp only [e,displacement_mem_euclidean,Equiv.symm_apply_apply,← not_lt,ite_not,euclideanModeDist]
  rfl

/-- Along a pointwise convergent subsequence of the cell-averaged observable,
the full Euclidean exterior sums converge at every radius and retain the
two-sided power law. The input bounds hold at fixed radius before increasing volume. -/
theorem euclideanTailOfCellLimit {d orb : ℕ} {β : ℝ} (hβ : 0 < β)
    (P : (n : ℕ) → Modes d orb n → Modes d orb n → ℝ) (hP : ∀ n i j, 0 ≤ P n i j)
    (hb : FinitePowerTail (fun n R => finiteExterior (@euclideanModeDist d orb n) R (P n)) β)
    {v : ℕ → ℕ} (hv : StrictMono v) {f : (Fin d → ℤ) → ℝ}
    (hpoint : ∀ y, Tendsto (fun l => modeAverage (P (v l)) y) atTop (𝓝 (f y))) :
    Summable f ∧ (∀ R, Tendsto (fun l => finiteExterior (@euclideanModeDist d orb (v l)) R (P (v l)))
      atTop (𝓝 (euclideanExterior f R))) ∧ PowerTail (euclideanExterior f) β := by
  obtain ⟨c,C,hc,hC,h⟩ := hb
  simp_rw [← euclideanExterior_modeAverage] at h ⊢
  have he := exterior_subsequence (euclideanBall d) hv
    (fun n => cellAverage_nonneg (P := fun i j => P n ((siteLabel _ _ _).symm i) ((siteLabel _ _ _).symm j))
      (fun _ _ => hP n _ _)) (fun n => cellAverage_summable _) hpoint hβ h
  exact ⟨he.1, he.2.1, c, C, hc, hC, he.2.2⟩

end FermionDephasing.Proofs.TailGeometry
