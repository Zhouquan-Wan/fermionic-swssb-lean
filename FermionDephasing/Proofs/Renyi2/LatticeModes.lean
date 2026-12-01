import FermionDephasing.Proofs.Renyi2.PeriodicCutoff
import QICLean.Algebra.L2OpNormReindex

/-! Site numbering for the occupation basis. The volume parameter `n` denotes
side length `n+1`, enumerating precisely the positive side lengths. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace Renyi2

theorem hsNorm_sq {ι : Type*} [Fintype ι] (A : SiteMatrix ι) :
    hsNorm A ^ 2 = (∑ i, ∑ j, ‖A i j‖^2) / Fintype.card ι := by
  rw [hsNorm, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]

theorem tailNorm_sq {ι : Type*} [Fintype ι] (dist : ι → ι → ℕ) (R : ℕ) (A : SiteMatrix ι) :
    tailNorm dist R A ^ 2 = (∑ i, ∑ j, if R < dist i j then ‖A i j‖^2 else 0) /
      Fintype.card ι := by
  simp [tailNorm, hsNorm_sq, farPart, apply_ite]

theorem hsNorm_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (A : SiteMatrix ι) :
    hsNorm (Matrix.reindex e e A) = hsNorm A := by
  classical
  apply (sq_eq_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp
  rw [hsNorm_sq, hsNorm_sq, Fintype.card_congr e]
  congr 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact e.symm.sum_comp (fun j => ‖A i j‖^2)

/-- Pull a cutoff back along the chosen numbering of the site's modes. -/
def SpatialCutoff.pullback {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {dist : κ → κ → ℕ} {s r : ℕ} {K : ℝ}
    (c : SpatialCutoff dist s r K) (e : ι ≃ κ) :
    SpatialCutoff (fun i j => dist (e i) (e j)) s r K where
  cut A := Matrix.reindex e.symm e.symm (c.cut (Matrix.reindex e e A))
  range_cut A i j h := c.range_cut _ (e i) (e j) h
  norm_cut A := by simpa only [Matrix.l2_opNorm_reindex_equiv] using c.norm_cut (Matrix.reindex e e A)
  error_cut A := by
    let B := Matrix.reindex e e A
    have herr := c.error_cut B
    have hsub : A - Matrix.reindex e.symm e.symm (c.cut B) =
        Matrix.reindex e.symm e.symm (B-c.cut B) := by ext; simp [B]
    have hfar : farPart dist s B = Matrix.reindex e e (farPart (fun i j => dist (e i) (e j)) s A) := by
      ext; simp [farPart, B]
    change hsNorm (A - Matrix.reindex e.symm e.symm (c.cut B)) ≤ _
    unfold tailNorm at herr ⊢
    rw [hsub, hsNorm_reindex, ← hsNorm_reindex e (farPart _ _ A), ← hfar]
    exact herr

abbrev Lattice (d orb n : ℕ) := TorusSite d (n+1) orb
abbrev Modes (d orb n : ℕ) := Fin (Fintype.card (Lattice d orb n))

def siteLabel (d orb n : ℕ) : Modes d orb n ≃ Lattice d orb n := (Fintype.equivFin _).symm

def modeDist {d orb n : ℕ} (i j : Modes d orb n) : ℕ :=
  torusDist (siteLabel _ _ _ i) (siteLabel _ _ _ j)

theorem modeDist_self {d orb n : ℕ} (i : Modes d orb n) : modeDist i i = 0 :=
  torusDist_self _

theorem modeDist_triangle {d orb n : ℕ} (i j l : Modes d orb n) :
    modeDist i l ≤ modeDist i j + modeDist j l := torusDist_triangle _ _ _

end Renyi2
