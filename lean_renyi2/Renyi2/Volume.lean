import Renyi2.Cells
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

def modeCutoff {d orb n : ℕ} (s k : ℕ) (hk : 1 ≤ k) (hn : 2*((k+1)*s) < n+1) :
    SpatialCutoff (@modeDist d orb n) s ((2*k+1)*s) ((1+1/(k : ℝ))^d) :=
  (periodicCutoff s k hk hn).pullback (siteLabel _ _ _)

theorem modeBall_card {d orb n : ℕ} (i : Modes d orb n) (r : ℕ) :
    (Finset.univ.filter (fun j => modeDist i j ≤ r)).card ≤ (2*r+1)^d*orb := by
  let e := siteLabel d orb n
  have h : (Finset.univ.filter (fun j => modeDist i j ≤ r)).map e.toEmbedding =
      Finset.univ.filter (fun j => torusDist (e i) j ≤ r) := by
    apply Finset.ext
    intro j
    rw [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    change torusDist (e i) (e (e.symm j)) ≤ r ↔ _
    rw [Equiv.apply_symm_apply]
  rw [← Finset.card_map (f := e.toEmbedding), h]
  exact torus_ball_card_le _ _

def modeAverage {d orb n : ℕ} (P : Modes d orb n → Modes d orb n → ℝ) : (Fin d → ℤ) → ℝ :=
  cellAverage fun i j => P ((siteLabel _ _ _).symm i) ((siteLabel _ _ _).symm j)

theorem modeAverage_tail {d orb n : ℕ} (P : Modes d orb n → Modes d orb n → ℝ) (R : ℕ) :
    cellTail (modeAverage P) R = (∑ i, ∑ j, if R < modeDist i j then P i j else 0) /
      Fintype.card (Modes d orb n) := by
  rw [modeAverage, cellTail_cellAverage, Fintype.card_fin]
  congr 1
  let e := siteLabel d orb n
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply, modeDist, e]
  rfl

end Renyi2
