import Renyi2.Stability
import Renyi2.SlaterComparison
import Renyi2.SlaterTrace

/-! Infrared stability at every finite dephasing time for a Slater family
on periodic lattices, including non-translation-invariant inputs and rates. -/

noncomputable section
open Matrix Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Renyi2
open Slater

/-- The physical correlator at fixed displacement, with full-site-volume
normalization and one representative of each periodic displacement. -/
def slaterCells {d orb n : ℕ} (t : ℝ) (Γ : Matrix (Modes d orb n) (Modes d orb n) ℝ)
    (ψ : Config (Fintype.card (Lattice d orb n)) → ℂ) : (Fin d → ℤ) → ℝ :=
  modeAverage (d := d) (orb := orb) (n := n) (renyiHopping (dephased t Γ ψ))

private theorem rescaled_gap {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P A : SiteMatrix ι} {H : ℝ} (hH : 0 ≤ H) (hP₀ : 0 ≤ P) (hP : P ≤ 1)
    (hlo : Real.exp (-H) • P ≤ A) (hhi : A ≤ Real.exp H • P) :
    let X := Real.exp (-H) • A
    ‖X‖ ≤ 1 ∧ ‖1-X‖ ≤ 1 ∧ ‖P-X‖ ≤ 1 - Real.exp (-(2*H)) := by
  let s := Real.exp (-H)
  have hs : 0 ≤ s := (Real.exp_pos _).le
  have h₁ := smul_le_smul_of_nonneg_left hhi hs
  have h₂ := smul_le_smul_of_nonneg_left hlo hs
  have hid : s * Real.exp H = 1 := by dsimp [s]; rw [← Real.exp_add]; simp
  have hsq : s * Real.exp (-H) = Real.exp (-(2*H)) := by dsimp [s]; rw [← Real.exp_add]; congr 1; ring
  rw [smul_smul,hid,one_smul] at h₁
  rw [smul_smul,hsq] at h₂
  exact gap_contraction (Real.exp_le_one_iff.mpr (by linarith)) hP
    ((smul_nonneg (Real.exp_pos _).le hP₀).trans h₂) h₁ h₂

/-- Theorem slatertail. A normalized pure Slater is characterized by the
idempotence of its physical one-body density matrix. Side length is `n+1`;
the exterior sum uses the maximum periodic cell distance. At each fixed
radius the finite-volume tails converge along the supplied subsequence to the
infinite exterior sum, which has the same two-sided power law as the input. -/
theorem slatertail {d orb : ℕ} [NeZero orb]
    (ψ : (n : ℕ) → Config (Fintype.card (Lattice d orb n)) → ℂ)
    (hn : ∀ n, mass (ψ n) = 1)
    (hSlater : ∀ n, oneBody (ψ n) * oneBody (ψ n) = oneBody (ψ n))
    (Γ : (n : ℕ) → Matrix (Modes d orb n) (Modes d orb n) ℝ)
    (hΓ : ∀ n, (Γ n).PosSemidef) {r : ℕ} {J t β : ℝ}
    (hJ : 0 ≤ J) (ht : 0 ≤ t) (hβ : 0 < β)
    (hrange : ∀ n i j, r < @modeDist d orb n i j → Γ n i j = 0)
    (hrow : ∀ n i, ∑ j, |Γ n i j| ≤ J)
    {T₀ : ℕ → ℝ}
    (hlim : ∀ R, 0 < R → Tendsto (fun n => tailNorm (@modeDist d orb n) R (oneBody (ψ n))^2)
      atTop (𝓝 (T₀ R)))
    (hbare : PowerTail T₀ β) {v : ℕ → ℕ} (hv : StrictMono v) {g : (Fin d → ℤ) → ℝ}
    (hpoint : ∀ y, Tendsto (fun l => slaterCells (d := d) (orb := orb) (n := v l)
      t (Γ (v l)) (ψ (v l)) y) atTop (𝓝 (g y))) :
    (∀ R, Tendsto (fun l => cellTail (slaterCells (d := d) (orb := orb) (n := v l)
        t (Γ (v l)) (ψ (v l))) R) atTop (𝓝 (cellTail g R))) ∧
    PowerTail (cellTail g) β := by
  classical
  let P n := oneBody (ψ n)
  let K n := dephasingKernel t (Γ n)
  let A n := oneHole (K n) (ψ n)
  let z := (2*r+1)^d*orb
  let H := fieldBound t J z
  let X n := Real.exp (-H) • A n
  let C n := slaterCells (d := d) (orb := orb) (n := n) t (Γ n) (ψ n)
  let T n R := cellTail (C n) R
  have hH : 0 ≤ H := fieldBound_nonneg ht hJ z
  have hε : 0 ≤ 1 - Real.exp (-(2*H)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hz (n) (i : Modes d orb n) :
      (Finset.univ.filter (fun j => Γ n i j ≠ 0)).card ≤ z := by
    apply le_trans (Finset.card_le_card _) (modeBall_card i r)
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, le_of_not_gt fun h => hj.2 (hrange n i j h)⟩
  have gap n := rate_oneHole t ht (Γ n) (hΓ n) hJ (hrow n) (hz n) (ψ n) (hn n) (hSlater n)
  have hT (n R) : T n R = finiteExterior (@modeDist d orb n) R (hopping (K n) (ψ n)) := by
    simp only [T,C,slaterCells,modeAverage_tail,renyiHopping_eq_hopping,finiteExterior,K]
  obtain ⟨c,B,hc,hB,hbounds⟩ := periodic_tail_bounds P X T hβ hε (by linarith [Real.exp_pos (-(2*H))])
    (fun n => ⟨hSlater n, by simp [X, show P n*A n=A n from (gap n).1],
      by simp [X, show A n*P n=A n from (gap n).2.1]⟩)
    (fun n => by
      have hP₀ : 0 ≤ P n := (oneBody_psd _).nonneg
      have hP : P n ≤ 1 := Matrix.le_iff.mpr (one_sub_oneBody_psd _ (hn n))
      exact ⟨(CStarAlgebra.norm_le_one_iff_of_nonneg _ hP₀).mpr hP,
        rescaled_gap hH hP₀ hP (gap n).2.2.1 (gap n).2.2.2.1⟩)
    (fun n R => by
      rw [hT, tailNorm_sq_exterior]
      apply finiteExterior_mono
      intro i j
      apply LE.le.trans _ ((gap n).2.2.2.2 i j)
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [X,Matrix.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        using mul_le_of_le_one_left (norm_nonneg (A n i j)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hH)))
    (fun n R b _ hw => by
      rw [hT]
      apply rate_exterior_upper _ _ _ (hn n) hH
      intro s u
      let h := replicaField t (Γ n) s u
      have hh (i) : |h i| ≤ H := replicaField_bound t ht _ (fun i j => by
        simpa using (hΓ n).isHermitian.apply j i) hJ (hrow n) (hz n) s u i
      exact hw (fieldError H h) _ (fieldError_norm H h hH hh) (fieldError_range _ _ _ modeDist_self) (sampleHoleTransfer_recurrence _ _ _ (hn n) (hSlater n)))
    hlim hbare
  have hnC (n y) : 0 ≤ C n y := by
    apply cellAverage_nonneg
    intro i j
    rw [renyiHopping_eq_hopping]
    exact (sq_nonneg _).trans ((gap n).2.2.2.2 _ _)
  obtain ⟨_,hconv,hpow⟩ := cellTail_subsequence hv hnC
    (fun n => cellAverage_summable _) hpoint hβ hbounds
  exact ⟨hconv,c,B,hc,hB,hpow⟩

end Renyi2
