module

public import FermionDephasing.Proofs.Renyi2.MatrixTail
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Order

/-! Recovering the support projector from a positive matrix with a
volume-independent occupied-space gap, by a fixed-degree polynomial. -/

@[expose] public section
noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Renyi2
variable {ι : Type*} [Fintype ι]

theorem hsNorm_neg (A : SiteMatrix ι) : hsNorm (-A) = hsNorm A := by
  apply le_antisymm <;> apply hsNorm_mono <;> simp

theorem tailNorm_sub_le (dist : ι → ι → ℕ) (R : ℕ) (A B : SiteMatrix ι) :
    tailNorm dist R (A-B) ≤ tailNorm dist R A + tailNorm dist R B := by
  rw [sub_eq_add_neg]
  apply (tailNorm_add_le _ _ _ _).trans
  apply add_le_add_right
  apply hsNorm_mono
  intro i j
  by_cases e : R < dist i j <;> simp [farPart, e]

omit [Fintype ι] in
theorem InRange.sub {dist : ι → ι → ℕ} {s : ℕ} {A B : SiteMatrix ι}
    (hA : InRange dist s A) (hB : InRange dist s B) : InRange dist s (A-B) :=
  fun i j hij => by simp [hA i j hij, hB i j hij]

omit [Fintype ι] in
theorem InRange.mono {dist : ι → ι → ℕ} {r s : ℕ} {A : SiteMatrix ι}
    (hA : InRange dist r A) (h : r ≤ s) : InRange dist s A :=
  fun i j hij => hA i j (h.trans_lt hij)

variable [DecidableEq ι]

private theorem occupied_polynomial {P X : SiteMatrix ι} (hP : P*P=P)
    (hl : P*X=X) (hr : X*P=X) (m : ℕ) :
    (1-X)^(m+1) = (1-P) + (P-X)^(m+1) := by
  have he : (P-X) * (1-P) = 0 := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, hP, hr, Matrix.mul_one, sub_self]
  have hc : (1-P)*(1-X) = 1-P := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, hl, sub_self, sub_zero, Matrix.mul_one]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ _ (m+1), ih, Matrix.add_mul, hc, pow_succ _ (m+1)]
    congr 1
    have ho : (P-X)^(m+1)*(1-P) = 0 := by
      rw [pow_succ, Matrix.mul_assoc, he, Matrix.mul_zero]
    conv_lhs => rw [show 1-X=(1-P)+(P-X) by abel, Matrix.mul_add, ho, zero_add]

/-- Finite-volume tail estimate for occupied spectrum with upper edge one.
The polynomial has degree `m+1`. The coefficient of the bare tail decays
exponentially when `K*q < 1`. -/
theorem gapped_tail_finite [Nonempty ι] {dist : ι → ι → ℕ} (self : ∀ i, dist i i = 0)
    (tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {s r : ℕ} {K q : ℝ} (cut : SpatialCutoff dist s r K) (hK : 1 ≤ K)
    {P X : SiteMatrix ι} (hP : P*P=P) (hl : P*X=X) (hr : X*P=X)
    (hX : ‖X‖ ≤ 1) (hcomp : ‖1-X‖ ≤ 1) (hq : ‖P-X‖ ≤ q) (m : ℕ) :
    tailNorm dist ((m+1)*r) P ≤
      ((m+1 : ℕ)*(1+K)^m + (m+1 : ℕ)*(K*q)^m) * tailNorm dist s X +
      (m+1 : ℕ)*(K*q)^m * tailNorm dist s P := by
  let E := P-X
  have hq₀ : 0 ≤ q := (norm_nonneg _).trans hq
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have h1 : InRange dist r (1 : SiteMatrix ι) := (InRange.one self).mono (Nat.zero_le _)
  have h2 : InRange dist ((m+1)*r) (1 : SiteMatrix ι) := (InRange.one self).mono (Nat.zero_le _)
  have ha := (h1.sub (cut.range_cut X)).pow self tri (m+1)
  have hd : ‖1-cut.cut X‖ ≤ 1+K :=
    (norm_sub_le _ _).trans (add_le_add (by simp) ((cut.norm_cut _).trans <| by
      simpa using mul_le_mul_of_nonneg_left hX hK₀))
  have he : (1-X)-(1-cut.cut X) = -(X-cut.cut X) := by abel
  have hp : tailNorm dist ((m+1)*r) (1-(1-X)^(m+1)) ≤
      (m+1 : ℕ)*(1+K)^m*tailNorm dist s X := by
    apply (tailNorm_approx _ (h2.sub ha)).trans
    rw [show (1-(1-X)^(m+1))-(1-(1-cut.cut X)^(m+1)) =
      -((1-X)^(m+1)-(1-cut.cut X)^(m+1)) by abel, hsNorm_neg]
    apply (hsNorm_pow_sub (by positivity) (hcomp.trans (by linarith)) hd m).trans
    rw [he, hsNorm_neg]
    gcongr
    exact cut.error_cut X
  have hE : tailNorm dist ((m+1)*r) (E^(m+1)) ≤
      (m+1 : ℕ)*(K*q)^m*(tailNorm dist s P + tailNorm dist s X) := by
    apply (tailNorm_approx _ ((cut.range_cut E).pow self tri (m+1))).trans
    have hEq : ‖E‖ ≤ K*q := hq.trans (le_mul_of_one_le_left hq₀ hK)
    have hEq' := (cut.norm_cut E).trans (mul_le_mul_of_nonneg_left hq hK₀)
    exact (hsNorm_pow_sub (by positivity) hEq hEq' m).trans
      (mul_le_mul_of_nonneg_left ((cut.error_cut E).trans (tailNorm_sub_le _ _ _ _)) (by positivity))
  have hid : P = (1-(1-X)^(m+1)) + E^(m+1) := by
    rw [occupied_polynomial hP hl hr]; dsimp [E]; abel
  calc
    _ = tailNorm dist ((m+1)*r) ((1-(1-X)^(m+1)) + E^(m+1)) := congrArg _ hid
    _ ≤ _ := (tailNorm_add_le _ _ _ _).trans (add_le_add hp hE)
    _ = _ := by ring

/-- The operator-norm inputs to the polynomial estimate follow from the
Loewner gap on the occupied subspace. -/
theorem gap_contraction {P X : SiteMatrix ι} {a : ℝ} (ha : a ≤ 1)
    (hp : P ≤ 1) (hx₀ : 0 ≤ X) (hx : X ≤ P) (hlo : a • P ≤ X) :
    ‖X‖ ≤ 1 ∧ ‖1-X‖ ≤ 1 ∧ ‖P-X‖ ≤ 1-a := by
  have hx1 := hx.trans hp
  refine ⟨(CStarAlgebra.norm_le_one_iff_of_nonneg _ hx₀).mpr hx1,
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.mpr hx1)).mpr (sub_le_self _ hx₀), ?_⟩
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (sub_nonneg.mpr ha) (sub_nonneg.mpr hx)).mpr
  rw [Algebra.algebraMap_eq_smul_one]
  calc
    _ ≤ P - a • P := sub_le_sub_left hlo _
    _ = (1-a) • P := by rw [sub_smul, one_smul]
    _ ≤ _ := smul_le_smul_of_nonneg_left hp (sub_nonneg.mpr ha)

/-- Rescale a positive occupied-space comparison to an operator-norm contraction. -/
theorem SlaterBounds.rescaled_gap {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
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

end Renyi2
