import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-! The product norm estimate in (S27). On a Hermitian contraction each
factor is the complex functional calculus of `cosh(sx) + i sinh(sx)`. -/

open scoped Matrix Matrix.Norms.L2Operator

namespace FermionDephasing.Proofs
noncomputable section

/-- Spectral multiplier of a single transformed replica probe. -/
def entropyMomentSymbol (s : ℝ) (x : ℂ) : ℂ :=
  ⟨Real.cosh (s * x.re), Real.sinh (s * x.re)⟩

private theorem norm_entropyMomentSymbol_le (s : ℝ) (x : ℂ) (hx : ‖x‖ ≤ 1) :
    ‖entropyMomentSymbol s x‖ ≤ Real.exp (s ^ 2) := by
  have hcosh : ‖entropyMomentSymbol s x‖ ^ 2 = Real.cosh (2 * (s * x.re)) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Real.cosh_two_mul]
    simp [entropyMomentSymbol, sq]
  have hre := abs_le.mp ((Complex.abs_re_le_norm x).trans hx)
  have hx2 : x.re ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hre.2) (show 0 ≤ 1 + x.re by linarith)]
  have hsq : (2 * (s * x.re)) ^ 2 / 2 ≤ s ^ 2 + s ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hx2)]
  have h := (Real.cosh_le_exp_half_sq (2 * (s * x.re))).trans (Real.exp_le_exp.mpr hsq)
  rw [← hcosh, Real.exp_add] at h
  nlinarith [norm_nonneg (entropyMomentSymbol s x), (Real.exp_pos (s ^ 2)).le]

/-- The norm of an ordered product of the factors in (S27) is bounded by
`exp (n*s²)`. For a Hermitian contraction, the function defining the factor
uses the real spectrum. -/
theorem entropy_moment_product_norm {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (s : ℝ) (L : List (Matrix n n ℂ)) (hL : ∀ A ∈ L, ‖A‖ ≤ 1) :
    ‖(L.map (fun A => cfc (entropyMomentSymbol s) A)).prod‖ ≤
      Real.exp ((L.length : ℝ) * s ^ 2) := by
  induction L with
  | nil => simp
  | cons A L ih =>
    have h := norm_cfc_le (a := A) (f := entropyMomentSymbol s) (Real.exp_pos (s ^ 2)).le
      (fun x hx => norm_entropyMomentSymbol_le s x ((spectrum.norm_le_norm_of_mem hx).trans (hL A (by simp))))
    have ht := ih (fun B hB => hL B (List.mem_cons_of_mem _ hB))
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ _ := norm_mul_le _ _
      _ ≤ Real.exp (s^2) * Real.exp ((L.length : ℝ) * s^2) :=
        mul_le_mul h ht (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

end
end FermionDephasing.Proofs
