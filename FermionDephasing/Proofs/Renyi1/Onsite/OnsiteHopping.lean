import FermionDephasing.Proofs.Renyi1.HoppingBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Explicit one-site row constant obtained from the two binary occupation records. -/

open Renyi1
namespace FermionDephasing.Proofs

/-- The record overlap at dephasing strength `g` is `exp (-g / 2)`. -/
theorem onsiteHoppingFourth {V : ℕ} {g : ℝ} (hg : 0 ≤ g)
    (ψ : Config V → ℂ) (hψ : mass ψ = 1) (i : Fin V) :
    ∑ j ∈ Finset.univ.erase i, F (Real.exp (-g / 2)) ψ i j ^ 4 ≤ Real.exp g / 2 := by
  let t := Real.exp (-g / 2)
  have ht : 0 < t := Real.exp_pos _
  have ht' : t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h := unconditional_fourth ht ht' ψ hψ i
  have ho := occupation_nonneg ψ i
  have ho' := occupation_le_mass ψ i
  rw [hψ] at ho'
  have hp : 0 ≤ occupation ψ i * (1 - occupation ψ i) := mul_nonneg ho (by linarith)
  have hq : occupation ψ i * (1 - occupation ψ i) ≤ 1/4 := by
    nlinarith [sq_nonneg (occupation ψ i - 1/2)]
  have hu : t ^ 2 * ∑ j ∈ Finset.univ.erase i, F t ψ i j ^ 4 ≤ 1/2 := by
    apply h.trans
    calc
      _ ≤ 2 * Real.exp 1 * (1/4 : ℝ)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hq 2) (by positivity)
      _ ≤ _ := by linarith [Real.exp_one_lt_three]
  have he : t ^ 2 * Real.exp g = 1 := by
    dsimp [t]
    rw [sq, ← Real.exp_add, ← Real.exp_add, show -g / 2 + -g / 2 + g = 0 by ring, Real.exp_zero]
  change (∑ j ∈ Finset.univ.erase i, F t ψ i j ^ 4) ≤ _
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
  calc
    _ ≤ 1/2 := hu
    _ = _ := by rw [← mul_div_assoc, he]

end FermionDephasing.Proofs
