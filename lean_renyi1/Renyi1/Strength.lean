import Renyi1.Conditioning

namespace Renyi1

/-- Translation from the record overlap to the dephasing strength in the note. -/
theorem rowConstant_exp (g : ℝ) :
    rowConstant (Real.exp (-g/2)) = (2 * Real.exp 1) ^ (1/4 : ℝ) * Real.exp (g/4) := by
  unfold rowConstant
  have h : Real.exp (-g/2)^2 = Real.exp (-g) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h, Real.exp_neg, div_inv_eq_mul, Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 2
  ring

end Renyi1
