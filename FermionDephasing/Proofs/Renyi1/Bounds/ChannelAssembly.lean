import FermionDephasing.Proofs.Renyi1.Bounds.ProbeBounds

/-! Combining local matrix-unit expansions with finite-volume row bounds. -/

open Matrix
open scoped MatrixOrder ComplexOrder Matrix
noncomputable section
namespace FermionDephasing.Proofs.Renyi1

variable {n a b ι : Type*} [Fintype n] [DecidableEq n] [Fintype a] [Fintype b]

/-- Finite weighted decompositions of the anchor and target produce the sum
of elementary channel fidelities. The coefficients need only have modulus at
most one. -/
theorem channelFidelity_le_sum (ρ : Matrix n n ℂ) (B O : Matrix n n ℂ)
    (A : a → Matrix n n ℂ) (J : b → Matrix n n ℂ) (z : a → ℂ) (w : b → ℂ)
    (hB : B = ∑ k, z k • A k) (hO : O = ∑ l, w l • J l)
    (hz : ∀ k, ‖z k‖ ≤ 1) (hw : ∀ l, ‖w l‖ ≤ 1) :
    let D := CFC.sqrt ρ
    rectangularTraceNorm (D * (Bᴴ * O) * D) ≤
      ∑ p : a × b, rectangularTraceNorm (D * ((A p.1)ᴴ * J p.2) * D) := by
  classical
  let D := CFC.sqrt ρ
  let T := fun p : a × b => D * ((A p.1)ᴴ * J p.2) * D
  let weight := fun p : a × b => star (z p.1) * w p.2
  have h : D * (Bᴴ * O) * D = ∑ p, weight p • T p := by
    rw [hB, hO, Fintype.sum_prod_type]
    simp only [conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, weight, T]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Finset.smul_sum, smul_smul, mul_comm (w k)]
  dsimp only
  rw [h]
  apply (rectangularTraceNorm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro p _
  rw [rectangularTraceNorm_smul]
  apply mul_le_of_le_one_left (rectangularTraceNorm_nonneg _)
  simpa [weight] using mul_le_mul (hz p.1) (hw p.2) (norm_nonneg _) zero_le_one

/-- Finite Minkowski combines the fourth-power bounds for all channels
on the same complete row; the constant gains the fourth power of the number
of channels. -/
theorem rowFourth_of_channels {γ : Type*} [Fintype γ]
    (s : Finset ι) (f : ι → ℝ) (b : γ → ι → ℝ)
    (hf : ∀ j ∈ s, 0 ≤ f j) (hb : ∀ u j, 0 ≤ b u j)
    (htri : ∀ j ∈ s, f j ≤ ∑ u, b u j) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ u, ∑ j ∈ s, b u j ^ 4 ≤ C) :
    ∑ j ∈ s, f j ^ 4 ≤ (Fintype.card γ : ℝ)^4 * C := by
  have hle : _root_.Renyi1.rowL4 s f ≤ (Fintype.card γ : ℝ) * C^(1/4 : ℝ) := calc
    _ ≤ _ := _root_.Renyi1.rowL4_mono hf htri
    _ ≤ ∑ u, _root_.Renyi1.rowL4 s (b u) :=
      _root_.Renyi1.rowL4_sum_le s Finset.univ b fun u _ j _ => hb u j
    _ ≤ ∑ _u : γ, C^(1/4 : ℝ) := Finset.sum_le_sum fun u _ =>
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) (hrow u) (by norm_num)
    _ = _ := by simp
  have hc : (C^(1/4 : ℝ))^4 = C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC]
    norm_num
  simpa only [_root_.Renyi1.rowL4_fourth, mul_pow, hc] using
    pow_le_pow_left₀ (_root_.Renyi1.rowL4_nonneg s f) hle 4

end FermionDephasing.Proofs.Renyi1
