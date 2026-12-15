import FermionDephasing.Proofs.Renyi1.Entropy.ReplicaFidelity
import QICLean.Analysis.JordanBlockPower

/-! Decomposing odd matrix units into Hermitian contractions to bound squared fidelities. -/
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.Proofs
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `J=(H₀+iH₁)/2` with two Hermitian contractions when `J` is an odd matrix unit. -/
def hermitianChannel (a : Bool) (J : Matrix n n ℂ) : Matrix n n ℂ :=
  if a then (-Complex.I) • (J - Jᴴ) else J + Jᴴ

theorem hermitianChannel_self (a : Bool) (J : Matrix n n ℂ) : (hermitianChannel a J).IsHermitian := by
  cases a <;> simp [hermitianChannel, IsHermitian, conjTranspose_smul, smul_sub, add_comm, sub_eq_add_neg]

private theorem adjoint_sq_zero {J : Matrix n n ℂ} (hJ : J*J = 0) : Jᴴ*Jᴴ = 0 := by
  simpa only [conjTranspose_mul, conjTranspose_zero] using congrArg Matrix.conjTranspose hJ

theorem hermitianChannel_square (a : Bool) {J : Matrix n n ℂ} (hJ : J*J = 0) :
    hermitianChannel a J * hermitianChannel a J = Jᴴ*J + J*Jᴴ := by
  cases a <;> simp [hermitianChannel, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hJ, adjoint_sq_zero hJ, add_comm]

theorem hermitianChannel_contraction (a : Bool) {J : Matrix n n ℂ}
    (hJ : J*J = 0) (hcap : Jᴴ*J + J*Jᴴ ≤ 1) : ‖hermitianChannel a J‖ ≤ 1 := by
  let H := hermitianChannel a J
  have hh : Hᴴ = H := (hermitianChannel_self _ _).eq
  have hSq : Hᴴ * H ≤ 1 := by rw [hh, show H*H = _ from hermitianChannel_square a hJ]; exact hcap
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg (Hᴴ*H)
    (posSemidef_conjTranspose_mul_self H).nonneg).2 hSq
  rw [l2_opNorm_conjTranspose_mul_self] at hn
  change ‖H‖ ≤ 1
  nlinarith [norm_nonneg H]

theorem hermitianChannel_anticommute (a b : Bool) {J K : Matrix n n ℂ}
    (h₁ : J*K = -(K*J)) (h₂ : Jᴴ*K = -(K*Jᴴ)) :
    hermitianChannel a J * hermitianChannel b K = -(hermitianChannel b K * hermitianChannel a J) := by
  have h₃ : J*Kᴴ = -(Kᴴ*J) := by
    have h := congrArg Matrix.conjTranspose h₂
    simp only [conjTranspose_mul, conjTranspose_neg, conjTranspose_conjTranspose] at h
    rw [h, neg_neg]
  have h₄ : Jᴴ*Kᴴ = -(Kᴴ*Jᴴ) := by
    have h := congrArg Matrix.conjTranspose h₁
    simp only [conjTranspose_mul, conjTranspose_neg] at h
    rw [h, neg_neg]
  cases a <;> cases b <;> simp only [hermitianChannel, Bool.false_eq_true, if_false, if_true,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, smul_sub, smul_add, h₁, h₂, h₃, h₄] <;> module

private def coeff (a : Bool) : ℂ := if a then Complex.I / 2 else 1 / 2

private theorem decompose (J : Matrix n n ℂ) : J = ∑ a : Bool, coeff a • hermitianChannel a J := by
  have hw : (Complex.I/2)*(-Complex.I) = 1/2 := by
    rw [div_mul_eq_mul_div, mul_neg, Complex.I_mul_I, neg_neg]
  simp only [Fintype.sum_bool, coeff, hermitianChannel, ite_true, Bool.false_eq_true, ite_false,
    smul_smul, hw, smul_add, smul_sub]
  module

/-- The squared fidelity of a pair of matrix units is at most the average of its
four Hermitian-channel squared fidelities; the same four terms work along the row. -/
theorem fidelity_squared_hermitianization (D J K : Matrix n n ℂ) :
    rectangularTraceNorm (D * (Jᴴ*K) * D)^2 ≤
      (∑ p : Bool × Bool, rectangularTraceNorm
        (D * (hermitianChannel p.1 J * hermitianChannel p.2 K) * D)^2) / 4 := by
  let f (p : Bool × Bool) := rectangularTraceNorm
    (D * (hermitianChannel p.1 J * hermitianChannel p.2 K) * D)
  let w (p : Bool × Bool) := star (coeff p.1) * coeff p.2
  have hw (p) : ‖w p‖ = 1/4 := by
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> norm_num [w, coeff, norm_mul, norm_div]
  have he : D * (Jᴴ*K) * D = ∑ p : Bool × Bool, w p •
      (D * (hermitianChannel p.1 J * hermitianChannel p.2 K) * D) := by
    conv_lhs => rw [decompose J, decompose K]
    simp only [conjTranspose_sum, conjTranspose_smul, (hermitianChannel_self _ _).eq,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, w,
      Fintype.sum_prod_type, mul_comm]
    rw [Finset.sum_comm]
    simp only [Finset.smul_sum, smul_smul, mul_comm]
  have h := rectangularTraceNorm_sum_le Finset.univ (fun p : Bool × Bool => w p •
    (D * (hermitianChannel p.1 J * hermitianChannel p.2 K) * D))
  simp only [rectangularTraceNorm_smul, hw, ← Finset.mul_sum, ← he] at h
  change rectangularTraceNorm _ ≤ 1/4 * ∑ p, f p at h
  have hsq := pow_le_pow_left₀ (rectangularTraceNorm_nonneg _) h 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := fun _ : Bool × Bool => (1:ℝ)) (g := f)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool, Nat.reduceMul, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hcs
  change _ ≤ (∑ p, f p ^ 2) / 4
  nlinarith only [hsq, hcs]

end FermionDephasing.Proofs
