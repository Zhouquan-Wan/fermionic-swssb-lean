import QICLean.Analysis.Entropy
import QICLean.Analysis.CfcConjugation

/-! Relative entropy of the canonical purification with respect to its
Schmidt-dephased state. The support inclusion holds even when some
Schmidt weights vanish. -/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open Matrix

namespace FermionDephasing.Proofs
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Dephasing a pure vector in a chosen basis preserves its diagonal
weights. Its kernel is contained in the kernel of the pure density. -/
theorem pure_dephasing_support (v x : n → ℂ)
    (hx : (diagonal fun i => (Complex.normSq (v i) : ℂ)).mulVec x = 0) :
    (vecMulVec v (star v)).mulVec x = 0 := by
  have hz (i : n) : (starRingEnd ℂ) (v i) * x i = 0 := by
    have hi := congrFun hx i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hi
    rcases mul_eq_zero.mp hi with h | h
    · have hv : v i = 0 := Complex.normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp h)
      simp [hv]
    · simp [h]
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, hz]

/-- In a Schmidt basis, dropping the off-diagonal coherences of a pure state
costs exactly the Shannon entropy of its diagonal weights. -/
theorem pure_relativeEntropy_dephasing (v : n → ℂ) (hn : ∑ i, Complex.normSq (v i) = 1) :
    quantumRelativeEntropy (vecMulVec v (star v))
      (diagonal fun i => (Complex.normSq (v i) : ℂ)) =
        ∑ i, Real.negMulLog (Complex.normSq (v i)) := by
  have hdiag (i : n) : v i * (starRingEnd ℂ) (v i) = (Complex.normSq (v i) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp [mul_comm]
  have ht : (vecMulVec v (star v)).trace = 1 := by
    simpa [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, hdiag] using
      congrArg Complex.ofReal hn
  have hpsd := Matrix.posSemidef_vecMulVec_self_star v
  rw [quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log hpsd.isHermitian,
    vonNeumannEntropy_eq_zero_of_rank_le_one hpsd ht (Matrix.rank_vecMulVec_le _ _),
    CFC.log, cfc_diagonal (fun i => Complex.normSq (v i)) Real.log
      ((Set.finite_range _).continuousOn _)]
  simp only [neg_zero, zero_sub, Matrix.trace, Matrix.diag, Matrix.mul_diagonal,
    Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, hdiag, ← Complex.ofReal_mul, Complex.re_sum,
    Complex.ofReal_re, ← Finset.sum_neg_distrib, Real.negMulLog_def, neg_mul]

/-- The canonical purification written in its Schmidt eigenbasis. -/
def schmidtAmplitude {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (a : n × n) : ℂ :=
  if a.1 = a.2 then (Real.sqrt (hσ.isHermitian.eigenvalues a.1) : ℂ) else 0

theorem schmidtAmplitude_normSq {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (a : n × n) :
    Complex.normSq (schmidtAmplitude hσ a) =
      if a.1 = a.2 then hσ.isHermitian.eigenvalues a.1 else 0 := by
  by_cases h : a.1 = a.2 <;>
    simp [schmidtAmplitude, h, Complex.normSq_ofReal, Real.mul_self_sqrt (hσ.eigenvalues_nonneg _)]

theorem schmidtAmplitude_normalized {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    ∑ a, Complex.normSq (schmidtAmplitude hσ a) = 1 := by
  simpa [Fintype.sum_prod_type, schmidtAmplitude_normSq] using posSemidef_trace_one_eigenvalues_sum_one hσ htr

/-- For any density matrix, the relative entropy of its Schmidt purification
to the separable state obtained by removing Schmidt coherences is `S(σ)`. -/
theorem schmidt_relativeEntropy {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    let v := schmidtAmplitude hσ
    quantumRelativeEntropy (vecMulVec v (star v)) (diagonal fun a => (Complex.normSq (v a) : ℂ)) =
      vonNeumannEntropy σ hσ.isHermitian := by
  dsimp only
  rw [pure_relativeEntropy_dephasing _ (schmidtAmplitude_normalized hσ htr)]
  simp [schmidtAmplitude_normSq, Fintype.sum_prod_type, apply_ite Real.negMulLog, vonNeumannEntropy]

end
end FermionDephasing.Proofs
