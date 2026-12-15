import FermionDephasing.Proofs.Renyi1.Entropy.EntropyGaussian
import FermionDephasing.Proofs.Renyi1.Entropy.ReplicaMean
import FermionDephasing.Proofs.Renyi1.Entropy.EntropyVariational
import QICLean.Analysis.LiebTraceExponential

/-! An entropy bound for doubled observables centered at the Schmidt-dephased state. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Matrix
namespace FermionDephasing.Proofs
noncomputable section

private theorem optimize_gaussian {x S m : ℝ} (hS : 0 ≤ S) (hm : 0 < m)
    (h : ∀ s : ℝ, 0 < s → s*x ≤ S + m*s^2) :
    x ≤ 2 * Real.sqrt (m*S) := by
  by_contra! hx
  have hxpos : 0 < x := lt_of_le_of_lt (by positivity) hx
  have h' := h (x/(2*m)) (div_pos hxpos (by positivity))
  have hsq : x^2 ≤ 4*m*S := by
    field_simp at h'
    nlinarith only [h', hm]
  nlinarith only [hsq, Real.sq_sqrt (mul_nonneg hm.le hS),
    sq_lt_sq' (by linarith [Real.sqrt_nonneg (m*S)]) hx]

/-- Variational estimate for a centered observable. The two exponential traces
have product at most the square of their arithmetic mean. Measuring the
reference state against itself bounds the negative-exponent trace from below. -/
private theorem centered_variational {a : Type*} [Fintype a] [DecidableEq a] [Nonempty a]
    {ω η Y : Matrix a a ℂ} (hω : ω.PosSemidef) (hωt : ω.trace = 1)
    (hη : η.PosSemidef) (hηt : η.trace = 1) (hsupp : ∀ x, η *ᵥ x = 0 → ω *ᵥ x = 0)
    (hY : Y.IsHermitian) (s c : ℝ)
    (hm : (η * (NormedSpace.exp (s • Y) + NormedSpace.exp ((-s) • Y))).trace.re ≤ 2 * Real.exp c) :
    s*((ω*Y).trace.re - (η*Y).trace.re) ≤ quantumRelativeEntropy ω η + 2*c := by
  let Z (t : ℝ) := (η * NormedSpace.exp (t • Y)).trace.re
  have ht (t : ℝ) : (t • Y).IsHermitian := hY.smul (IsSelfAdjoint.all t)
  have hηne : η ≠ 0 := fun h => by simp [h] at hηt
  have hz (t : ℝ) : 0 < Z t := by
    have h := (ht t).posDef_exp.trace_mul_pos_of_posSemidef_of_ne_zero hη hηne
    rw [Matrix.trace_mul_comm] at h
    exact (Complex.lt_def.mp h).1
  have hsum : Z s + Z (-s) ≤ 2 * Real.exp c := by
    simpa only [Matrix.mul_add, Matrix.trace_add, Complex.add_re] using hm
  have hprod : Z s * Z (-s) ≤ Real.exp (c+c) := by
    rw [Real.exp_add]
    have hsquare := sq_le_sq₀ (add_nonneg (hz s).le (hz (-s)).le) (by positivity) |>.2 hsum
    nlinarith only [hsquare, sq_nonneg (Z s - Z (-s))]
  have hlog := Real.log_le_log (mul_pos (hz s) (hz (-s))) hprod
  rw [Real.log_mul (hz s).ne' (hz (-s)).ne', Real.log_exp] at hlog
  have hp := trace_entropy_variational hω hωt hη hηt hsupp (ht s)
  have hn := trace_entropy_variational hη hηt hη hηt (fun _ h => h) (ht (-s))
  have hzero : quantumRelativeEntropy η η = 0 := by simp [quantumRelativeEntropy]
  rw [hzero, zero_add] at hn
  simp only [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hp hn
  change s * (ω*Y).trace.re ≤ quantumRelativeEntropy ω η + Real.log (Z s) at hp
  change -s * (η*Y).trace.re ≤ Real.log (Z (-s)) at hn
  linarith only [hp, hn, hlog]

/-- The expectation of a doubled Clifford row in a Schmidt purification.
The reference-state mean gives the constant term, including at entropy zero. -/
theorem schmidt_replica_bound {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (ht : σ.trace = 1) (L : List (Matrix n n ℂ))
    (hh : ∀ H ∈ L, H.IsHermitian) (hn : ∀ H ∈ L, ‖H‖ ≤ 1)
    (ha : L.Pairwise fun A B => B * A = -(A * B)) :
    let v := schmidtAmplitude hσ
    let Y := (L.map doubledProbe).sum
    (star v ⬝ᵥ Y *ᵥ v).re ≤ 1 + 2 * Real.sqrt (2*(L.length : ℝ)*vonNeumannEntropy σ hσ.isHermitian) := by
  rcases L with _ | ⟨H, T⟩
  · simp
  let L := H :: T
  let Y := (L.map doubledProbe).sum
  let v := schmidtAmplitude hσ
  let p := fun i => Complex.normSq (v i)
  let ω := vecMulVec v (star v)
  let η := diagonal fun i => (p i : ℂ)
  have hp : ∑ i, p i = 1 := schmidtAmplitude_normalized hσ ht
  have hω : ω.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hη : η.PosSemidef := PosSemidef.diagonal (fun i => by simpa [p] using Complex.normSq_nonneg (v i))
  have hηt : η.trace = 1 := by simpa only [η, Matrix.trace_diagonal, Complex.ofReal_sum,
    Complex.ofReal_one] using congrArg Complex.ofReal hp
  have hωt : ω.trace = 1 := by
    have hdiag (i : n × n) : v i * (starRingEnd ℂ) (v i) = (p i : ℂ) := by
      rw [show (p i : ℂ) = (starRingEnd ℂ) (v i) * v i from Complex.normSq_eq_conj_mul_self]
      exact mul_comm _ _
    simpa [ω, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, hdiag] using congrArg Complex.ofReal hp
  have hpair : (ω * Y).trace = star v ⬝ᵥ Y *ᵥ v := by
    rw [Matrix.trace_mul_comm, show ω = vecMulVec v (star v) from rfl,
      Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  have herm_sum (l : List (Matrix n n ℂ)) (h : ∀ A ∈ l, A.IsHermitian) :
      (l.map doubledProbe).sum.IsHermitian := by
    induction l with
    | nil => simp
    | cons X l ih =>
      exact (doubledProbe_hermitian (h X (by simp))).add (ih fun A hA => h A (by simp [hA]))
  have hmean : (η*Y).trace.re ≤ 1 := schmidt_replica_mean_le_one hσ ht L hh hn ha
  have hS := vonNeumannEntropy_nonneg_of_posSemidef_trace_one hσ ht
  have hopt : (ω*Y).trace.re - (η*Y).trace.re ≤ 2 * Real.sqrt
      ((2*(L.length : ℝ))*vonNeumannEntropy σ hσ.isHermitian) := by
    apply optimize_gaussian hS (by simp only [L, List.length_cons, Nat.cast_add, Nat.cast_one]; positivity)
    intro s _hs
    have hmoment := entropy_gaussian_cosh_trace_bound s L hh hn ha p (fun i => Complex.normSq_nonneg _) hp
    have hv := centered_variational hω hωt hη hηt (pure_dephasing_support v) (herm_sum L hh) s
      ((L.length : ℝ)*s^2) hmoment
    have hrel : quantumRelativeEntropy ω η = vonNeumannEntropy σ hσ.isHermitian := schmidt_relativeEntropy hσ ht
    rw [hrel] at hv
    linarith only [hv]
  change (star v ⬝ᵥ Y *ᵥ v).re ≤ _
  rw [← hpair]
  linarith only [hmean, hopt]

end
end FermionDephasing.Proofs
