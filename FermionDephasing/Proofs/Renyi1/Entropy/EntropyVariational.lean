import QICLean.Entropy.EffectRelativeEntropy

/-! Measuring a self-adjoint observable in its eigenbasis and using a tilted
classical distribution gives a variational bound in terms of relative entropy.
The reference distribution must be positive wherever the input is positive. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
open Matrix

namespace FermionDephasing.Proofs
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

private def copyBasis (n : Type*) [DecidableEq n] : Matrix (n × n) n ℂ :=
  fun ij k => if ij.1 = k ∧ ij.2 = k then 1 else 0

private theorem copyBasis_isometry : (copyBasis n)ᴴ * copyBasis n = 1 := by
  classical
  ext i j
  by_cases hij : i = j <;> simp [copyBasis, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_and, hij, apply_ite star, mul_ite]
  tauto

private theorem copyBasis_conjugate (X : Matrix n n ℂ) (i j k l : n) :
    (copyBasis n * X * (copyBasis n)ᴴ) (i,j) (k,l) = if j = i ∧ l = k then X i k else 0 := by
  classical
  by_cases h : j = i <;> by_cases h' : l = k <;>
    simp [copyBasis, Matrix.mul_apply, Matrix.conjTranspose_apply, ite_and,
      apply_ite star, ite_mul, mul_ite, *]

private theorem trace_copyBasis_conjugate (X : Matrix n n ℂ) :
    partialTraceRight (copyBasis n * X * (copyBasis n)ᴴ) = diagonal fun i => X i i := by
  ext i j
  by_cases h : i = j <;> simp [partialTraceRight_apply, copyBasis_conjugate, h, ite_and]

private theorem dephasing_relativeEntropy_le [Nonempty n] {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : ∀ x, σ *ᵥ x = 0 → ρ *ᵥ x = 0) :
    quantumRelativeEntropy (diagonal fun i => ρ i i) (diagonal fun i => σ i i) ≤
      quantumRelativeEntropy ρ σ := by
  let V := copyBasis n
  have hV : Vᴴ * V = 1 := copyBasis_isometry
  have hs : ∀ x, (V * σ * Vᴴ) *ᵥ x = 0 → (V * ρ * Vᴴ) *ᵥ x = 0 := by
    intro x hx
    have hh := congrArg (Vᴴ *ᵥ ·) hx
    have hker : σ *ᵥ (Vᴴ *ᵥ x) = 0 := by
      simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hV] using hh
    simp [← Matrix.mulVec_mulVec, hsupp _ hker]
  have h := quantumRelativeEntropy_partialTraceRight_le_general_support
    (hρ.mul_mul_conjTranspose_same V) (hσ.mul_mul_conjTranspose_same V) hs
  rwa [quantumRelativeEntropy_conj_isometry hρ.isHermitian hσ.isHermitian V hV,
    show V = copyBasis n from rfl, trace_copyBasis_conjugate, trace_copyBasis_conjugate] at h

private theorem diagonal_relativeEntropy (p q : n → ℝ) :
    quantumRelativeEntropy (diagonal fun i => (p i : ℂ)) (diagonal fun i => (q i : ℂ)) =
      ∑ i, p i * (Real.log (p i) - Real.log (q i)) := by
  rw [quantumRelativeEntropy, CFC.log, CFC.log,
    cfc_diagonal p Real.log ((Set.finite_range p).continuousOn _),
    cfc_diagonal q Real.log ((Set.finite_range q).continuousOn _),
    diagonal_sub, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  simp

omit [DecidableEq n] in
private theorem entropy_variational_classical (p q f : n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1)
    (hsupp : ∀ i, q i = 0 → p i = 0) :
    ∑ i, p i * f i ≤ ∑ i, p i * (Real.log (p i) - Real.log (q i)) +
      Real.log (∑ i, q i * Real.exp (f i)) := by
  let Z := ∑ i, q i * Real.exp (f i)
  have hZ : 0 < Z := by
    have hpos : ∃ i, 0 < q i := by
      by_contra! hnone
      have hz : ∑ i, q i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hnone i) (hq i)
      linarith
    obtain ⟨i, hiq⟩ := hpos
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hq i) (Real.exp_pos _).le)
      ⟨i, Finset.mem_univ _, mul_pos hiq (Real.exp_pos _)⟩
  let w := fun i => q i * Real.exp (f i) / Z
  have hw : ∑ i, w i = 1 := by
    change (∑ i, _ / Z) = 1
    rw [← Finset.sum_div, div_self hZ.ne']
  have hline (i : n) : p i * (f i - Real.log Z - (Real.log (p i) - Real.log (q i)))
      ≤ w i - p i := by
    by_cases hi : p i = 0
    · simp only [hi, zero_mul, sub_zero]
      exact div_nonneg (mul_nonneg (hq _) (Real.exp_pos _).le) hZ.le
    have hpi := lt_of_le_of_ne (hp i) (Ne.symm hi)
    have hqi := lt_of_le_of_ne (hq i) (fun h => hi (hsupp i h.symm))
    have hwi : 0 < w i := div_pos (mul_pos hqi (Real.exp_pos _)) hZ
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hwi hpi)) hpi.le
    rw [Real.log_div hwi.ne' hi,
      show Real.log (w i) = Real.log (q i) + f i - Real.log Z by
        rw [show w i = q i * Real.exp (f i) / Z from rfl,
          Real.log_div (mul_pos hqi (Real.exp_pos _)).ne' hZ.ne',
          Real.log_mul hqi.ne' (Real.exp_pos _).ne', Real.log_exp],
      show p i * (w i / p i - 1) = w i - p i by field_simp] at h
    linarith only [h]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hline i)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, hw, one_mul, sub_self] at hs
  change _ ≤ _ + Real.log Z
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith only [hs]

/-- The finite-dimensional variational estimate in the eigenbasis of the
measured observable, with eigenvalues `f`. -/
theorem measurement_entropy_variational [Nonempty n] {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hsupp : ∀ x, σ *ᵥ x = 0 → ρ *ᵥ x = 0) (f : n → ℝ) :
    ∑ i, (ρ i i).re * f i ≤ quantumRelativeEntropy ρ σ +
      Real.log (∑ i, (σ i i).re * Real.exp (f i)) := by
  have trace_re {A : Matrix n n ℂ} (hA : A.trace = 1) : ∑ i, (A i i).re = 1 := by
    simpa [Matrix.trace, Matrix.diag] using congrArg Complex.re hA
  have hs (i : n) : (σ i i).re = 0 → (ρ i i).re = 0 := by
    intro hi
    let x : n → ℂ := Pi.single i 1
    have diag (A : Matrix n n ℂ) : star x ⬝ᵥ (A *ᵥ x) = A i i := by
      simp [x]
    have hz : σ i i = 0 := (hσ.isHermitian.coe_re_apply_self i).symm.trans
      (show ((σ i i).re : ℂ) = 0 by exact_mod_cast hi)
    have hker := hsupp x (hσ.dotProduct_mulVec_zero_iff.mp ((diag σ).trans hz))
    simpa [x, Matrix.mulVec_single_one] using congrArg (fun v => (v i).re) hker
  have h := entropy_variational_classical (fun i => (ρ i i).re) (fun i => (σ i i).re) f
    (fun i => (Complex.nonneg_iff.mp (hρ.diag_nonneg (i := i))).1)
    (fun i => (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := i))).1) (trace_re hρ1) (trace_re hσ1) hs
  refine h.trans (add_le_add_left ?_ _)
  rw [← diagonal_relativeEntropy]
  have hreal {X : Matrix n n ℂ} (hX : X.IsHermitian) (i : n) : ((X i i).re : ℂ) = X i i :=
    hX.coe_re_apply_self i
  simpa only [hreal hρ.isHermitian, hreal hσ.isHermitian] using
    dephasing_relativeEntropy_le hρ hσ hsupp

/-- The entropic variational upper bound for the expectation of an arbitrary
Hermitian observable, including singular comparison states. -/
theorem trace_entropy_variational [Nonempty n] {ρ σ H : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hsupp : ∀ x, σ *ᵥ x = 0 → ρ *ᵥ x = 0) (hH : H.IsHermitian) :
    (ρ * H).trace.re ≤ quantumRelativeEntropy ρ σ + Real.log ((σ * NormedSpace.exp H).trace.re) := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let rot := fun (X : Matrix n n ℂ) => Uᴴ * X * U
  have hrot (X : Matrix n n ℂ) : rot X = Uᴴ * X * Uᴴᴴ := by simp [rot]
  have hps {X : Matrix n n ℂ} (hX : X.PosSemidef) : (rot X).PosSemidef :=
    hX.conjTranspose_mul_mul_same U
  have ht (X : Matrix n n ℂ) : (rot X).trace = X.trace := by
    simp only [rot, Matrix.trace_mul_cycle Uᴴ X U, hU, Matrix.one_mul]
  have hs : ∀ x, (rot σ) *ᵥ x = 0 → (rot ρ) *ᵥ x = 0 := by
    intro x hx
    have h := congrArg (U *ᵥ ·) hx
    have hzero : σ *ᵥ (U *ᵥ x) = 0 := by simpa [rot, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU] using h
    simp [rot, ← Matrix.mulVec_mulVec, hsupp _ hzero]
  have hd := measurement_entropy_variational (hps hρ) ((ht _).trans hρ1) (hps hσ)
    ((ht _).trans hσ1) hs hH.eigenvalues
  have hde : quantumRelativeEntropy (rot ρ) (rot σ) = quantumRelativeEntropy ρ σ := by
    rw [hrot ρ, hrot σ, quantumRelativeEntropy_conj_isometry hρ.isHermitian hσ.isHermitian Uᴴ
      (by simpa using hU)]
  rw [hde] at hd
  have hp (X : Matrix n n ℂ) (f : n → ℝ) :
      (X * (U * diagonal (fun i => (f i : ℂ)) * Uᴴ)).trace.re =
        ∑ i, (rot X i i).re * f i := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [rot, ← Matrix.mul_assoc, Matrix.trace, Matrix.diag, Matrix.mul_diagonal,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hleft : (ρ * H).trace.re = ∑ i, (rot ρ i i).re * hH.eigenvalues i :=
    (congrArg (fun T : Matrix n n ℂ => (ρ * T).trace.re) hH.spectral_form).trans (hp ρ _)
  have he : NormedSpace.exp H = U * diagonal (fun i => (Real.exp (hH.eigenvalues i) : ℂ)) * Uᴴ := by
    rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint, hH.cfc_eq]
    exact hH.cfc_form Real.exp
  have hright := (congrArg (fun T : Matrix n n ℂ => (σ * T).trace.re) he).trans
    (hp σ (fun i => Real.exp (hH.eigenvalues i)))
  rwa [hleft, hright]

end
end FermionDephasing.Proofs
