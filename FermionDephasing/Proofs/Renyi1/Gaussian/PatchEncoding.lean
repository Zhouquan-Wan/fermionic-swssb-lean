import FermionDephasing.Proofs.Renyi1.Gaussian.PatchNoise
import FermionDephasing.Proofs.Renyi1.Bounds.ProbeBounds

/-! Copy the overlapping patch labels into separate finite registers without
changing the root fidelity or the Rényi-1 correlator. -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace FermionDephasing.Proofs
variable {n t : Type*} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]

/-- Occupation-basis isometry onto the subspace with the correct classical tags. -/
def tagEmbedding (tag : n → t) : Matrix (n × t) n ℂ :=
  fun p x => if p = (x, tag x) then 1 else 0

omit [Fintype n] [Fintype t] in
private theorem tagEmbedding_apply (tag : n → t) (x y : n) (u : t) :
    tagEmbedding tag (x,u) y = if x = y then (if u = tag x then 1 else 0) else 0 := by
  by_cases h : x=y <;> simp [tagEmbedding, h]

theorem tagEmbedding_isometry (tag : n → t) : (tagEmbedding tag)ᴴ * tagEmbedding tag = 1 := by
  ext x y
  simp only [mul_apply, Fintype.sum_prod_type, conjTranspose_apply]
  simp [tagEmbedding_apply, apply_ite star, mul_ite, one_apply, eq_comm]

omit [Fintype t] in
theorem taggedState_apply (tag : n → t) (ρ : Matrix n n ℂ) (x y : n) (u v : t) :
    (tagEmbedding tag * ρ * (tagEmbedding tag)ᴴ) (x,u) (y,v) =
      if u = tag x ∧ v = tag y then ρ x y else 0 := by
  by_cases hu : u = tag x <;> by_cases hv : v = tag y <;>
    simp [mul_apply, conjTranspose_apply, tagEmbedding_apply, apply_ite star, ite_mul, mul_ite, hu, hv]

/-- Applying a phase channel to copied tags realizes exactly the original
channel on the encoded subspace, for arbitrary overlapping label maps. -/
theorem phaseChannel_tags {k : Type*} [Fintype k] (tag : n → t) (q : t → k → ℝ)
    («Σ» : Matrix k k ℝ) (ρ : Matrix n n ℂ) :
    phaseChannel (fun p : n × t => q p.2) «Σ» (tagEmbedding tag * ρ * (tagEmbedding tag)ᴴ) =
      tagEmbedding tag * phaseChannel (q ∘ tag) «Σ» ρ * (tagEmbedding tag)ᴴ := by
  ext ⟨x,u⟩ ⟨y,v⟩
  rw [taggedState_apply]
  change _ * (tagEmbedding tag * ρ * (tagEmbedding tag)ᴴ) (x,u) (y,v) = _
  rw [taggedState_apply]
  split
  · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
    rfl
  · simp

/-- A reversible controlled relabelling can act independently on all tags. -/
def dressedOperator (action : n → t ≃ t) (A : Matrix n n ℂ) : Matrix (n × t) (n × t) ℂ :=
  fun p r => if action p.1 p.2 = action r.1 r.2 then A p.1 r.1 else 0

theorem dressed_intertwines (origin : t) (tag : n → t) (action : n → t ≃ t)
    (hact : ∀ x, action x (tag x) = origin) (A : Matrix n n ℂ) :
    dressedOperator action A * tagEmbedding tag = tagEmbedding tag * A := by
  ext ⟨x,u⟩ y
  have hi : action x u = origin ↔ u = tag x := by rw [← hact x, (action x).injective.eq_iff]
  have hl : (dressedOperator action A * tagEmbedding tag) (x,u) y =
      dressedOperator action A (x,u) (y,tag y) := by
    simp [mul_apply, tagEmbedding, mul_ite, Finset.sum_ite_eq']
  rw [hl, mul_apply]
  simp [dressedOperator, tagEmbedding_apply, hact, hi, ite_mul, Finset.sum_ite_eq]

/-- Encoding leaves the root fidelity and the Rényi-1 trace unchanged. For
a family of probes this applies to their two-endpoint transitions. -/
theorem encodedTransition {m : Type*} [Fintype m] [DecidableEq m]
    (E : Matrix m n ℂ) (hE : Eᴴ * E = 1) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (A : Matrix n n ℂ) (T : Matrix m m ℂ) (hT : T * E = E * A) :
    let D := CFC.sqrt ρ
    let D' := CFC.sqrt (E * ρ * Eᴴ)
    rectangularTraceNorm (D' * T * D') = rectangularTraceNorm (D * A * D) ∧
      (D' * T * D' * Tᴴ).trace = (D * A * D * Aᴴ).trace := by
  let D := CFC.sqrt ρ
  have hd : D * D = ρ := CFC.sqrt_mul_sqrt_self _ hρ.nonneg
  have hp : (E * D * Eᴴ).PosSemidef := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).mul_mul_conjTranspose_same E
  have hs : CFC.sqrt (E * ρ * Eᴴ) = E * D * Eᴴ := by
    have hsq : E * ρ * Eᴴ = (E * D * Eᴴ) * (E * D * Eᴴ) := by
      calc
        E * ρ * Eᴴ = E * (D * (Eᴴ * E) * D) * Eᴴ := by rw [hE, mul_one, hd]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hsq, CFC.sqrt_mul_self _ hp.nonneg]
  have ht : Eᴴ * T * E = A := by rw [Matrix.mul_assoc, hT, ← Matrix.mul_assoc, hE, one_mul]
  have hpair : CFC.sqrt (E*ρ*Eᴴ) * T * CFC.sqrt (E*ρ*Eᴴ) = E * (D*A*D) * Eᴴ := by
    rw [hs, ← ht]
    simp only [Matrix.mul_assoc]
  constructor
  · rw [hpair, rectangularTraceNorm_isometry_sandwich _ _ _ hE hE]
  · rw [hpair, Matrix.mul_assoc _ Eᴴ Tᴴ,
      ← conjTranspose_mul, hT, conjTranspose_mul, ← Matrix.mul_assoc _ Aᴴ Eᴴ, trace_mul_comm _ Eᴴ]
    simp only [← Matrix.mul_assoc, hE, one_mul]
    rfl

end FermionDephasing.Proofs
