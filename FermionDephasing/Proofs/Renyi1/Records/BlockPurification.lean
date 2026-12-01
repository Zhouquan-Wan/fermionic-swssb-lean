import FermionDephasing.Proofs.Renyi1.Records
import Mathlib.LinearAlgebra.Matrix.Hadamard

/-! Adding a local bath record to a finite-dimensional purification. A fixed
endpoint transition retains one bath dyad; a spectator that conserves its label
splits into the common projected branches used in the proof of (S21). -/

open Matrix
open scoped Matrix ComplexOrder MatrixOrder
noncomputable section
namespace FermionDephasing.Proofs.Renyi1

variable {n a b κ : Type*} [Fintype n] [DecidableEq n] [Fintype a] [Fintype b]
    [Fintype κ] [DecidableEq κ]

/-- The occupation-basis projector onto an outcome of a local register. -/
def labelProj (q : n → κ) (z : κ) : Matrix n n ℂ :=
  diagonal (fun x => if q x = z then 1 else 0)

@[simp] theorem labelProj_adjoint (q : n → κ) (z : κ) :
    (labelProj q z)ᴴ = labelProj q z := by
  simp [labelProj, apply_ite star]

theorem labelProj_comm {κ' : Type*} [DecidableEq κ'] (q : n → κ) (z : κ)
    (q' : n → κ') (z' : κ') :
    labelProj q z * labelProj q' z' = labelProj q' z' * labelProj q z := by
  simp [labelProj, diagonal_mul_diagonal, mul_comm]

/-- Attach an outcome-dependent bath isometry to each configuration column. -/
def appendRecord (q : n → κ) (E : κ → Matrix b a ℂ) (W : Matrix a n ℂ) : Matrix b n ℂ :=
  ∑ z, E z * (W * labelProj q z)

theorem appendRecord_apply (q : n → κ) (E : κ → Matrix b a ℂ) (W : Matrix a n ℂ)
    (i : b) (x : n) : appendRecord q E W i x = (E (q x) * W) i x := by
  simp [appendRecord, labelProj, ← Matrix.mul_assoc, Matrix.sum_apply, mul_diagonal,
    mul_ite, Finset.sum_ite_eq]

/-- A branch projection on the input can be taken after adjoining the record. -/
theorem appendRecord_project {κ' : Type*} [DecidableEq κ'] (q : n → κ)
    (E : κ → Matrix b a ℂ) (W : Matrix a n ℂ) (q' : n → κ') (z' : κ') :
    appendRecord q E (W * labelProj q' z') = appendRecord q E W * labelProj q' z' := by
  ext i x
  simp [appendRecord_apply, ← Matrix.mul_assoc, labelProj, mul_diagonal]

/-- The Gram matrix acquires exactly the Schur factor of the local record. -/
theorem appendRecord_gram [DecidableEq a] (q : n → κ) (E : κ → Matrix b a ℂ)
    (W : Matrix a n ℂ) (k : κ → κ → ℂ) (h : ∀ x y, (E x)ᴴ * E y = k x y • 1) :
    (appendRecord q E W)ᴴ * appendRecord q E W =
      Matrix.hadamard (fun x y => k (q x) (q y)) (Wᴴ * W) := by
  ext x y
  have heq : ((appendRecord q E W)ᴴ * appendRecord q E W) x y =
      (((E (q x) * W)ᴴ * (E (q y) * W)) x y) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, appendRecord_apply]
  rw [heq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (E (q x))ᴴ,
    h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  rfl

private theorem splitSandwich (q : n → κ) (E : κ → Matrix b a ℂ)
    (W : Matrix a n ℂ) (A : Matrix n n ℂ) :
    appendRecord q E W * A * (appendRecord q E W)ᴴ =
      ∑ x : κ, ∑ y : κ, E x * (W * (labelProj q x * A * labelProj q y) * Wᴴ) * (E y)ᴴ := by
  simp [appendRecord, conjTranspose_sum, conjTranspose_mul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.mul_assoc]
  exact Finset.sum_comm

private theorem project_stable (q : n → κ) (A : Matrix n n ℂ)
    (hA : ∀ x y, A x y ≠ 0 → q x = q y) (u v : κ) (huv : u ≠ v) :
    labelProj q u * A * labelProj q v = 0 := by
  ext x y
  by_cases hx : q x = u <;> by_cases hy : q y = v <;>
    simp [labelProj, mul_diagonal, diagonal_mul, hx, hy]
  exact not_not.mp fun h => huv (hx.symm.trans ((hA x y h).trans hy))

/-- A spectator that preserves its local label gives the sum of projected
sandwiches, with an outcome isometry on each side. -/
theorem appendRecord_spectator (q : n → κ) (E : κ → Matrix b a ℂ)
    (W : Matrix a n ℂ) (A : Matrix n n ℂ) (hA : ∀ x y, A x y ≠ 0 → q x = q y) :
    appendRecord q E W * A * (appendRecord q E W)ᴴ =
      ∑ x, E x * ((W * labelProj q x) * A * (W * labelProj q x)ᴴ) * (E x)ᴴ := by
  rw [splitSandwich]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single x]
  · simp [conjTranspose_mul, Matrix.mul_assoc]
  · intro y _ hy
    simp [project_stable q A hA x y (Ne.symm hy)]
  · simp

private theorem project_fixed (q : n → κ) (A : Matrix n n ℂ) (u v : κ)
    (hA : ∀ x y, A x y ≠ 0 → q x = u ∧ q y = v) (l r : κ) :
    labelProj q l * A * labelProj q r = if u = l ∧ v = r then A else 0 := by
  ext x y
  by_cases hxy : A x y = 0
  · split <;> simp [labelProj, mul_diagonal, diagonal_mul, hxy]
  · obtain ⟨hx,hy⟩ := hA x y hxy
    by_cases hl : u = l <;> by_cases hr : v = r <;>
      simp [labelProj, mul_diagonal, diagonal_mul, hx, hy, hl, hr]

/-- At the target the transition has fixed incoming and outgoing labels,
so adjoining this record gives exactly one endpoint dyad. -/
theorem appendRecord_endpoint (q : n → κ) (E : κ → Matrix b a ℂ)
    (W : Matrix a n ℂ) (A : Matrix n n ℂ) (u v : κ)
    (hA : ∀ x y, A x y ≠ 0 → q x = u ∧ q y = v) :
    appendRecord q E W * A * (appendRecord q E W)ᴴ = E u * (W * A * Wᴴ) * (E v)ᴴ := by
  rw [splitSandwich]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp [project_fixed q A u v hA]
    · intro y _ hy; simp [project_fixed q A u v hA, Ne.symm hy]
    · simp
  · intro x _ hx; simp [project_fixed q A u v hA, Ne.symm hx]
  · simp

/-- An anchor record with fixed incoming and outgoing outcomes leaves every
physical fidelity in that channel unchanged. The bath states may overlap. -/
theorem appendRecord_endpoint_fidelity [DecidableEq a] [DecidableEq b] (q : n → κ)
    (E : κ → Matrix b a ℂ) (W : Matrix a n ℂ) (A : Matrix n n ℂ) (u v : κ)
    (hA : ∀ x y, A x y ≠ 0 → q x = u ∧ q y = v)
    (hu : (E u)ᴴ * E u = 1) (hv : (E v)ᴴ * E v = 1) :
    let W' := appendRecord q E W
    rectangularTraceNorm (CFC.sqrt (W'ᴴ * W') * A * CFC.sqrt (W'ᴴ * W')) =
      rectangularTraceNorm (CFC.sqrt (Wᴴ * W) * A * CFC.sqrt (Wᴴ * W)) := by
  dsimp only
  rw [_root_.Renyi1.purification_traceNorm, _root_.Renyi1.purification_traceNorm,
    appendRecord_endpoint q E W A u v hA]
  exact rectangularTraceNorm_isometry_sandwich _ _ _ hu hv

end FermionDephasing.Proofs.Renyi1
