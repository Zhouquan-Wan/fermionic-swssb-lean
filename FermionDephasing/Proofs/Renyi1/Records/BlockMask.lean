import FermionDephasing.Proofs.Renyi1.Records.RecordErasure

/-! Independent finite block records and their shared-mask recursion. -/

noncomputable section
open Matrix Renyi1
open scoped Matrix

namespace FermionDephasing.Proofs.Renyi1

/-- Independent record registers. `insert k L x` appends the normalized bath
state of outcome `x` to the accumulated register for `L`. The two outcome
indices at an endpoint need not agree. -/
structure BlockRecords (ι : Type) (β : ι → Type) where
  Space : List ι → Type
  [spaceFinite : ∀ L, Fintype (Space L)]
  [spaceDecidable : ∀ L, DecidableEq (Space L)]
  insert : (k : ι) → (L : List ι) → β k → Matrix (Space (k :: L)) (Space L) ℂ
  left : (k : ι) → β k
  right : (k : ι) → β k

attribute [instance] BlockRecords.spaceFinite BlockRecords.spaceDecidable

namespace BlockRecords

variable {ι σ : Type} {β : ι → Type} [DecidableEq ι] [∀ k, Fintype (β k)]
variable (R : BlockRecords ι β) (branch : (k : ι) → σ → β k → σ)
variable (base : σ → ι → Matrix (R.Space []) (R.Space []) ℂ)

/-- The unnormalized operator on the reference and record registers. At
an endpoint it acquires a single dyad. At a spectator it is the sum of its
record-tagged diagonal branches. -/
def row : (L : List ι) → σ → ι → Matrix (R.Space L) (R.Space L) ℂ
  | [], ψ, j => base ψ j
  | k::L, ψ, j => if k = j then
      R.insert k L (R.left k) * row L ψ j * (R.insert k L (R.right k))ᴴ
    else ∑ x, R.insert k L x * row L (branch k ψ x) j * (R.insert k L x)ᴴ

/-- Splitting a spectator outcome before or after inserting the other
independent records gives the same unnormalized operator. -/
theorem row_partition
    (comm : ∀ k l ψ x y, branch k (branch l ψ y) x = branch l (branch k ψ x) y)
    (add : ∀ k j ψ, k ≠ j → (∑ x, base (branch k ψ x) j) = base ψ j)
    (k j : ι) (hkj : k ≠ j) (L : List ι) (ψ : σ) :
    (∑ x, R.row branch base L (branch k ψ x) j) = R.row branch base L ψ j := by
  induction L generalizing ψ with
  | nil => exact add _ _ _ hkj
  | cons l L ih =>
    simp only [row]
    split
    · rw [← Matrix.sum_mul, ← Matrix.mul_sum, ih]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      simp_rw [comm l k ψ y]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, ih]

/-- The endpoint dyad preserves the trace norm, even when the two endpoint
record vectors differ. -/
theorem row_self (L : List ι) (ψ : σ) (k : ι)
    (iso : ∀ x, (R.insert k L x)ᴴ * R.insert k L x = 1) :
    traceNorm (R.row branch base (k::L) ψ k) = traceNorm (R.row branch base L ψ k) := by
  simpa only [row, ite_true] using rectangularTraceNorm_isometry_sandwich (R.row branch base L ψ k)
    (R.insert k L (R.left k)) (R.insert k L (R.right k)) (iso _) (iso _)

/-- A spectator block satisfies the one-step erasure inequality because it
inserts scalar-overlap records into the same projected operators. -/
theorem erasureStep (L : List ι) (ψ : σ) (k j : ι) [Nonempty (β k)] (hkj : k ≠ j)
    (comm : ∀ k l φ x y, branch k (branch l φ y) x = branch l (branch k φ x) y)
    (add : ∀ k j φ, k ≠ j → (∑ x, base (branch k φ x) j) = base φ j)
    (c : β k → β k → ℂ) {δ ε u : ℝ}
    (iso : ∀ x, (R.insert k L x)ᴴ * R.insert k L x = 1)
    (gram : ∀ x y, (R.insert k L x)ᴴ * R.insert k L y = c x y • 1)
    (hδ : 0 < δ) (hu : 0 ≤ u) (hut : u < ε)
    (hscale : ε * (Fintype.card (β k) : ℝ)^2 ≤ δ) (overlap : ∀ x y, δ ≤ ‖c x y‖) :
    traceNorm (R.row branch base (k::L) ψ j) * √(1-u^2/ε^2) ≤
      (1-u)*(∑ x, traceNorm (R.row branch base L (branch k ψ x) j)) +
      u*traceNorm (R.row branch base L ψ j) := by
  classical
  have h := recordErasure (fun x => R.row branch base L (branch k ψ x) j)
    (R.insert k L) c iso gram hδ hu hut hscale overlap
  simpa only [row, ite_eq_right hkj, R.row_partition branch base comm add k j hkj L ψ] using h

end BlockRecords
end FermionDephasing.Proofs.Renyi1
