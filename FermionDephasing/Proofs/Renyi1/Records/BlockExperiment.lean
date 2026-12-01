import FermionDephasing.Proofs.Renyi1.Records.BlockMask
import FermionDephasing.Proofs.Renyi1.Records.BlockPurification
import FermionDephasing.Proofs.Renyi1.Records.RecordVectors

/-! The shared-mask record recursion as an actual purification of a finite
quantum system coupled to independent, finite-alphabet record registers. -/

open Matrix
open scoped Matrix MatrixOrder ComplexOrder
noncomputable section
namespace FermionDephasing.Proofs.Renyi1

namespace BlockRecords

/-- A list of independently attached finite registers, starting with an arbitrary finite
reference register. -/
def registerSpaceWithReference {ι : Type} (a : Type) (bath : ι → Type) : List ι → Type
  | [] => a
  | k :: L => registerSpaceWithReference a bath L × bath k

instance registerSpaceWithReference_fintype {ι a : Type} [Fintype a] {bath : ι → Type} [∀ k, Fintype (bath k)]
    (L : List ι) : Fintype (registerSpaceWithReference a bath L) := by
  induction L with
  | nil => exact inferInstanceAs (Fintype a)
  | cons k L ih => exact inferInstanceAs (Fintype (registerSpaceWithReference a bath L × bath k))

instance registerSpaceWithReference_decidableEq {ι a : Type} [DecidableEq a] {bath : ι → Type} [∀ k, DecidableEq (bath k)]
    (L : List ι) : DecidableEq (registerSpaceWithReference a bath L) := by
  induction L with
  | nil => exact inferInstanceAs (DecidableEq a)
  | cons k L ih => exact inferInstanceAs (DecidableEq (registerSpaceWithReference a bath L × bath k))

/-- The standard independent-record realization of the mask recursion. -/
def ofVectorsWithReference (a : Type) [Fintype a] [DecidableEq a] {ι : Type} {β bath : ι → Type} [∀ k, Fintype (bath k)]
    [∀ k, DecidableEq (bath k)] (e : (k : ι) → β k → bath k → ℂ)
    (left right : (k : ι) → β k) : BlockRecords ι β where
  Space := registerSpaceWithReference a bath
  insert k L x := recordEmbedding (n := registerSpaceWithReference a bath L) (e k x)
  left := left
  right := right

variable {ι n : Type} {β : ι → Type} [Fintype n] [DecidableEq n] [DecidableEq ι]
    [∀ k, Fintype (β k)] [∀ k, DecidableEq (β k)]

/-- Purification of a record channel, starting from an input Gram factor `W`. -/
def purification (R : BlockRecords ι β) (q : (k : ι) → n → β k)
    (W : Matrix (R.Space []) n ℂ) : (L : List ι) → Matrix (R.Space L) n ℂ
  | [] => W
  | k :: L => appendRecord (q k) (R.insert k L) (R.purification q W L)

theorem purification_project (R : BlockRecords ι β) (q : (k : ι) → n → β k)
    (W : Matrix (R.Space []) n ℂ) (k : ι) (z : β k) (L : List ι) :
    R.purification q (W * labelProj (q k) z) L = R.purification q W L * labelProj (q k) z := by
  induction L with
  | nil => rfl
  | cons l L ih => simp only [purification, ih, appendRecord_project]

/-- The Gram matrix is the input density matrix multiplied entrywise by the
product of pairwise local record overlaps. -/
theorem purification_gram (R : BlockRecords ι β) (q : (k : ι) → n → β k)
    (c : (k : ι) → β k → β k → ℂ)
    (gram : ∀ k L x y, (R.insert k L x)ᴴ * R.insert k L y = c k x y • 1)
    (W : Matrix (R.Space []) n ℂ) (x y : n) (L : List ι) :
    ((R.purification q W L)ᴴ * R.purification q W L) x y =
      ((L.map fun k => c k (q k x) (q k y)).prod) * (Wᴴ * W) x y := by
  induction L with
  | nil => simp [purification]
  | cons k L ih =>
    rw [purification, appendRecord_gram (q k) (R.insert k L) _ (c k) (gram k L)]
    change c k (q k x) (q k y) * ((R.purification q W L)ᴴ * R.purification q W L) x y = _
    simp [ih, mul_assoc]

/-- A target transition has fixed incoming and outgoing labels and preserves
every spectator label. Under these physical conditions the stochastic record
recursion is exactly the purification sandwich. -/
theorem purification_row (R : BlockRecords ι β) (q : (k : ι) → n → β k)
    (A : ι → Matrix n n ℂ)
    (target : ∀ j x y, A j x y ≠ 0 → q j x = R.left j ∧ q j y = R.right j)
    (spectator : ∀ k j, k ≠ j → ∀ x y, A j x y ≠ 0 → q k x = q k y)
    (W : Matrix (R.Space []) n ℂ) (j : ι) (L : List ι) :
    R.row (fun k U z => U * labelProj (q k) z) (fun U l => U * A l * Uᴴ) L W j =
      R.purification q W L * A j * (R.purification q W L)ᴴ := by
  induction L generalizing W with
  | nil => rfl
  | cons k L ih =>
    simp only [row, purification]
    split
    · subst k
      rw [appendRecord_endpoint _ _ _ _ _ _ (target j), ih]
    · rename_i hkj
      rw [appendRecord_spectator _ _ _ _ (spectator k j hkj)]
      apply Finset.sum_congr rfl
      intro z _
      rw [ih, purification_project]

/-- The measured branches partition a spectator transition before any bath
register is added. -/
theorem partition_spectator {κ : Type} [Fintype κ] [DecidableEq κ] {a : Type} [Fintype a]
    (q : n → κ) (W : Matrix a n ℂ) (A : Matrix n n ℂ)
    (hA : ∀ x y, A x y ≠ 0 → q x = q y) :
    ∑ z, (W * labelProj q z) * A * (W * labelProj q z)ᴴ = W * A * Wᴴ := by
  classical
  let E := fun _ : κ => (1 : Matrix a a ℂ)
  have he : appendRecord q E W = W := by ext; simp [appendRecord_apply, E]
  simpa [E,he] using (appendRecord_spectator q E W A hA).symm

/-- Root fidelity for the dephased input agrees with the trace norm of the
record operator in the shared-mask bound, including rank-deficient inputs. -/
theorem physical_fidelity (R : BlockRecords ι β) (q : (k : ι) → n → β k)
    (A : ι → Matrix n n ℂ)
    (target : ∀ j x y, A j x y ≠ 0 → q j x = R.left j ∧ q j y = R.right j)
    (spectator : ∀ k j, k ≠ j → ∀ x y, A j x y ≠ 0 → q k x = q k y)
    (W : Matrix (R.Space []) n ℂ) (j : ι) (L : List ι) :
    let P := R.purification q W L
    rectangularTraceNorm (CFC.sqrt (Pᴴ * P) * A j * CFC.sqrt (Pᴴ * P)) =
      rectangularTraceNorm (R.row (fun k U z => U * labelProj (q k) z)
        (fun U l => U * A l * Uᴴ) L W j) := by
  rw [R.purification_row q A target spectator]
  exact _root_.Renyi1.purification_traceNorm _ _

end BlockRecords
end FermionDephasing.Proofs.Renyi1
