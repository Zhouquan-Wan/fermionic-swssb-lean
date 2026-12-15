import FermionDephasing.Proofs.Renyi1.Entropy.EntropyTranspose
import Mathlib.Tactic

/-! Finite polynomial expansion of the partial transpose of a replica product.
The set of powers is arbitrary, so the identity also applies to the
interpolating polynomial for the exponential on a finite spectrum. -/

open scoped Matrix Kronecker
open Matrix
namespace FermionDephasing.Proofs
noncomputable section

private def polynomialWords {α : Type*} (powers : List ℕ) : List α → List (List (ℕ × α))
  | [] => [[]]
  | a :: L => powers.flatMap fun k => (polynomialWords powers L).map ((k, a) :: ·)

private theorem word_blocks {α : Type*} {powers : List ℕ} {L : List α} {t : List (ℕ × α)}
    (ht : t ∈ polynomialWords powers L) : t.map Prod.snd = L := by
  induction L generalizing t with
  | nil => simpa [polynomialWords] using ht
  | cons a L ih =>
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hk
    simp [ih hu]

/-- The multiplicative map taking a word to its two-copy representation. -/
def replicaMonoidHom {n : Type*} [Fintype n] [DecidableEq n] (f : ℂ →+* ℂ) :
    Matrix n n ℂ →* Matrix (n × n) (n × n) ℂ where
  toFun A := A ⊗ₖ f.mapMatrix A
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, Matrix.mul_kronecker_mul]

private def wordCoefficient {α : Type*} (c : ℕ → ℂ) (t : List (ℕ × α)) : ℂ :=
  (t.map (fun a => c a.1)).prod

private theorem wordCoefficient_cons {α : Type*} (c : ℕ → ℂ) (a : ℕ × α) (t) :
    wordCoefficient c (a::t) = c a.1 * wordCoefficient c t := rfl

/-- Ordered product of polynomial factors in a two-copy representation. -/
def replicaPolynomialProduct {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (powers : List ℕ) (L : List (Matrix n n ℂ))
    (D : Matrix n n ℂ →* Matrix m m ℂ) (c : ℕ → ℂ) : Matrix m m ℂ :=
  (L.map fun H => (powers.map fun k => c k • (D H)^k).sum).prod

private theorem sum_flatMap {α β : Type*} [AddMonoid β] (xs : List α) (f : α → List β) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem replicaPolynomialProduct_expand {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (powers : List ℕ) (L : List (Matrix n n ℂ))
    (D : Matrix n n ℂ →* Matrix m m ℂ) (c : ℕ → ℂ) :
    replicaPolynomialProduct powers L D c = ((polynomialWords powers L).map fun t =>
      wordCoefficient c t • D (blockMonomial t)).sum := by
  induction L with
  | nil => simp [replicaPolynomialProduct, polynomialWords, wordCoefficient, blockMonomial]
  | cons H L ih =>
    let T := fun t : List (ℕ × Matrix n n ℂ) => wordCoefficient c t • D (blockMonomial t)
    have ht (k : ℕ) (t) : T ((k,H) :: t) = (c k • (D H)^k) * T t := by
      simp [T, wordCoefficient, blockMonomial, smul_smul, mul_comm (c k)]
    change (powers.map _).sum * replicaPolynomialProduct powers L D c =
      ((polynomialWords powers (H::L)).map T).sum
    rw [ih]
    change (powers.map _).sum * ((polynomialWords powers L).map T).sum = _
    simp only [polynomialWords, List.map_flatMap, sum_flatMap, List.map_map,
      Function.comp_def, ht, List.sum_map_mul_left, List.sum_map_mul_right]

private theorem coeff_mul {α : Type*} (c d : ℕ → ℂ) (t : List (ℕ × α)) :
    wordCoefficient (fun k => c k * d k) t = wordCoefficient c t * wordCoefficient d t := by
  induction t with
  | nil => simp [wordCoefficient]
  | cons x t ih =>
    simp only [wordCoefficient_cons, ih]
    ring

private theorem coeff_parity {α : Type*} (t : List (ℕ × α)) :
    wordCoefficient (fun k => (-1 : ℂ)^k) t = (-1)^((t.map Prod.fst).sum) := by
  induction t with
  | nil => simp [wordCoefficient]
  | cons x t ih =>
    change (-1 : ℂ)^x.1 * wordCoefficient _ t = (-1)^(x.1 + (t.map Prod.fst).sum)
    rw [ih, pow_add]

private theorem coeff_phase {n : Type*} (t : List (ℕ × Matrix n n ℂ)) :
    wordCoefficient (fun k => Complex.I^(k%2)) t = Complex.I ^ oddBlockCount t := by
  induction t with
  | nil => simp [wordCoefficient, oddBlockCount]
  | cons x t ih =>
    rw [wordCoefficient_cons, ih, oddBlockCount, pow_add]

private theorem coeff_real {α : Type*} (c : ℕ → ℝ) (t : List (ℕ × α)) :
    star (wordCoefficient (fun k => (c k : ℂ)) t) = wordCoefficient (fun k => (c k : ℂ)) t := by
  induction t with
  | nil => simp [wordCoefficient]
  | cons x t ih =>
    rw [wordCoefficient_cons, star_mul, ih]
    simp [mul_comm]

private theorem partialTranspose_add {n : Type*} (X Y : Matrix (n × n) (n × n) ℂ) :
    replicaPartialTranspose (X + Y) = replicaPartialTranspose X + replicaPartialTranspose Y := rfl

private theorem partialTranspose_smul {n : Type*} (z : ℂ) (X : Matrix (n × n) (n × n) ℂ) :
    replicaPartialTranspose (z • X) = z • replicaPartialTranspose X := rfl

private theorem word_selfAdjoint {n : Type*} [Fintype n] [DecidableEq n] (t : List (ℕ × Matrix n n ℂ))
    (hherm : ∀ a ∈ t, a.2.IsHermitian)
    (hanti : t.Pairwise fun a b => b.2 * a.2 = -(a.2 * b.2)) :
    (blockMonomial t ⊗ₖ blockMonomial t).IsHermitian := by
  change _ᴴ = _
  rw [Matrix.conjTranspose_kronecker, blockMonomial_adjoint t hherm hanti,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, ← mul_pow]
  simp

private theorem word_even_projection {n : Type*} [Fintype n] [DecidableEq n] (t : List (ℕ × Matrix n n ℂ))
    (c : ℕ → ℝ) (hherm : ∀ a ∈ t, a.2.IsHermitian)
    (hanti : t.Pairwise fun a b => b.2 * a.2 = -(a.2 * b.2)) :
    let coeff := fun f => wordCoefficient f t
    let D := replicaMonoidHom (starRingEnd ℂ) (blockMonomial t)
    let D' := replicaMonoidHom (RingHom.id ℂ) (blockMonomial t)
    let Q := coeff (fun k => Complex.I^(k%2) * c k) • D'
    replicaPartialTranspose (coeff (fun k => (c k : ℂ)) • D +
        coeff (fun k => (-1 : ℂ)^k * c k) • D) = Q + Qᴴ := by
  dsimp only
  rw [coeff_mul, coeff_parity, coeff_mul, coeff_phase]
  let w := wordCoefficient (fun k => (c k : ℂ)) t
  let D := blockMonomial t ⊗ₖ (blockMonomial t).map (starRingEnd ℂ)
  let D' := blockMonomial t ⊗ₖ blockMonomial t
  let m := oddBlockCount t
  let N := (t.map Prod.fst).sum
  change replicaPartialTranspose (w • D + ((-1 : ℂ)^N * w) • D) =
    (Complex.I^m * w) • D' + ((Complex.I^m * w) • D')ᴴ
  have hD' : D'ᴴ = D' := word_selfAdjoint t hherm hanti
  have hw : star w = w := coeff_real c t
  have hm : N % 2 = m % 2 := total_degree_mod_two t
  rw [Matrix.conjTranspose_smul, hD', star_mul, hw, star_pow]
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  rw [hI]
  by_cases h : Even N
  · have he : Even m := Nat.even_iff.mpr (hm.symm.trans (Nat.even_iff.mp h))
    have hT : replicaPartialTranspose D = Complex.I^m • D' :=
      partialTranspose_doubled_even_monomial t hherm hanti h
    rw [h.neg_one_pow, one_mul, he.neg_pow, partialTranspose_add, partialTranspose_smul, hT,
      smul_smul, mul_comm w]
  · have ho : Odd N := Nat.not_even_iff_odd.mp h
    have hm' : Odd m := Nat.odd_iff.mpr (hm.symm.trans (Nat.odd_iff.mp ho))
    rw [ho.neg_one_pow, neg_one_mul, neg_smul, add_neg_cancel, hm'.neg_pow, mul_neg, neg_smul,
      mul_comm w, add_neg_cancel]
    rfl

private theorem combine_words {n : Type*} {α : Type*} (xs : List α)
    (A B C : α → Matrix (n × n) (n × n) ℂ)
    (h : ∀ x ∈ xs, replicaPartialTranspose (A x + B x) = C x + (C x)ᴴ) :
    replicaPartialTranspose ((xs.map A).sum + (xs.map B).sum) =
      (xs.map C).sum + (xs.map C).sumᴴ := by
  induction xs with
  | nil => simp; rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.conjTranspose_add]
    rw [add_add_add_comm, partialTranspose_add, h x (by simp),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    abel

/-- Even projection of a product of polynomial replica factors under the
second partial transpose. Taking the real part of the complex factors
produces exactly the signs in the expansion. -/
theorem partialTranspose_polynomial_moment {n : Type*} [Fintype n] [DecidableEq n] (powers : List ℕ) (L : List (Matrix n n ℂ))
    (c : ℕ → ℝ) (hherm : ∀ H ∈ L, H.IsHermitian)
    (hanti : L.Pairwise fun A B => B * A = -(A * B)) :
    let P := fun (a : ℕ → ℂ) => replicaPolynomialProduct powers L (replicaMonoidHom (starRingEnd ℂ)) a
    let Q := replicaPolynomialProduct powers L (replicaMonoidHom (RingHom.id ℂ))
      (fun k => Complex.I^(k%2) * c k)
    replicaPartialTranspose (P (fun k => (c k : ℂ)) + P (fun k => (-1 : ℂ)^k * c k)) = Q + Qᴴ := by
  dsimp only
  simp only [replicaPolynomialProduct_expand]
  apply combine_words
  intro t ht
  have hblocks := word_blocks ht
  apply word_even_projection
  · intro a ha
    exact hherm a.2 (hblocks ▸ List.mem_map_of_mem ha)
  · rw [← hblocks, List.pairwise_map] at hanti
    exact hanti

end
end FermionDephasing.Proofs
