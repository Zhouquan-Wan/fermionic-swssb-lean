import QICLean.Channel.PartialTranspose

/-! The fermionic sign for each monomial in the partial-transpose moment
calculation. A block of degree `k` crosses a block of degree `l`
with sign `(-1)^(k*l)`. -/

open scoped Matrix Kronecker
open Matrix

namespace FermionDephasing.Proofs
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem move_power (A B : Matrix n n ℂ) (c : ℂ)
    (h : A * B = c • (B * A)) (k : ℕ) :
    A * B ^ k = c ^ k • (B ^ k * A) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc, h,
      Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← pow_succ, ← pow_succ]

private theorem move_powers (A B : Matrix n n ℂ) (h : A * B = -(B * A)) (k l : ℕ) :
    A ^ k * B ^ l = (-1 : ℂ) ^ (k*l) • (B ^ l * A ^ k) := by
  have hBA : B * A = (-1 : ℂ) • (A * B) := by rw [h]; simp
  have hBAk := move_power B A (-1) hBA k
  have hAkB : A ^ k * B = (-1 : ℂ)^k • (B * A^k) := by
    rw [hBAk, smul_smul, ← mul_pow]
    simp
  simpa [pow_mul] using move_power (A ^ k) B ((-1 : ℂ)^k) hAkB l

/-- Ordered monomial in the block probes; a pair consists of its exponent and
its probe matrix. -/
def blockMonomial (L : List (ℕ × Matrix n n ℂ)) : Matrix n n ℂ :=
  (L.map fun a => a.2 ^ a.1).prod

/-- Number of inter-block exchanges of individual factors when the order of
the blocks is reversed. -/
def blockCrossings : List (ℕ × Matrix n n ℂ) → ℕ
  | [] => 0
  | a :: L => a.1 * (L.map Prod.fst).sum + blockCrossings L

/-- Number of blocks that occur to an odd power in a grouped monomial. -/
def oddBlockCount : List (ℕ × Matrix n n ℂ) → ℕ
  | [] => 0
  | a :: L => a.1 % 2 + oddBlockCount L

omit [Fintype n] [DecidableEq n] in
theorem total_degree_mod_two (L : List (ℕ × Matrix n n ℂ)) :
    (L.map Prod.fst).sum % 2 = oddBlockCount L % 2 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, oddBlockCount]
    rw [Nat.add_mod, ih]
    omega

omit [Fintype n] [DecidableEq n] in
private theorem blockCrossings_sign (L : List (ℕ × Matrix n n ℂ)) :
    (-1 : ℂ) ^ blockCrossings L = (-1) ^ (oddBlockCount L / 2) := by
  induction L with
  | nil => simp [blockCrossings, oddBlockCount]
  | cons a L ih =>
    rw [blockCrossings, pow_add, ih, oddBlockCount,
      neg_one_pow_eq_pow_mod_two (R := ℂ) (a.1 * _), Nat.mul_mod, total_degree_mod_two]
    rcases Nat.mod_two_eq_zero_or_one a.1 with h | h <;> rw [h] <;>
      simp only [zero_mul, one_mul, Nat.zero_mod, Nat.mod_mod, pow_zero, one_mul, zero_add]
    have : (1 + oddBlockCount L) / 2 = oddBlockCount L % 2 + oddBlockCount L / 2 := by omega
    rw [this, pow_add]

private theorem move_monomial (A : Matrix n n ℂ) (k : ℕ) (L : List (ℕ × Matrix n n ℂ))
    (h : ∀ a ∈ L, a.2 * A = -(A * a.2)) :
    blockMonomial L * A ^ k =
      (-1 : ℂ) ^ (k * (L.map Prod.fst).sum) • (A ^ k * blockMonomial L) := by
  induction L with
  | nil => simp [blockMonomial]
  | cons a L ih =>
    have ha := move_powers a.2 A (h a (by simp)) a.1 k
    have hr := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (a.2 ^ a.1 * blockMonomial L) * A ^ k =
      (-1 : ℂ) ^ (k * (a.1 + (L.map Prod.fst).sum)) • (A ^ k * (a.2 ^ a.1 * blockMonomial L))
    rw [Matrix.mul_assoc, hr, Matrix.mul_smul, ← Matrix.mul_assoc, ha, Matrix.smul_mul,
      smul_smul, ← pow_add, Matrix.mul_assoc]
    rw [Nat.mul_add, Nat.mul_comm k a.1, Nat.add_comm]

/-- Taking the adjoint reverses the order in a Hermitian block monomial.
Pairwise anticommutation contributes exactly one minus sign per exchange
across distinct blocks. -/
theorem blockMonomial_adjoint (L : List (ℕ × Matrix n n ℂ))
    (hherm : ∀ a ∈ L, a.2.IsHermitian)
    (hanti : L.Pairwise fun a b => b.2 * a.2 = -(a.2 * b.2)) :
    (blockMonomial L)ᴴ = (-1 : ℂ) ^ blockCrossings L • blockMonomial L := by
  induction L with
  | nil => simp [blockMonomial, blockCrossings]
  | cons a L ih =>
    obtain ⟨ha, htail⟩ := List.pairwise_cons.mp hanti
    have hadj : (a.2 ^ a.1)ᴴ = a.2 ^ a.1 := (hherm a (by simp)).pow a.1
    change (a.2 ^ a.1 * blockMonomial L)ᴴ = _ • (a.2 ^ a.1 * blockMonomial L)
    rw [Matrix.conjTranspose_mul, hadj, ih (fun b hb => hherm b (List.mem_cons_of_mem _ hb)) htail,
      Matrix.smul_mul, move_monomial a.2 a.1 L ha, smul_smul, ← pow_add]
    simp [blockCrossings, Nat.add_comm]

/-- Matrix entries of the partial transpose of the second tensor factor. -/
def replicaPartialTranspose {ι κ : Type*} (X : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ := fun i j => X (i.1, j.2) (j.1, i.2)

/-- Specializing the index types to finite ordinals gives the standard
second-factor partial transpose. -/
theorem replicaPartialTranspose_fin {d e : ℕ} (X : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) :
    replicaPartialTranspose X = X.partialTransposeRight := rfl

private theorem replicaPartialTranspose_kronecker {ι κ : Type*}
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    replicaPartialTranspose (A ⊗ₖ B) = A ⊗ₖ Bᵀ := by
  rfl

/-- Transposing the second copy of a doubled block monomial gives the exchange sign.
This identity holds at each order, before summing the exponential series. -/
theorem partialTranspose_doubled_monomial (L : List (ℕ × Matrix n n ℂ))
    (hherm : ∀ a ∈ L, a.2.IsHermitian)
    (hanti : L.Pairwise fun a b => b.2 * a.2 = -(a.2 * b.2)) :
    let M := blockMonomial L
    replicaPartialTranspose (M ⊗ₖ M.map (starRingEnd ℂ)) =
      (-1 : ℂ) ^ blockCrossings L • (M ⊗ₖ M) := by
  dsimp only
  rw [replicaPartialTranspose_kronecker]
  change _ ⊗ₖ (blockMonomial L)ᴴ = _
  rw [blockMonomial_adjoint L hherm hanti]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [mul_left_comm]

/-- For an even-degree term in `cosh`, the partial transpose contributes
`i` raised to the number of blocks with odd exponents. -/
theorem partialTranspose_doubled_even_monomial (L : List (ℕ × Matrix n n ℂ))
    (hherm : ∀ a ∈ L, a.2.IsHermitian)
    (hanti : L.Pairwise fun a b => b.2 * a.2 = -(a.2 * b.2))
    (heven : Even (L.map Prod.fst).sum) :
    let M := blockMonomial L
    replicaPartialTranspose (M ⊗ₖ M.map (starRingEnd ℂ)) =
      Complex.I ^ oddBlockCount L • (M ⊗ₖ M) := by
  dsimp only
  rw [partialTranspose_doubled_monomial L hherm hanti, blockCrossings_sign]
  have hm := (total_degree_mod_two L).symm.trans (Nat.even_iff.mp heven)
  have hpow : oddBlockCount L = 2 * (oddBlockCount L / 2) := by omega
  conv_rhs => rw [hpow, pow_mul, Complex.I_sq]

end
end FermionDephasing.Proofs
