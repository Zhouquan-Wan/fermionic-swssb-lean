import FermionDephasing.Proofs.Renyi1.Entropy.EntropyMomentExpansion
import FermionDephasing.Proofs.Renyi1.Entropy.EntropyInterpolation
import FermionDephasing.Proofs.Renyi1.Entropy.ReplicaFidelity
import QICLean.Analysis.JordanBlockPower
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! A bound on the partial transpose of cosh for anticommuting Hermitian contractions. -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Matrix
namespace FermionDephasing.Proofs
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem exp_doubled_sum (s : ℝ) (L : List (Matrix n n ℂ))
    (ha : L.Pairwise fun A B => B * A = -(A * B)) :
    NormedSpace.exp (s • (L.map doubledProbe).sum) =
      (L.map fun H => NormedSpace.exp (s • doubledProbe H)).prod := by
  induction L with
  | nil => simp
  | cons H L ih =>
    obtain ⟨hH, ht⟩ := List.pairwise_cons.mp ha
    have hm : Commute (doubledProbe H) (L.map doubledProbe).sum := by
      apply Commute.list_sum_right
      intro B hB
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hB
      exact (doubledProbe_commute (hH K hK)).symm
    simp only [List.map_cons, List.sum_cons, List.prod_cons, smul_add,
      Matrix.exp_add_of_commute _ _ ((hm.smul_left s).smul_right s), ih ht]

private theorem polynomial_product_eq (K : Finset ℕ) (c : ℕ → ℂ) (L : List (Matrix n n ℂ))
    (D : Matrix n n ℂ →* Matrix (n × n) (n × n) ℂ)
    (f : Matrix (n × n) (n × n) ℂ → Matrix (n × n) (n × n) ℂ)
    (he : ∀ H ∈ L, (∑ k ∈ K, c k • (D H)^k) = f (D H)) :
    replicaPolynomialProduct K.toList L D c = (L.map fun H => f (D H)).prod := by
  unfold replicaPolynomialProduct
  congr 1
  apply List.map_congr_left
  intro H hH
  simpa only [Finset.sum_map_toList] using he H hH

/-- For `n` pairwise anticommuting Hermitian contractions with doubled sum `B`,
the partial transpose of `2 cosh(sB)` has operator norm at most `2 exp(n s²)`. -/
theorem partialTranspose_exp_sum_norm [Nonempty n] (s : ℝ) (L : List (Matrix n n ℂ))
    (hh : ∀ H ∈ L, H.IsHermitian) (hn : ∀ H ∈ L, ‖H‖ ≤ 1)
    (ha : L.Pairwise fun A B => B * A = -(A * B)) :
    let B := (L.map doubledProbe).sum
    ‖replicaPartialTranspose (NormedSpace.exp (s • B) + NormedSpace.exp ((-s) • B))‖ ≤
      2 * Real.exp ((L.length : ℝ) * s^2) := by
  let D := replicaMonoidHom (n := n) (starRingEnd ℂ)
  let D' := replicaMonoidHom (n := n) (RingHom.id ℂ)
  let family := (L.map D) ++ (L.map D')
  have herm : ∀ A ∈ family, A.IsHermitian := by
    intro A hA
    rcases List.mem_append.mp hA with h | h
    · obtain ⟨H, hH, rfl⟩ := List.mem_map.mp h
      exact doubledProbe_hermitian (hh H hH)
    · obtain ⟨H, hH, rfl⟩ := List.mem_map.mp h
      change (H ⊗ₖ H).IsHermitian
      rw [IsHermitian, conjTranspose_kronecker, (hh H hH).eq]
  obtain ⟨K, c, hpoly⟩ := replica_moment_interpolation s family herm
  have hd (H) (hH : H ∈ L) : D H ∈ family :=
    List.mem_append_left _ (List.mem_map_of_mem hH)
  have hd' (H) (hH : H ∈ L) : D' H ∈ family :=
    List.mem_append_right _ (List.mem_map_of_mem hH)
  have plus := polynomial_product_eq K (fun k => (c k : ℂ)) L D (fun X => NormedSpace.exp (s • X))
    (fun H hH => (hpoly _ (hd H hH)).1)
  have minus := polynomial_product_eq K (fun k => (-1 : ℂ)^k*c k) L D
    (fun X => NormedSpace.exp ((-s) • X)) (fun H hH => (hpoly _ (hd H hH)).2.1)
  have moment := polynomial_product_eq K (fun k => Complex.I^(k%2)*c k) L D'
    (cfc (entropyMomentSymbol s)) (fun H hH => (hpoly _ (hd' H hH)).2.2)
  let Q := (L.map fun H => cfc (entropyMomentSymbol s) (H ⊗ₖ H)).prod
  have he := partialTranspose_polynomial_moment K.toList L c hh ha
  dsimp only at he ⊢
  rw [plus, minus, moment] at he
  change replicaPartialTranspose ((L.map fun H => NormedSpace.exp (s • doubledProbe H)).prod +
    (L.map fun H => NormedSpace.exp ((-s) • doubledProbe H)).prod) = Q + Qᴴ at he
  rw [exp_doubled_sum s L ha, exp_doubled_sum (-s) L ha, he]
  have hQ : ‖Q‖ ≤ Real.exp ((L.length : ℝ) * s^2) := by
    have h := entropy_moment_product_norm s (L.map fun H => H ⊗ₖ H) (by
      intro A hA
      obtain ⟨H,hH,rfl⟩ := List.mem_map.mp hA
      exact (Matrix.l2_opNorm_kronecker_le H H).trans (by
        simpa using mul_le_mul (hn H hH) (hn H hH) (norm_nonneg _) zero_le_one))
    simpa [Q, List.map_map, Function.comp_def] using h
  calc
    ‖Q + Qᴴ‖ ≤ ‖Q‖ + ‖Qᴴ‖ := norm_add_le _ _
    _ ≤ _ := by rw [Matrix.l2_opNorm_conjTranspose]; linarith only [hQ]

/-- The expectation of twice the replica cosh in a diagonal product-basis
mixture. In particular this applies to the Schmidt-dephased reference state. -/
theorem entropy_gaussian_cosh_trace_bound [Nonempty n] (s : ℝ) (L : List (Matrix n n ℂ))
    (hh : ∀ H ∈ L, H.IsHermitian) (hn : ∀ H ∈ L, ‖H‖ ≤ 1)
    (ha : L.Pairwise fun A B => B * A = -(A * B)) (p : n × n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    let B := (L.map doubledProbe).sum
    ((diagonal fun i => (p i : ℂ)) * (NormedSpace.exp (s • B) + NormedSpace.exp ((-s) • B))).trace.re ≤
      2 * Real.exp ((L.length : ℝ) * s^2) := by
  let B := (L.map doubledProbe).sum
  let T := NormedSpace.exp (s • B) + NormedSpace.exp ((-s) • B)
  have hentry (i : n × n) : (T i i).re ≤ 2 * Real.exp ((L.length : ℝ) * s^2) := by
    have ht : T i i = replicaPartialTranspose T i i := rfl
    exact (Complex.re_le_norm _).trans (ht ▸ (Matrix.norm_apply_le_l2_opNorm
      (replicaPartialTranspose T) i i).trans (partialTranspose_exp_sum_norm s L hh hn ha))
  change ((diagonal fun i => (p i : ℂ)) * T).trace.re ≤ _
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    _ ≤ ∑ i, p i * (2 * Real.exp ((L.length : ℝ) * s^2)) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hentry i) (hp i))
    _ = _ := by rw [← Finset.sum_mul, hp1, one_mul]

end
end FermionDephasing.Proofs
