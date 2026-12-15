import QICLean.Analysis.JordanBlockPower
import FermionDephasing.Proofs.Renyi1.Entropy.EntropySchmidt
import FermionDephasing.Proofs.Renyi1.Entropy.ReplicaFidelity

/-! The mean of a doubled sum of anticommuting probes in the Schmidt-dephased state. -/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
noncomputable section
namespace FermionDephasing.Proofs

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

omit [Fintype n] [DecidableEq n] in
private theorem sum_property (L : List Mat) (P : Mat → Prop) (zero : P 0)
    (add : ∀ X Y, P X → P Y → P (X+Y)) (mem : ∀ X ∈ L, P X) : P L.sum := by
  induction L with
  | nil => exact zero
  | cons H L ih => exact add H L.sum (mem _ (by simp)) (ih (fun X h => mem X (by simp [h])))

private theorem sum_sq_norm_le (L : List Mat) (v : Mat → ℝ)
    (hh : ∀ H ∈ L, H.IsHermitian) (hn : ∀ H ∈ L, ‖H‖ ≤ 1)
    (ha : L.Pairwise fun A B => B*A = -(A*B)) :
    ‖(L.map fun H => v H • H).sum‖^2 ≤ (L.map fun H => (v H)^2).sum := by
  induction L with
  | nil => simp
  | cons A L ih =>
    obtain ⟨hA, hp⟩ := List.pairwise_cons.mp ha
    let W := (L.map fun H => v H • H).sum
    have hW : W.IsHermitian := by
      apply sum_property _ _ Matrix.isHermitian_zero (fun _ _ h₁ h₂ => h₁.add h₂)
      intro X hX
      obtain ⟨H,hH,rfl⟩ := List.mem_map.mp hX
      exact (hh _ (by simp [hH])).smul (IsSelfAdjoint.all _)
    have hX : (v A • A).IsHermitian := (hh A (by simp)).smul (IsSelfAdjoint.all _)
    have hc : W * (v A • A) = -((v A • A)*W) := by
      apply sum_property _ (fun X => X*(v A • A) = -((v A • A)*X)) (by simp) (fun X Y hX hY => by
        rw [add_mul, mul_add, hX, hY, neg_add])
      intro X hX
      obtain ⟨H,hH,rfl⟩ := List.mem_map.mp hX
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        hA H hH, smul_neg, smul_neg, smul_comm (v H) (v A)]
    have normSq (X : Mat) (hX : X.IsHermitian) : ‖X * X‖ = ‖X‖^2 := by
      simpa only [hX.eq, sq] using Matrix.l2_opNorm_conjTranspose_mul_self X
    have hnorm : ‖v A • A‖ ≤ |v A| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hn A (by simp))
    have htail := ih (fun H h => hh H (by simp [h])) (fun H h => hn H (by simp [h])) hp
    change ‖v A • A + W‖^2 ≤ (v A)^2 + _
    rw [← normSq _ (hX.add hW), add_mul, mul_add, mul_add, hc,
      show (v A • A * (v A • A) + v A • A * W) + (-(v A • A * W) + W*W) =
        v A • A * (v A • A) + W*W by abel]
    apply (norm_add_le _ _).trans
    rw [normSq _ hX, normSq _ hW]
    exact add_le_add ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (sq_abs _)) htail

private theorem diagonal_replica_mean (L : List Mat) (i : n)
    (hh : ∀ H ∈ L, H.IsHermitian) (hn : ∀ H ∈ L, ‖H‖ ≤ 1)
    (ha : L.Pairwise fun A B => B*A = -(A*B)) :
    ((L.map doubledProbe).sum (i,i) (i,i)).re ≤ 1 := by
  let v := fun H : Mat => (H i i).re
  let W := (L.map fun H => v H • H).sum
  let q := (L.map fun H => (v H)^2).sum
  have h : ‖W‖^2 ≤ q := sum_sq_norm_le L v hh hn ha
  have mapSum (K : List Mat) :
      ((K.map fun H => v H • H).sum i i).re = (K.map fun H => (v H)^2).sum := by
    induction K with
    | nil => simp
    | cons H K ih => simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, v, sq, ih]
  have e : q ≤ ‖W‖ := calc
    q = (W i i).re := (mapSum L).symm
    _ ≤ _ := (Complex.re_le_norm _).trans (Matrix.norm_apply_le_l2_opNorm W i i)
  have hrep (K : List Mat) (hK : ∀ H ∈ K, H.IsHermitian) :
      ((K.map doubledProbe).sum (i,i) (i,i)).re = (K.map fun H => (v H)^2).sum := by
    induction K with
    | nil => simp
    | cons H K ih =>
      have him : (H i i).im = 0 := by
        have t := congrArg Complex.im (congrFun (congrFun (hK H (by simp)).eq i) i)
        simp [Matrix.conjTranspose_apply] at t
        linarith
      simp [doubledProbe, Matrix.add_apply, Matrix.kroneckerMap_apply, Complex.mul_re, him, v, sq,
        ih (fun X h => hK X (by simp [h]))]
  rw [hrep L hh]
  change q ≤ 1
  nlinarith [sq_nonneg (‖W‖-1)]

/-- The Schmidt-dephased reference gives mean at most one for the doubled
sum of pairwise anticommuting Hermitian contractions. -/
theorem schmidt_replica_mean_le_one [Nonempty n] {σ : Mat} (hσ : σ.PosSemidef)
    (ht : σ.trace = 1) (L : List Mat) (hh : ∀ H ∈ L, H.IsHermitian)
    (hn : ∀ H ∈ L, ‖H‖ ≤ 1) (ha : L.Pairwise fun A B => B*A = -(A*B)) :
    ((diagonal fun i => (Complex.normSq (schmidtAmplitude hσ i) : ℂ)) *
      (L.map doubledProbe).sum).trace.re ≤ 1 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    _ ≤ ∑ i, Complex.normSq (schmidtAmplitude hσ i) := by
      apply Finset.sum_le_sum
      rintro ⟨i,j⟩ _
      by_cases hij : i=j
      · subst j
        exact mul_le_of_le_one_right (Complex.normSq_nonneg _) (diagonal_replica_mean L i hh hn ha)
      · simp [schmidtAmplitude_normSq, hij]
    _ = 1 := schmidtAmplitude_normalized hσ ht

end FermionDephasing.Proofs
