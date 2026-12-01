import FermionDephasing.Proofs.Renyi1.Entropy.EntropyReplicaBound
import FermionDephasing.Proofs.Renyi1.Entropy.HermitianChannels
import FermionDephasing.Proofs.Renyi1.Entropy.SchmidtRotation

/-! The mixed-state entropy row for disjoint nilpotent odd contractions, (S23). -/

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.Proofs
variable {n ι : Type*} [Fintype n] [DecidableEq n]

private theorem clifford_entropy_row (s : Finset ι) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (Q : ι → Matrix n n ℂ)
    (hh : ∀ j ∈ s, (Q j).IsHermitian) (hn : ∀ j ∈ s, ‖Q j‖ ≤ 1)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Q i * Q j = -(Q j * Q i)) :
    (∑ j ∈ s, rectangularTraceNorm (CFC.sqrt ρ * Q j * CFC.sqrt ρ)^2) ≤
      1 + 2*Real.sqrt (2*(s.card : ℝ)*vonNeumannEntropy ρ hρ.isHermitian) := by
  classical
  have : Nonempty n := by
    by_contra h
    have : IsEmpty n := not_nonempty_iff.mp h
    simp [Matrix.trace] at ht
  let r := eigenbasisRotation hρ
  let K := fun j => r (Q j)
  let L := s.toList.map K
  have hL : ∀ X ∈ L, X.IsHermitian ∧ ‖X‖ ≤ 1 := by
    intro X hX
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hX
    have hj' := Finset.mem_toList.mp hj
    exact ⟨(show IsSelfAdjoint (Q j) from hh j hj').map r,
      (NonUnitalStarAlgHom.norm_map r r.injective (Q j)).le.trans (hn j hj')⟩
  have hanti : L.Pairwise fun X Y => Y*X = -(X*Y) := by
    apply List.pairwise_map.mpr
    apply s.nodup_toList.imp_of_mem
    intro i j hi hj hij
    simpa only [K, map_mul, map_neg] using congrArg r
      (ha j (Finset.mem_toList.mp hj) i (Finset.mem_toList.mp hi) (Ne.symm hij))
  have he := schmidt_replica_bound (n := n) (σ := ρ) hρ ht L (fun X h => (hL X h).1) (fun X h => (hL X h).2) hanti
  have hr := replica_fidelity_row s (eigenDensity_psd hρ) (eigenDensity_trace hρ ht) K
  simp only [canonical_eigenDensity] at hr
  simp only [L, List.map_map, Finset.sum_map_toList, List.length_map, Finset.length_toList] at he
  refine le_trans (b := ∑ j ∈ s, rectangularTraceNorm (CFC.sqrt (eigenDensity hρ) *
    K j * CFC.sqrt (eigenDensity hρ))^2) ?_ (hr.trans he)
  apply Finset.sum_le_sum
  intro j _
  rw [eigenbasis_fidelity hρ (Q j)]

/-- The Hermitian product channels iHᵢHⱼ themselves form an anticommuting
family of contractions, so their doubled sum is the observable Y of (S24). -/
theorem hermitian_entropy_row (s : Finset ι) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (H : Matrix n n ℂ) (J : ι → Matrix n n ℂ)
    (hH : H.IsHermitian) (hnH : ‖H‖ ≤ 1)
    (hh : ∀ j ∈ s, (J j).IsHermitian) (hn : ∀ j ∈ s, ‖J j‖ ≤ 1)
    (hA : ∀ j ∈ s, H * J j = -(J j * H))
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → J i * J j = -(J j * J i)) :
    (∑ j ∈ s, rectangularTraceNorm (CFC.sqrt ρ * (H * J j) * CFC.sqrt ρ)^2) ≤
      1 + 2*Real.sqrt (2*(s.card : ℝ)*vonNeumannEntropy ρ hρ.isHermitian) := by
  let Q := fun j => Complex.I • (H * J j)
  have swap (j : ι) (hj : j ∈ s) : J j * H = -(H * J j) := by rw [hA j hj, neg_neg]
  have hq (j : ι) (hj : j ∈ s) : (Q j).IsHermitian := by
    simp [Q, IsHermitian, conjTranspose_smul, conjTranspose_mul, (hh j hj).eq, hH.eq, swap j hj]
  have hnorm (j : ι) (hj : j ∈ s) : ‖Q j‖ ≤ 1 := by
    simp only [Q, norm_smul, Complex.norm_I, one_mul]
    exact (norm_mul_le _ _).trans (by simpa using mul_le_mul hnH (hn j hj) (norm_nonneg _) zero_le_one)
  have hp (i j : ι) (hi : i ∈ s) :
      (H * J i) * (H * J j) = -(H * H * (J i * J j)) := by
    rw [show (H * J i) * (H * J j) = H * (J i * H) * J j by noncomm_ring, swap i hi]
    noncomm_ring
  have hanti (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hij : i ≠ j) :
      Q i * Q j = -(Q j * Q i) := by
    simp only [Q, Matrix.smul_mul, Matrix.mul_smul, hp i j hi, hp j i hj, ha i hi j hj hij,
      Matrix.mul_neg, neg_neg, smul_neg]
  have h := clifford_entropy_row s hρ ht Q hq hnorm hanti
  simpa only [Q, Matrix.mul_smul, Matrix.smul_mul, rectangularTraceNorm_smul,
    Complex.norm_I, one_mul] using h

/-- SM Lemma S2, (S23), for nilpotent odd contractions. The additive constant
one controls pure states and the entropy term vanishes at zero entropy. -/
theorem odd_transition_entropy_row (s : Finset ι) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (A : Matrix n n ℂ) (J : ι → Matrix n n ℂ)
    (hA : A*A = 0) (hAcap : Aᴴ*A + A*Aᴴ ≤ 1)
    (hJ : ∀ j ∈ s, J j*J j = 0)
    (hJcap : ∀ j ∈ s, (J j)ᴴ*J j + J j*(J j)ᴴ ≤ 1)
    (hAJ : ∀ j ∈ s, A*J j = -(J j*A) ∧ Aᴴ*J j = -(J j*Aᴴ))
    (hJJ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      J i*J j = -(J j*J i) ∧ (J i)ᴴ*J j = -(J j*(J i)ᴴ)) :
    (∑ j ∈ s, rectangularTraceNorm (CFC.sqrt ρ * (Aᴴ*J j) * CFC.sqrt ρ)^2) ≤
      1 + 2*Real.sqrt (2*(s.card : ℝ)*vonNeumannEntropy ρ hρ.isHermitian) := by
  let D := CFC.sqrt ρ
  let f := fun (p : Bool × Bool) j => rectangularTraceNorm
    (D * (hermitianChannel p.1 A * hermitianChannel p.2 (J j)) * D)^2
  let C := 1 + 2*Real.sqrt (2*(s.card : ℝ)*vonNeumannEntropy ρ hρ.isHermitian)
  have hrow (p : Bool × Bool) : ∑ j ∈ s, f p j ≤ C :=
    hermitian_entropy_row s hρ ht _ _
      (hermitianChannel_self _ _) (hermitianChannel_contraction _ hA hAcap)
      (fun _ _ => hermitianChannel_self _ _)
      (fun j hj => hermitianChannel_contraction _ (hJ j hj) (hJcap j hj))
      (fun j hj => hermitianChannel_anticommute _ _ (hAJ j hj).1 (hAJ j hj).2)
      (fun i hi j hj hij => hermitianChannel_anticommute _ _ (hJJ i hi j hj hij).1 (hJJ i hi j hj hij).2)
  calc
    _ ≤ ∑ j ∈ s, (∑ p : Bool × Bool, f p j)/4 :=
      Finset.sum_le_sum fun j _ => fidelity_squared_hermitianization D A (J j)
    _ = (∑ p : Bool × Bool, ∑ j ∈ s, f p j)/4 := by rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ (∑ _p : Bool × Bool, C)/4 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => hrow p) (by norm_num)
    _ = C := by simp

end FermionDephasing.Proofs
