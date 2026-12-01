import FermionDephasing.Proofs.Renyi1.Physical
import FermionDephasing.Proofs.Renyi1.Pauli

/-! Occupation flips preserve the onsite dephasing kernel. A simultaneous flip
of a fixed set interchanges creation and annihilation on that set, up to a
Jordan–Wigner sign depending only on the site and the set. -/

open Renyi1 Matrix
open scoped MatrixOrder ComplexOrder Matrix
noncomputable section
namespace FermionDephasing.Proofs

variable {V : ℕ}

/-- Permutation of occupation configurations that exchanges particle and hole
on every site of `K`. -/
def occupationFlip (K : Config V) : Config V ≃ Config V where
  toFun X := symmDiff K X
  invFun X := symmDiff K X
  left_inv X := by ext j; simp only [Finset.mem_symmDiff]; tauto
  right_inv X := by ext j; simp only [Finset.mem_symmDiff]; tauto

private theorem phase_flip (K X : Config V) (i : Fin V) :
    phase i (occupationFlip K X) = phase i K * phase i X := by
  classical
  have h (S : Config V) : phase i S = ∏ k : Fin V, if k ∈ S then siteSign i k else 1 := by
    simp [phase, Finset.prod_ite_mem]
  rw [h, h, h, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k ∈ K <;> by_cases hx : k ∈ X <;>
    simp [occupationFlip, Finset.mem_symmDiff, hk, hx]

private theorem phase_norm (i : Fin V) (K : Config V) : ‖phase i K‖ = 1 := by
  have h := congrArg norm (phase_sq i K)
  rw [norm_mul, norm_one] at h
  nlinarith [norm_nonneg (phase i K)]

/-- Pulling an annihilator back along the configuration permutation exchanges
it with its adjoint precisely on the flipped sites. -/
theorem annih_flip (K : Config V) (i : Fin V) :
    reindex (occupationFlip K) (occupationFlip K) (annih i) =
      phase i K • (if i ∈ K then (annih i)ᴴ else annih i) := by
  classical
  ext X Y
  let e := occupationFlip K
  change Fock.annih i (e X) (e Y) = _
  have hsets : insert i (e X) =
      e (if i ∈ K then X.erase i else insert i X) := by
    ext j
    by_cases h : j = i
    · subst j
      by_cases hK : i ∈ K <;> simp [e, occupationFlip, Finset.mem_symmDiff, hK]
    · by_cases hK : i ∈ K <;> simp [e, occupationFlip, Finset.mem_symmDiff, hK, h]
  rw [Fock.annih, hsets]
  simp only [e.injective.eq_iff, Matrix.smul_apply, smul_eq_mul]
  by_cases hK : i ∈ K
  · rw [ite_eq_left hK, ite_eq_left hK, adjoint_annih_apply]
    have hi : i ∉ e X ↔ i ∈ X := by simp [e, occupationFlip, Finset.mem_symmDiff, hK]
    simp only [hi, mul_ite, mul_zero, e, phase_flip]
  · rw [ite_eq_right hK, ite_eq_right hK, annih, Fock.annih]
    have hi : i ∉ e X ↔ i ∉ X := by simp [e, occupationFlip, Finset.mem_symmDiff, hK]
    simp only [hi, mul_ite, mul_zero, e, phase_flip]

theorem mass_flip (K : Config V) (ψ : Config V → ℂ) :
    mass (ψ ∘ occupationFlip K) = mass ψ :=
  (occupationFlip K).sum_comp (fun X => Complex.normSq (ψ X))

private theorem density_flip (K : Config V) (t : ℝ) (ψ : Config V → ℂ) :
    density t (ψ ∘ occupationFlip K) =
      reindex (occupationFlip K) (occupationFlip K) (density t ψ) := by
  ext X Y
  have h : symmDiff (occupationFlip K X) (occupationFlip K Y) = symmDiff X Y := by
    ext j
    simp only [occupationFlip, Equiv.coe_fn_mk, Finset.mem_symmDiff]
    tauto
  change _ * _ * (t : ℂ) ^ (symmDiff X Y).card = _ * _ * (t : ℂ) ^
    (symmDiff (occupationFlip K X) (occupationFlip K Y)).card
  rw [h]
  rfl

private theorem root_flip (K : Config V) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ψ : Config V → ℂ) :
    root t (ψ ∘ occupationFlip K) = reindex (occupationFlip K) (occupationFlip K) (root t ψ) := by
  let e := occupationFlip K
  apply (CFC.sqrt_eq_iff _ _ (density_posSemidef ht ht' _).nonneg
    ((root_pos t ψ).submatrix e.symm).nonneg).mpr
  rw [density_flip, ← root_sq ht ht' ψ]
  exact submatrix_mul_equiv (root t ψ) (root t ψ) e.symm e.symm e.symm


/-- Every particle/hole channel for fixed `K` is exactly an ordinary hopping
entry of the same input after permuting its occupation amplitudes. -/
theorem fidelity_flip (K : Config V) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ψ : Config V → ℂ) (i j : Fin V) :
    let c := fun k : Fin V => if k ∈ K then (annih k)ᴴ else annih k
    rectangularTraceNorm (root t ψ * ((c i)ᴴ * c j) * root t ψ) =
      F t (ψ ∘ occupationFlip K) i j := by
  let e := occupationFlip K
  have hm (A B : Matrix (Config V) (Config V) ℂ) :
      reindex e e (A * B) = reindex e e A * reindex e e B :=
    (submatrix_mul_equiv A B e.symm e.symm e.symm).symm
  have hroot : reindex e e (root t (ψ ∘ e)) = root t ψ := by
    rw [root_flip K ht ht' ψ]
    ext X Y
    change root t ψ (e (e X)) (e (e Y)) = root t ψ X Y
    exact congrArg₂ (fun A B : Config V => root t ψ A B)
      (show e (e X) = X from e.left_inv X) (show e (e Y) = Y from e.left_inv Y)
  dsimp only
  rw [F]
  conv_rhs => rw [← rectangularTraceNorm_reindex e e]
  simp only [hm, hroot, hop, ← conjTranspose_reindex, annih_flip K, conjTranspose_smul,
    star_phase, Matrix.smul_mul, Matrix.mul_smul, rectangularTraceNorm_smul, phase_norm,
    one_mul, e]

end FermionDephasing.Proofs
