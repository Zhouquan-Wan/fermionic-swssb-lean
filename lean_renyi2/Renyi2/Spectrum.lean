import Renyi2.Exchange
import Renyi2.Gaussian
import Renyi2.Residual


open Matrix
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

noncomputable section
namespace Renyi2

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The entrywise residual interaction, with diagonal and off-diagonal entries
both included. -/
def residualW (R : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => Real.exp (-R a b) - 1

private def weightKernel (f : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (f i : ℂ) * f j

omit [DecidableEq ι] in
private theorem weightKernel_psd (f : ι → ℝ) : (weightKernel f).PosSemidef := by
  simpa [weightKernel, vecMulVec] using posSemidef_vecMulVec_star_self (fun i => (f i : ℂ))

omit [Fintype ι] [DecidableEq ι] in
private theorem feature_change (p q : ι → κ → ℝ) (i j : ι × ι) :
    gaussian (fun x k => p x.1 k + q x.2 k) i j *
      (Real.exp (featureDot (p i.1) (q i.2) + featureDot (p j.1) (q j.2) -
        featureDot (p i.1) (q j.2) - featureDot (p j.1) (q i.2)) : ℂ) =
    gaussian (fun x k => p x.1 k - q x.2 k) i j := by
  unfold gaussian
  simp only [Matrix.of_apply, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  unfold featureDot
  simp only [← Finset.sum_neg_distrib, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype ι] in
private theorem block_schur_contract {K T : Matrix (ι × ι) (ι × ι) ℂ}
    (hK : K.PosSemidef) (hd : ∀ i, K i i = 1) (f : ι → ι × ι)
    (hc : T.submatrix f f ≤ 1) : (K ⊙ T).submatrix f f ≤ 1 := by
  have h := schurMono (hK.submatrix f) hc
  rwa [unitSchur (K := K.submatrix f f) (fun i => hd (f i)), ← submatrix_hadamard] at h

/-- Transfer of the Gaussian comparison to the unweighted pair density matrix. -/
private theorem remove_gaussian (v : ι → κ → ℝ) (r : ι → ℝ) (η : ℝ) (Γ : Matrix ι ι ℂ)
    (hΓ : Γ.PosSemidef)
    (hu : gaussian v ⊙ Γ ≤ 1 + weightKernel (fun i => Real.exp (r i)) ⊙ (η • 1)) :
    Γ ≤ diagonal (fun i => ((Real.exp (featureSq (v i) / 2) * (1 + Real.exp (2*r i)*η) : ℝ) : ℂ)) := by
  let z := vacuum v
  have hz (i : ι) : z i ≠ 0 := (Real.exp_pos _).ne'
  have h₀ : vacuumKernel v ⊙ Γ ≤ gaussian v ⊙ Γ := by
    apply Matrix.le_iff.mpr
    convert (gaussian_sub_vacuum_psd v).hadamard hΓ using 1
    ext i j
    simp [Matrix.hadamard_apply, sub_mul]
  have ht := schurMono (weightKernel_psd (fun i => (z i)⁻¹)) (h₀.trans hu)
  convert ht using 1
  · ext i j
    simp only [Matrix.hadamard_apply, weightKernel, vacuumKernel, Matrix.of_apply, Complex.ofReal_inv, z]
    field_simp [show ∀ k, (vacuum v k : ℂ) ≠ 0 by exact_mod_cast hz]
  · ext i j
    by_cases h : i = j
    · subst j
      have he : (z i)⁻¹ * (z i)⁻¹ = Real.exp (featureSq (v i) / 2) := by
        simp only [z, vacuum, ← Real.exp_neg, ← Real.exp_add]
        congr 1
        ring
      have hr : Real.exp (r i) * Real.exp (r i) = Real.exp (2*r i) := by
        rw [← Real.exp_add, two_mul]
      simp only [Matrix.hadamard_apply, Matrix.diagonal_apply_eq, Matrix.add_apply,
        Matrix.one_apply_eq, Matrix.smul_apply, Complex.real_smul, weightKernel, Matrix.of_apply]
      rw [← he, ← hr]
      push_cast
      ring
    · simp [h, weightKernel, Matrix.hadamard_apply]

set_option maxHeartbeats 800000 in
/-- Full opposite-spin ODLRO spectrum bound for the normalized Jastrow product state.
References may be arbitrary amplitudes on occupation configurations, including
the zero extensions of arbitrary fixed-number sector vectors. -/
theorem general {V : ℕ} (p q : Fin V → κ → ℝ) (R U : Matrix (Fin V) (Fin V) ℝ)
    (hU : ∀ a b, U a b = featureDot (p a) (q b) + R a b) (up dn : Config V → ℂ) :
    0 ≤ pairDM (jastrow U up dn) ∧
    pairDM (jastrow U up dn) ≤ diagonal (fun i : Fin V × Fin V =>
      ((Real.exp (featureSq (fun k => p i.1 k + q i.2 k) / 2) *
        (1 + Real.exp (2 * R i.1 i.2) *
          (2 * ‖residualW R‖ + residualSize (residualW R)^2)) : ℝ) : ℂ)) := by
  let Γ := pairDM (jastrow U up dn)
  let ψ := jastrow U up (fun Y => star (dn Y))
  let G := upDM ψ
  let T := particleHoleDM ψ
  let v (i : Fin V × Fin V) (k : κ) := p i.1 k + q i.2 k
  let v' (i : Fin V × Fin V) (k : κ) := p i.1 k - q i.2 k
  let S := gaussian v' ⊙ T
  let E := weightKernel (fun i : Fin V × Fin V => Real.exp (R i.1 i.2))
  let W := residualW R
  let η := 2 * ‖W‖ + residualSize W ^ 2
  let Z := (Matrix.of fun (i j : Fin V × Fin V) =>
    (1 + (W i.1 j.2 : ℂ)) * (1 + (W j.1 i.2 : ℂ))) ⊙ S
  have hψ : psiMass ψ ≤ 1 := psiMass_jastrow_le_one _ _ _
  have hΓ : Γ.PosSemidef := pairDM_psd _
  refine ⟨hΓ.nonneg, remove_gaussian v (fun i => R i.1 i.2) η Γ hΓ ?_⟩
  have hGI : G ⊗ₖ (1 : Matrix (Fin V) (Fin V) ℂ) ≤ 1 := by
    apply Matrix.le_iff.mpr
    convert (one_sub_upDM_psd ψ hψ).kronecker (PosSemidef.one (n := Fin V) (R := ℂ)) using 1
    ext ⟨a,b⟩ ⟨c,d⟩
    by_cases h : b = d <;> simp [G, h, Matrix.one_apply, Prod.ext_iff, Matrix.kroneckerMap]
  have hk := schurMono (gaussian_psd v) hGI
  rw [unitSchur (gaussian_diag v)] at hk
  have hR : (η • 1 + Z).PosSemidef := residual_lower W S
    ((gaussian_psd v').hadamard (particleHoleDM_psd _))
    (fun a => block_schur_contract (gaussian_psd v') (gaussian_diag v') _ (one_sub_particleHole_row_psd ψ hψ a))
    (fun b => block_schur_contract (gaussian_psd v') (gaussian_diag v') _ (one_sub_particleHole_col_psd ψ hψ b))
  have hex : gaussian v ⊙ Γ + E ⊙ Z = gaussian v ⊙ (G ⊗ₖ (1 : Matrix (Fin V) (Fin V) ℂ)) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    have hf := feature_change p q (a,b) (c,d)
    let Δ := featureDot (p a) (q b) + featureDot (p c) (q d) -
      featureDot (p a) (q d) - featureDot (p c) (q b)
    change gaussian v (a,b) (c,d) * (Real.exp Δ : ℂ) = gaussian v' (a,b) (c,d) at hf
    have he : U a b + U c d - U a d - U c b = Δ + R a b + R c d + (-R a d) + (-R c b) := by
      simp only [hU, Δ]
      ring
    have hd : (Real.exp (U a b + U c d - U a d - U c b) : ℂ) *
        (if b=d then G a c else 0) = G a c * (1 : Matrix (Fin V) (Fin V) ℂ) b d := by
      by_cases h : b=d <;> simp [h, Matrix.one_apply]
    have hpair : Γ (a,b) (c,d) = (Real.exp (U a b + U c d - U a d - U c b) : ℂ) *
        ((if b=d then G a c else 0) - T (a,b) (c,d)) := companion_exchange U up dn a b c d
    simp only [Matrix.add_apply, Matrix.hadamard_apply, E, weightKernel,
      Matrix.of_apply, Z, S, Matrix.kroneckerMap_apply, W, residualW, Complex.ofReal_sub, Complex.ofReal_one]
    rw [hpair, mul_sub, hd, he]
    simp only [Real.exp_add, Complex.ofReal_mul]
    rw [← hf]
    ring
  apply Matrix.le_iff.mpr
  have hr := (weightKernel_psd (fun i : Fin V × Fin V => Real.exp (R i.1 i.2))).hadamard hR
  convert (Matrix.le_iff.mp hk).add hr using 1
  rw [← hex]
  ext i j
  simp [Matrix.hadamard_apply, E, Complex.real_smul]
  ring

end Renyi2
