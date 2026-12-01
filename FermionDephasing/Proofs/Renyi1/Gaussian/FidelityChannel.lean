import FermionDephasing.Proofs.Renyi1.Gaussian.PhaseChannel
import FermionDephasing.Proofs.Renyi1.Records
import QICLean.Channel.RectangularTraceNormContraction

/-! Root-fidelity monotonicity for the phase channel, including non-normalized
transition outputs. Written with rectangular purifications so it covers singular states. -/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace FermionDephasing.Proofs

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem rootFidelity_rect (ρ σ : Matrix n n ℂ) :
    rootFidelity ρ σ = rectangularTraceNorm (CFC.sqrt ρ * CFC.sqrt σ) := by
  rw [rootFidelity, ← rectangularTraceNorm_square, rectangularTraceNorm_reindex]

private theorem rootFidelity_grams {m : Type*} [Fintype m] [DecidableEq m]
    (L R : Matrix n m ℂ) (hm : Fintype.card n ≤ Fintype.card m) :
    rootFidelity (L * Lᴴ) (R * Rᴴ) = rectangularTraceNorm (Lᴴ * R) := by
  let P := CFC.sqrt (L * Lᴴ)
  let Q := CFC.sqrt (R * Rᴴ)
  have hP : Pᴴ = P := conjTranspose_cfc_sqrt _
  have hQ : Qᴴ = Q := conjTranspose_cfc_sqrt _
  have hL : L * Lᴴ = P * Pᴴ := by
    rw [hP]; exact (CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose L).nonneg).symm
  have hR : R * Rᴴ = Q * Qᴴ := by
    rw [hQ]; exact (CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose R).nonneg).symm
  obtain ⟨K, hK, hLK⟩ := exists_isIsometry_eq_mul_conjTranspose_of_mul_conjTranspose_eq L P hL hm
  obtain ⟨J, hJ, hRJ⟩ := exists_isIsometry_eq_mul_conjTranspose_of_mul_conjTranspose_eq R Q hR hm
  rw [rootFidelity_rect]
  change rectangularTraceNorm (P * Q) = _
  conv_rhs => rw [hLK, hRJ]
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hP, Matrix.mul_assoc] using
    (rectangularTraceNorm_isometry_sandwich (P * Q) K J hK hJ).symm

/-- Root fidelity against the unnormalized transitioned state, the identity in (S4). -/
theorem transition_rootFidelity {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (A : Matrix n n ℂ) :
    rootFidelity ρ (A * ρ * Aᴴ) = rectangularTraceNorm (CFC.sqrt ρ * A * CFC.sqrt ρ) := by
  let D := CFC.sqrt ρ
  have hs : D * D = ρ := CFC.sqrt_mul_sqrt_self _ hρ.nonneg
  have hd : Dᴴ = D := conjTranspose_cfc_sqrt _
  have h := rootFidelity_grams D (A * D) le_rfl
  have hprod : A * D * (A * D)ᴴ = A * ρ * Aᴴ := by
    rw [conjTranspose_mul, hd, ← hs]
    simp only [Matrix.mul_assoc]
  rwa [hprod, hd, hs, ← Matrix.mul_assoc D A D] at h

private def tagged (B L : Matrix n n ℂ) : Matrix n (n × n) ℂ :=
  fun i p => star (B p.2 i) * L i p.1

omit [DecidableEq n] in
private theorem tagged_gram (B L : Matrix n n ℂ) :
    tagged B L * (tagged B L)ᴴ = (Bᴴ * B).hadamard (L * Lᴴ) := by
  ext i j
  simp only [mul_apply, conjTranspose_apply, tagged, star_mul', star_star, hadamard_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [DecidableEq n] in
private theorem trace_tagged (B L R : Matrix n n ℂ) (hn : ∀ i, (Bᴴ * B) i i = 1) :
    partialTraceRight ((tagged B L)ᴴ * tagged B R) = Lᴴ * R := by
  ext a c
  simp only [partialTraceRight_apply, mul_apply, conjTranspose_apply, tagged, star_mul', star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (star (L i a) * R i c) * (Bᴴ * B) i i := by
      simp only [mul_apply, conjTranspose_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [hn, mul_one]

/-- Data processing for any positive Schur kernel with unit diagonal. -/
theorem rootFidelity_schur {K ρ σ : Matrix n n ℂ} (hK : K.PosSemidef)
    (hdiag : ∀ i, K i i = 1) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ≤ rootFidelity (K.hadamard ρ) (K.hadamard σ) := by
  let B := CFC.sqrt K
  let L := CFC.sqrt ρ
  let R := CFC.sqrt σ
  have hb : Bᴴ * B = K := by
    rw [show Bᴴ = B from conjTranspose_cfc_sqrt _]
    exact CFC.sqrt_mul_sqrt_self _ hK.nonneg
  have hl : L * Lᴴ = ρ := by
    rw [show Lᴴ = L from conjTranspose_cfc_sqrt _]
    exact CFC.sqrt_mul_sqrt_self _ hρ.nonneg
  have hr : R * Rᴴ = σ := by
    rw [show Rᴴ = R from conjTranspose_cfc_sqrt _]
    exact CFC.sqrt_mul_sqrt_self _ hσ.nonneg
  have hm : Fintype.card n ≤ Fintype.card (n × n) :=
    Fintype.card_le_of_injective (fun i : n => (i,i)) (fun _ _ h => congrArg Prod.fst h)
  have h := rootFidelity_grams (tagged B L) (tagged B R) hm
  rw [tagged_gram, tagged_gram, hb, hl, hr] at h
  rw [h, rootFidelity_rect]
  have hc := rectangularTraceNorm_partialTraceRight_le ((tagged B L)ᴴ * tagged B R)
  rwa [trace_tagged B L R (fun i => hb ▸ hdiag i), show Lᴴ = L from conjTranspose_cfc_sqrt _] at hc

/-- Step 2 of Theorem S1. Increasing the covariance increases the fidelity of
any elementary transition with a fixed vector of phase-charge increments. -/
theorem fidelity_mono_covariance {k : Type*} [Fintype k] [DecidableEq k]
    (q : n → k → ℝ) {Γ T : Matrix k k ℝ} (hΓ : Γ.PosSemidef) (hT : Γ ≤ T)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) {A : Matrix n n ℂ} (hA : FixedChargeShift q A) :
    let F := fun σ : Matrix n n ℂ => rectangularTraceNorm (CFC.sqrt σ * A * CFC.sqrt σ)
    F (phaseChannel q Γ ρ) ≤ F (phaseChannel q T ρ) := by
  let σ := phaseChannel q Γ ρ
  let Δ := T - Γ
  have hσ : σ.PosSemidef := phaseChannel_psd q hΓ hρ
  have hΔ : Δ.PosSemidef := nonneg_iff_posSemidef.mp (sub_nonneg.mpr hT)
  have hsum : Γ + Δ = T := by dsimp [Δ]; abel
  have hcomp : phaseChannel q Δ σ = phaseChannel q T ρ := by
    rw [← hsum, phaseChannel_add]
  have h := rootFidelity_schur (phaseKernel_psd q hΔ) (phaseKernel_diag q Δ) hσ
    (hσ.mul_mul_conjTranspose_same A)
  change rootFidelity σ (A * σ * Aᴴ) ≤ rootFidelity (phaseChannel q Δ σ)
    (phaseChannel q Δ (A * σ * Aᴴ)) at h
  rwa [phaseChannel_transition q Δ hA, hcomp, transition_rootFidelity hσ,
    transition_rootFidelity (phaseChannel_psd q (nonneg_iff_posSemidef.mp (hΓ.nonneg.trans hT)) hρ)] at h

end FermionDephasing.Proofs
