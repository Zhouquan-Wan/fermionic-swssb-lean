import FermionDephasing.Proofs.Renyi2.NambuFilter
import FermionDephasing.Proofs.Renyi2.MatrixTail

/-! A Slater state and every diagonal filtering of it have block diagonal
Nambu covariance. Its normal block is the occupied one-body projection. -/
noncomputable section
open Matrix Renyi2 Renyi2.Slater
open scoped MatrixOrder ComplexOrder
namespace FermionDephasing.Proofs.Renyi2.Nambu
variable {V : ℕ}

private def normal (A : SiteMatrix (Mode V)) : SiteMatrix (Fin V) :=
  A.submatrix (fun i => (i,false)) (fun j => (j,false))

/-- A positive contraction whose particle block is a projection has no
particle-hole cross terms. The diagonal of A−A² bounds their squared row sum. -/
private theorem cross_zero {A : SiteMatrix (Mode V)} (hA : A.PosSemidef) (hle : A ≤ 1)
    (hp : normal A * normal A = normal A) (i j : Fin V) : A (i,false) (j,true) = 0 := by
  have h := Commute.mul_nonneg hA.nonneg (sub_nonneg.mpr hle)
    ((Commute.one_right A).sub_right (Commute.refl A))
  rw [Matrix.mul_sub,Matrix.mul_one] at h
  have hd := (h.posSemidef.diag_nonneg (i := (i,false)))
  have hm (k : Fin V) : A (i,false) (k,true) * A (k,true) (i,false) =
      (Complex.normSq (A (i,false) (k,true)) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self,← Complex.star_def,hA.isHermitian.apply (k,true) (i,false),mul_comm]
  have hn := congrArg (fun B : SiteMatrix (Fin V) => B i i) hp
  change (∑ k, A (i,false) (k,false) * A (k,false) (i,false)) = A (i,false) (i,false) at hn
  simp only [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,hm,
    Finset.sum_add_distrib,hn,← Complex.ofReal_sum] at hd
  have he := (Complex.nonneg_iff.mp hd).1
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re] at he
  have hs := Finset.single_le_sum (f := fun k : Fin V => Complex.normSq (A (i,false) (k,true)))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  apply Complex.normSq_eq_zero.mp
  linarith [Complex.normSq_nonneg (A (i,false) (j,true))]

private theorem normal_covariance (ψ : Config V → ℂ) : normal (covariance ψ) = oneBody ψ := by
  ext i j
  change covariance ψ (i,false) (j,false) = _
  simp [covariance_apply,oneBody_eq_expect,op,hop]

private theorem normal_entry (ψ : Config V → ℂ) (i j : Fin V) :
    covariance ψ (i,false) (j,false) = oneBody ψ i j :=
  congrArg (fun A : SiteMatrix (Fin V) => A i j) (normal_covariance ψ)

private theorem hole_entry (ψ : Config V → ℂ) (hn : mass ψ = 1) (i j : Fin V) :
    covariance ψ (i,true) (j,true) = (1 - (oneBody ψ)ᵀ) i j := by
  have h := congrArg (fun M : SiteMatrix (Mode V) => M (i,true) (j,true)) (complement_gram ψ)
  have he : ((complementColumns ψ)ᴴ * complementColumns ψ) (i,true) (j,true) =
      covariance ψ (j,false) (i,false) := by
    simp only [covariance,Matrix.mul_apply,conjTranspose_apply,complementColumns,flip,Bool.not_true,star_star,mul_comm]
  simp only [hn,Complex.ofReal_one,one_smul,Matrix.add_apply,he,normal_entry,Matrix.one_apply,
    Prod.mk.injEq,and_true] at h
  simpa [Matrix.one_apply] using eq_sub_of_add_eq h

theorem slater_cross_zero (ψ : Config V → ℂ) (hn : mass ψ = 1)
    (hp : oneBody ψ * oneBody ψ = oneBody ψ) (i j : Fin V) :
    covariance ψ (i,false) (j,true) = 0 := by
  apply cross_zero (covariance_psd ψ) _ _ i j
  · simpa [hn] using covariance_le_mass ψ
  · rwa [normal_covariance]

theorem gaussian_of_slater (ψ : Config V → ℂ) (hn : mass ψ = 1)
    (hp : oneBody ψ * oneBody ψ = oneBody ψ) : IsPureGaussian ψ := by
  have hz := slater_cross_zero ψ hn hp
  have hz' (i j : Fin V) : covariance ψ (i,true) (j,false) = 0 := by
    rw [← (covariance_psd ψ).isHermitian.apply (i,true) (j,false),hz,star_zero]
  have ht : (oneBody ψ)ᵀ * (oneBody ψ)ᵀ = (oneBody ψ)ᵀ := by
    simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose hp
  have hh : (1-(oneBody ψ)ᵀ) * (1-(oneBody ψ)ᵀ) = 1-(oneBody ψ)ᵀ := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,ht,sub_self,sub_zero]
  unfold IsPureGaussian
  ext ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;> simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,
    hz,hz',normal_entry,hole_entry _ hn,zero_mul,mul_zero,zero_add,add_zero,Finset.sum_const_zero]
  · exact congrArg (fun A : SiteMatrix (Fin V) => A i j) hp
  · exact congrArg (fun A : SiteMatrix (Fin V) => A i j) hh

theorem filtered_cross_zero (h : Fin V → ℝ) (ψ : Config V → ℂ) (hn : mass ψ = 1)
    (hp : oneBody ψ * oneBody ψ = oneBody ψ) (i j : Fin V) :
    filteredCovariance h ψ (i,false) (j,true) = 0 := by
  let W := siteDiag (halfWeight h)
  let M := sampleHoleMatrix h ψ
  let D := siteDiag (fun i => Real.exp (h i))
  have hW : W * W = D := by
    simp only [W,D,siteDiag,halfWeight,Matrix.diagonal_mul_diagonal,← Complex.ofReal_mul,
      ← Real.exp_add,add_halves]
  have hs : oneBody ψ * M = M := normalized_support h ψ hp
  have hid : M * D * M = M := by
    calc
      _ = (M * D * oneBody ψ) * M := by rw [Matrix.mul_assoc (M * D),hs]
      _ = M := by rw [show M * D * oneBody ψ = oneBody ψ from sample_occupied_identity h ψ hn hp,hs]
  have he : normal (filteredCovariance h ψ) = W*M*W := by
    have he' : normal (filteredCovariance h ψ) = (sampleMass h ψ)⁻¹ • oneBody (filterState (halfWeight h) ψ) := by
      ext i j
      change (sampleMass h ψ)⁻¹ • covariance _ (i,false) (j,false) = _
      rw [normal_entry]
      rfl
    rw [he',weighted_oneBody,← Matrix.smul_mul,← Matrix.mul_smul]
    rfl
  apply cross_zero (filteredCovariance_psd h ψ) (filteredCovariance_le_one h ψ hn) _ i j
  rw [he]
  calc
    _ = W * (M * (W*W) * M) * W := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW,hid]

end FermionDephasing.Proofs.Renyi2.Nambu
