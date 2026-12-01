import FermionDephasing.Proofs.Renyi2.NambuLaw
import FermionDephasing.Proofs.Renyi2.LatticeModes

/-! Summing a Nambu block restores the physical normalization by the number
of modes. The bare off-site block contains the normal and anomalous amplitudes. -/
noncomputable section
open Matrix Renyi2 Renyi2.Slater
open scoped Matrix MatrixOrder ComplexOrder
namespace FermionDephasing.Proofs.Renyi2.Nambu

variable {V : ℕ}

def blockWeight (A : SiteMatrix (Mode V)) (i j : Fin V) : ℝ :=
  ∑ p : Bool × Bool, ‖A (i,p.1) (j,p.2)‖^2

def bareWeight (ψ : Config V → ℂ) (i j : Fin V) : ℝ :=
  ‖expect ψ ((annih i)ᴴ * annih j)‖^2 + ‖expect ψ (annih i * annih j)‖^2

theorem block_exterior (D : Fin V → Fin V → ℕ) (R : ℕ) (A : SiteMatrix (Mode V)) :
    finiteExterior D R (blockWeight A) = 2 * tailNorm (fun a b => D a.1 b.1) R A^2 := by
  have he (i j : Fin V) : (if R < D i j then blockWeight A i j else 0) =
      ∑ u : Bool, ∑ v : Bool, if R < D i j then ‖A (i,u) (j,v)‖^2 else 0 := by
    by_cases h : R < D i j <;> simp [h,blockWeight,Fintype.sum_prod_type]
  simp only [finiteExterior,he,_root_.Renyi2.tailNorm_sq,Fintype.sum_prod_type,
    Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  conv_rhs => enter [2,1,2,i]; rw [Finset.sum_comm]
  ring

theorem exterior_congr {ι : Type*} [Fintype ι] (D : ι → ι → ℕ) (hD : ∀ i, D i i = 0) (R : ℕ)
    {f g : ι → ι → ℝ} (h : ∀ i j, i ≠ j → f i j = g i j) :
    finiteExterior D R f = finiteExterior D R g := by
  unfold finiteExterior
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : i = j
  · simp [he,hD]
  · rw [h i j he]

theorem exterior_smul {ι : Type*} [Fintype ι] (D : ι → ι → ℕ) (R : ℕ) (c : ℝ) (f : ι → ι → ℝ) :
    finiteExterior D R (fun i j => c * f i j) = c * finiteExterior D R f := by
  simp only [finiteExterior,mul_div_assoc',Finset.mul_sum,mul_ite,mul_zero]

theorem flip_norm (ψ : Config V → ℂ) (a b : Mode V) (hab : a ≠ b) :
    ‖covariance ψ (flip a) (flip b)‖ = ‖covariance ψ a b‖ := by
  have h := congrArg (fun A : Matrix (Mode V) (Mode V) ℂ => A a b) (complement_gram ψ)
  have hk : ((complementColumns ψ)ᴴ * complementColumns ψ) a b =
      covariance ψ (flip b) (flip a) := by
    simp only [covariance,Matrix.mul_apply,conjTranspose_apply,complementColumns,star_star,mul_comm]
  simp only [Matrix.add_apply,hk,Matrix.smul_apply,Matrix.one_apply_ne (α := ℂ) hab,smul_zero] at h
  have he := (covariance_psd ψ).isHermitian.apply (flip a) (flip b)
  have hf : ‖covariance ψ (flip a) (flip b)‖ = ‖covariance ψ (flip b) (flip a)‖ := by
    rw [← he,norm_star]
  rw [hf,eq_neg_of_add_eq_zero_right h,norm_neg]

theorem block_normal_anomalous (ψ : Config V → ℂ) {i j : Fin V} (hij : i ≠ j) :
    blockWeight (covariance ψ) i j = 2 * bareWeight ψ i j := by
  have h₁ := flip_norm ψ (i,false) (j,false) (fun h => hij (congrArg Prod.fst h))
  have h₂ := flip_norm ψ (i,true) (j,false) (fun h => hij (congrArg Prod.fst h))
  simp only [flip,Bool.not_false,Bool.not_true] at h₁ h₂
  simp only [blockWeight,Fintype.sum_prod_type,Fintype.sum_bool,h₁,h₂]
  simp only [covariance_apply,op,Bool.false_eq_true,ite_false,ite_true,
    conjTranspose_conjTranspose,bareWeight]
  ring

/-- The doubled dimension cancels the factor two from the four off-site
Nambu entries. -/
theorem bare_exterior (D : Fin V → Fin V → ℕ) (hD : ∀ i, D i i = 0) (R : ℕ) (ψ : Config V → ℂ) :
    finiteExterior D R (bareWeight ψ) = tailNorm (fun a b => D a.1 b.1) R (covariance ψ)^2 := by
  have h := exterior_congr D hD R (fun i j hij => block_normal_anomalous ψ hij)
  rw [block_exterior,exterior_smul] at h
  linarith

end FermionDephasing.Proofs.Renyi2.Nambu
