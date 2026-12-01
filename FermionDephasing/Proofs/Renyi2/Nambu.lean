import FermionDephasing.Proofs.Renyi2.FilteredProjector

/-! The physical Nambu two-point matrix of a Fock vector. Its two Gram
matrices add to the norm times the identity, by the canonical anticommutators. -/

noncomputable section
open Matrix Renyi2 Renyi2.Slater
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace FermionDephasing.Proofs.Renyi2.Nambu

abbrev Mode (V : ℕ) := Fin V × Bool
variable {V : ℕ}

/-- The ordered Nambu doublet is `(cᵢ,cᵢ†)`. -/
def op (a : Mode V) : Matrix (Config V) (Config V) ℂ :=
  if a.2 then (annih a.1)ᴴ else annih a.1

def flip (a : Mode V) : Mode V := (a.1,!a.2)

theorem op_flip (a : Mode V) : op (flip a) = (op a)ᴴ := by
  rcases a with ⟨i,_ | _⟩ <;> simp [op,flip]

theorem op_car (a b : Mode V) :
    (op a)ᴴ * op b + op b * (op a)ᴴ = if a = b then 1 else 0 := by
  rcases a with ⟨i,_ | _⟩ <;> rcases b with ⟨j,_ | _⟩
  · simpa [op,add_comm,eq_comm] using mixedCAR j i
  · simp [op,creationCAR]
  · simp [op,annihCAR]
  · simp [op,mixedCAR]

/-- Columns of physical vectors χₐ|ψ⟩. -/
def columns (ψ : Config V → ℂ) : Matrix (Config V) (Mode V) ℂ :=
  fun X a => (op a * ket ψ) X ()

def covariance (ψ : Config V → ℂ) := (columns ψ)ᴴ * columns ψ

def complementColumns (ψ : Config V → ℂ) : Matrix (Config V) (Mode V) ℂ :=
  fun X a => star (columns ψ X (flip a))

theorem covariance_apply (ψ : Config V → ℂ) (a b : Mode V) :
    covariance ψ a b = expect ψ ((op a)ᴴ * op b) := by
  change ((op a * ket ψ)ᴴ * (op b * ket ψ)) () () = _
  simp only [expect,conjTranspose_mul,Matrix.mul_assoc]

theorem complement_gram (ψ : Config V → ℂ) :
    covariance ψ + (complementColumns ψ)ᴴ * complementColumns ψ = (mass ψ : ℂ) • 1 := by
  classical
  have he (a b : Mode V) :
      ((complementColumns ψ)ᴴ * complementColumns ψ) a b = covariance ψ (flip b) (flip a) := by
    simp only [covariance,Matrix.mul_apply,conjTranspose_apply,complementColumns,star_star,mul_comm]
  have ha (A B : Matrix (Config V) (Config V) ℂ) :
      expect ψ (A + B) = expect ψ A + expect ψ B := by simp [expect,Matrix.mul_add,Matrix.add_mul]
  ext a b
  simp only [Matrix.add_apply,he,covariance_apply,op_flip,conjTranspose_conjTranspose,← ha,op_car]
  by_cases h : a = b
  · subst b; simp [expect_one,mass]
  · simp [h,expect]

theorem covariance_psd (ψ : Config V → ℂ) : (covariance ψ).PosSemidef :=
  posSemidef_conjTranspose_mul_self _

/-- For a normalized pure Gaussian, the generalized one-particle density
matrix is a projection. This characterization allows anomalous correlations. -/
def IsPureGaussian (ψ : Config V → ℂ) : Prop := covariance ψ * covariance ψ = covariance ψ

theorem columns_support (ψ : Config V → ℂ) (hp : IsPureGaussian ψ) :
    columns ψ * covariance ψ = columns ψ := by
  have he : covariance ψ * (1 - covariance ψ) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,hp,sub_self]
  have hz := (conjTranspose_mul_self_mul_eq_zero (columns ψ) _).mp he
  rwa [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero,eq_comm] at hz

theorem complement_zero (ψ : Config V → ℂ) (hn : mass ψ = 1) (hp : IsPureGaussian ψ) :
    complementColumns ψ * covariance ψ = 0 := by
  apply (conjTranspose_mul_self_mul_eq_zero _ _).mp
  have h := complement_gram ψ
  rw [hn] at h
  have he : (complementColumns ψ)ᴴ * complementColumns ψ = 1 - covariance ψ := by
    simpa only [Complex.ofReal_one,one_smul] using eq_sub_of_add_eq' h
  rw [he,Matrix.sub_mul,Matrix.one_mul,hp,sub_self]

/-- Opposite diagonal actions on a particle and a hole. -/
def fieldWeight (h : Fin V → ℝ) (a : Mode V) : ℝ :=
  Real.exp ((if a.2 then -(h a.1) else h a.1) / 2)

def weight (h : Fin V → ℝ) : Matrix (Mode V) (Mode V) ℂ :=
  diagonal (fun a => (fieldWeight h a : ℂ))

def fockWeight (h : Fin V → ℝ) : Matrix (Config V) (Config V) ℂ :=
  diagonal fun X => (Real.exp (fieldEnergy h X / 2) : ℂ)

theorem weight_star (h : Fin V → ℝ) : (weight h)ᴴ = weight h := by
  simp [weight,diagonal_conjTranspose]

theorem weight_inv (h : Fin V → ℝ) : weight (-h) * weight h = 1 := by
  simp only [weight,diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext ⟨i,b⟩
  cases b <;> simp [fieldWeight,← Complex.exp_add,← add_div]

theorem weight_mul_inv (h : Fin V → ℝ) : weight h * weight (-h) = 1 := by
  simpa using weight_inv (-h)

private theorem filter_entry (h : Fin V → ℝ) (ψ : Config V → ℂ) (X : Config V) :
    filterState (halfWeight h) ψ X = (Real.exp (fieldEnergy h X / 2) : ℂ) * ψ X := by
  simp [filterState,halfWeight,fieldEnergy,Finset.sum_div,Real.exp_sum,Complex.ofReal_prod]

theorem columns_false (ψ : Config V → ℂ) (X : Config V) (i : Fin V) :
    columns ψ X (i,false) = lower i ψ X := congrFun (annih_mulVec i ψ) X

theorem columns_true (ψ : Config V → ℂ) (X : Config V) (i : Fin V) :
    columns ψ X (i,true) = raise i ψ X := congrFun (adjoint_annih_mulVec i ψ) X

theorem columns_filter (h : Fin V → ℝ) (ψ : Config V → ℂ) :
    columns (filterState (halfWeight h) ψ) = fockWeight h * columns ψ * weight h := by
  ext X a
  simp only [weight,fockWeight,mul_diagonal,diagonal_mul]
  rcases a with ⟨i,_ | _⟩
  · rw [columns_false,columns_false]
    change lower i (filterState (halfWeight h) ψ) X = (Real.exp (fieldEnergy h X/2) : ℂ) *
      lower i ψ X * (Real.exp (h i/2) : ℂ)
    by_cases hi : i ∈ X
    · simp [lower,hi]
    · simp [lower,hi,filter_entry,fieldEnergy,add_div,Real.exp_add]; ring
  · rw [columns_true,columns_true]
    change raise i (filterState (halfWeight h) ψ) X = (Real.exp (fieldEnergy h X/2) : ℂ) *
      raise i ψ X * (Real.exp (-h i/2) : ℂ)
    by_cases hi : i ∈ X
    · have hx : fieldEnergy h X = h i + fieldEnergy h (X.erase i) :=
        (Finset.add_sum_erase _ _ hi).symm
      simp only [raise,hi,ite_true,filter_entry,hx,add_div,Real.exp_add,Complex.ofReal_mul]
      rw [neg_div,Real.exp_neg,Complex.ofReal_inv]
      have hn : (Real.exp (h i/2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
      field_simp
    · simp [raise,hi]

theorem complement_filter (h : Fin V → ℝ) (ψ : Config V → ℂ) :
    complementColumns (filterState (halfWeight h) ψ) =
      fockWeight h * complementColumns ψ * weight (-h) := by
  ext X a
  simp only [complementColumns,columns_filter,fockWeight,weight,mul_diagonal,diagonal_mul,
    star_mul,Complex.star_def,Complex.conj_ofReal]
  rcases a with ⟨i,_ | _⟩ <;> simp [flip,fieldWeight] <;> ring

/-- The Nambu matrix of the normalized filtered state. -/
def filteredCovariance (h : Fin V → ℝ) (ψ : Config V → ℂ) :=
  (sampleMass h ψ)⁻¹ • covariance (filterState (halfWeight h) ψ)

end FermionDephasing.Proofs.Renyi2.Nambu
