import QICLean.Analysis.HermitianDilation
import QICLean.Analysis.MatrixSqrt


open Matrix
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section
namespace Renyi2

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

omit [Fintype τ] [DecidableEq τ] in
theorem schurMono {A B K : Matrix τ τ ℂ} (hK : K.PosSemidef) (h : A ≤ B) :
    K ⊙ A ≤ K ⊙ B := by
  have hp := hK.hadamard (Matrix.le_iff.mp h)
  apply Matrix.le_iff.mpr
  convert hp using 1
  ext i j
  simp [Matrix.hadamard_apply, mul_sub]

omit [Fintype τ] in
theorem unitSchur {K : Matrix τ τ ℂ} (hd : ∀ i, K i i = 1) : K ⊙ 1 = 1 := by
  ext i j
  by_cases hij : i=j <;> simp [Matrix.hadamard_apply, Matrix.one_apply, hij, hd]

/-- Identity kernel pulled back along one index of the pair. -/
private def sameIndex (x : τ → ι) : Matrix τ τ ℂ := (1 : Matrix ι ι ℂ).submatrix x x

omit [DecidableEq τ] in
/-- The sum of the two linear crossed entries is bounded below by the
negative row and column identity kernels times the operator norm. -/
private theorem linearKernel_psd (W : Matrix ι ι ℝ) (x y : τ → ι) :
    ((‖W.map Complex.ofReal‖ : ℝ) • (sameIndex x + sameIndex y) +
      (Matrix.of fun i j => (W (x i) (y j) : ℂ) + W (x j) (y i))).PosSemidef := by
  let C := W.map Complex.ofReal
  let H := hermitianDilation C
  have h := IsSelfAdjoint.neg_algebraMap_norm_le_self H (isHermitian_hermitianDilation C)
  have hs : ((‖C‖ : ℝ) • (1 : Matrix (ι ⊕ ι) _ ℂ) + H).PosSemidef := by
    simpa [Matrix.le_iff, Algebra.algebraMap_eq_smul_one, H, norm_hermitianDilation, add_comm] using h
  let D : Matrix (ι ⊕ ι) τ ℂ := Matrix.of fun a i => Sum.elim (fun k => if k = x i then 1 else 0)
    (fun k => if k = y i then 1 else 0) a
  convert hs.conjTranspose_mul_mul_same D using 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp [D, H, C, hermitianDilation, sameIndex, Fintype.sum_sum_type,
    Matrix.one_apply, Matrix.conjTranspose_apply, mul_ite, ite_mul,
    Finset.sum_add_distrib, Complex.real_smul, add_mul, Matrix.submatrix, eq_comm]
  split_ifs <;> ring

private def columnGram (W : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  (W.map Complex.ofReal)ᴴ * W.map Complex.ofReal

omit [DecidableEq ι] in
private theorem columnGram_apply (W : Matrix ι ι ℝ) (b d : ι) :
    columnGram W b d = ∑ k, (W k b : ℂ) * W k d := by simp [columnGram, Matrix.mul_apply]

omit [DecidableEq τ] in
/-- The quadratic crossed term has a positive completion. It is half the
Gram matrix of e_a ⊗ W_b + W_b ⊗ e_a. -/
private theorem quadraticKernel_psd (W : Matrix ι ι ℝ) (x y : τ → ι) :
    (sameIndex x ⊙ (columnGram W).submatrix y y +
      (Matrix.of fun i j => (W (x i) (y j) : ℂ) * W (x j) (y i))).PosSemidef := by
  let F : Matrix (ι × ι) τ ℂ := Matrix.of fun k i => if k.1 = x i then W k.2 (y i) else 0
  let D : Matrix (ι × ι) τ ℂ := Matrix.of fun k i => F k.swap i
  have h11 : Fᴴ * F = sameIndex x ⊙ (columnGram W).submatrix y y := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    simp [F, sameIndex, Matrix.hadamard_apply,
      columnGram_apply, Matrix.one_apply, Matrix.submatrix, ite_mul, mul_ite, eq_comm]
    all_goals split_ifs <;> simp_all
  have h22 : Dᴴ * D = Fᴴ * F := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, D, Matrix.of_apply, Prod.swap_prod_mk]
    rw [Finset.sum_comm]
  have h12 : Fᴴ * D = (Matrix.of fun i j => (W (x i) (y j) : ℂ) * W (x j) (y i)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    simp [D, F, apply_ite, mul_comm]
  have h21 : Dᴴ * F = Fᴴ * D := by
    rw [← conjTranspose_conjTranspose F, ← conjTranspose_mul, conjTranspose_conjTranspose,
      h12]
    ext i j
    simp [Matrix.conjTranspose_apply, mul_comm]
  have hp := (posSemidef_conjTranspose_mul_self (F+D)).smul (by norm_num : 0 ≤ (1/2:ℝ))
  rwa [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h22, h21, h11, h12,
    show ∀ A B : Matrix τ τ ℂ, (1/2:ℝ) • (A + B + (B + A)) = A+B by
      intro A B; module] at hp

private theorem sameIndex_bound (S : Matrix (ι × ι) (ι × ι) ℂ)
    (hf : ∀ a, S.submatrix (fun b => (a,b)) (fun b => (a,b)) ≤ 1) :
    sameIndex Prod.fst ⊙ S ≤ 1 := by
  let blocks (a : ι) := 1 - S.submatrix (fun b => (a,b)) (fun b => (a,b))
  have hb : (blockDiagonal blocks).PosSemidef := by
    rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
    exact (PosSemidef.blockDiagonal' blocks (fun a => Matrix.le_iff.mp (hf a))).submatrix _
  apply Matrix.le_iff.mpr
  convert hb.submatrix Prod.swap using 1
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases h : a=c <;> simp [h, blocks, sameIndex, Matrix.hadamard_apply, Matrix.one_apply,
    Matrix.blockDiagonal_apply, Matrix.submatrix, Prod.ext_iff]

def columnSize (W : Matrix ι ι ℝ) : ℝ :=
  ‖fun b => (WithLp.toLp 2 (fun a => W a b) : EuclideanSpace ℝ ι)‖

def residualSize (W : Matrix ι ι ℝ) : ℝ := min (columnSize W) (columnSize Wᵀ)

omit [DecidableEq ι] in
private theorem columnGram_diag_le (W : Matrix ι ι ℝ) (b : ι) :
    columnGram W b b ≤ ((columnSize W)^2 : ℝ) := by
  have h := norm_le_pi_norm (fun b => (WithLp.toLp 2 (fun a => W a b) : EuclideanSpace ℝ ι)) b
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.norm_sq_eq] at hs
  simp only [Real.norm_eq_abs, sq_abs] at hs
  rw [columnGram_apply]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.real_le_real]
  exact_mod_cast (by simpa [columnSize, pow_two] using hs :
    ∑ a, W a b * W a b ≤ columnSize W ^ 2)

private def linearCross (W : Matrix ι ι ℝ) (x y : τ → ι) : Matrix τ τ ℂ :=
  Matrix.of fun i j => (W (x i) (y j) : ℂ) + W (x j) (y i)

private def quadraticCross (W : Matrix ι ι ℝ) (x y : τ → ι) : Matrix τ τ ℂ :=
  Matrix.of fun i j => (W (x i) (y j) : ℂ) * W (x j) (y i)

private theorem linear_lower (W : Matrix ι ι ℝ) (x y : τ → ι) (S : Matrix τ τ ℂ)
    (hS : S.PosSemidef) (hx : sameIndex x ⊙ S ≤ 1) (hy : sameIndex y ⊙ S ≤ 1) :
    ((2 * ‖W.map Complex.ofReal‖) • (1 : Matrix τ τ ℂ) + linearCross W x y ⊙ S).PosSemidef := by
  have h := (linearKernel_psd W x y).hadamard hS
  have hc := (Matrix.le_iff.mp (add_le_add hx hy)).smul (norm_nonneg (W.map Complex.ofReal))
  convert hc.add h using 1
  ext i j
  simp [Matrix.hadamard_apply, Complex.real_smul, linearCross]
  ring

private theorem quadratic_lower (W : Matrix ι ι ℝ) (x y : τ → ι) (S : Matrix τ τ ℂ)
    (hS : S.PosSemidef) (hx : sameIndex x ⊙ S ≤ 1) :
    ((columnSize W)^2 • (1 : Matrix τ τ ℂ) + quadraticCross W x y ⊙ S).PosSemidef := by
  let G := (columnGram W).submatrix y y
  have hG : G.PosSemidef := (posSemidef_conjTranspose_mul_self _).submatrix _
  have hh := (quadraticKernel_psd W x y).hadamard hS
  have hm := Matrix.le_iff.mp (schurMono hG hx)
  have hd : ((columnSize W)^2 • (1 : Matrix τ τ ℂ) - G ⊙ 1).PosSemidef := by
    convert Matrix.PosSemidef.diagonal (d := fun i : τ => (((columnSize W)^2 : ℝ) : ℂ) - G i i)
      (fun i => sub_nonneg.mpr (columnGram_diag_le W (y i))) using 1
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.hadamard_apply, Complex.real_smul]
  convert (hd.add hm).add hh using 1
  ext i j
  simp [G, Matrix.hadamard_apply, Complex.real_smul, quadraticCross]
  ring

private theorem sameIndex_snd_bound (S : Matrix (ι × ι) (ι × ι) ℂ)
    (hf : ∀ d, S.submatrix (fun a => (a,d)) (fun a => (a,d)) ≤ 1) :
    sameIndex Prod.snd ⊙ S ≤ 1 := by
  have h := sameIndex_bound (S.submatrix Prod.swap Prod.swap) (fun d => hf d)
  have hp := (Matrix.le_iff.mp h).submatrix Prod.swap
  apply Matrix.le_iff.mpr
  convert hp using 1
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [sameIndex, Matrix.hadamard_apply, Matrix.one_apply, Prod.ext_iff, and_comm]

/-- Complexifying a real residual preserves its Euclidean operator norm. -/
private theorem norm_complexification (W : Matrix ι ι ℝ) : ‖W.map Complex.ofReal‖ = ‖W‖ := by
  apply le_antisymm
  · refine l2_opNorm_le_of_sum_norm_sq_le _ (norm_nonneg _) fun x => ?_
    have hr := sum_norm_sq_mulVec_le W (fun i => (x i).re)
    have hi := sum_norm_sq_mulVec_le W (fun i => (x i).im)
    have he (k : ι) : ‖(W.map Complex.ofReal *ᵥ x) k‖ ^ 2 =
        ‖(W *ᵥ fun i => (x i).re) k‖ ^ 2 + ‖(W *ᵥ fun i => (x i).im) k‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [ Matrix.mulVec, dotProduct,
        Complex.re_sum, Complex.im_sum, pow_two, abs_mul_abs_self]
    have hx (k : ι) : ‖x k‖ ^ 2 = ‖(x k).re‖ ^ 2 + ‖(x k).im‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [ pow_two, abs_mul_abs_self]
    simp_rw [he, hx, Finset.sum_add_distrib, mul_add]
    exact add_le_add hr hi
  · refine l2_opNorm_le_of_sum_norm_sq_le _ (norm_nonneg _) fun x => ?_
    have h := sum_norm_sq_mulVec_le (W.map Complex.ofReal) (fun i => (x i : ℂ))
    simpa [Matrix.mulVec, dotProduct, ← Complex.ofReal_mul, ← Complex.ofReal_sum] using h

/-- Lower bound for the residual crossed kernel after Schur multiplication.
The same quadratic term is completed to a Gram matrix in either index. -/
theorem residual_lower (W : Matrix ι ι ℝ) (S : Matrix (ι × ι) (ι × ι) ℂ)
    (hS : S.PosSemidef) (hrow : ∀ a, S.submatrix (Prod.mk a) (Prod.mk a) ≤ 1)
    (hcol : ∀ b, S.submatrix (fun a => (a,b)) (fun a => (a,b)) ≤ 1) :
    ((2 * ‖W‖ + (residualSize W)^2) • 1 +
      (Matrix.of fun (i j : ι × ι) => (1 + (W i.1 j.2 : ℂ)) * (1 + (W j.1 i.2 : ℂ))) ⊙ S).PosSemidef := by
  rw [← norm_complexification W]
  have hr := sameIndex_bound S hrow
  have hc := sameIndex_snd_bound S hcol
  have hl := linear_lower W _ _ S hS hr hc
  have hq : ((residualSize W)^2 • (1 : Matrix (ι × ι) _ ℂ) +
      quadraticCross W Prod.fst Prod.snd ⊙ S).PosSemidef := by
    rcases le_total (columnSize W) (columnSize Wᵀ) with h | h
    · simpa [residualSize, min_eq_left h] using quadratic_lower W _ _ S hS hr
    · rw [residualSize, min_eq_right h]
      convert quadratic_lower Wᵀ Prod.snd Prod.fst S hS hc using 1
      ext i j
      simp [quadraticCross, Matrix.hadamard_apply, mul_comm]
  convert (hl.add hq).add hS using 1
  ext i j
  simp [Matrix.hadamard_apply, Complex.real_smul, quadraticCross, linearCross]
  ring

end Renyi2
