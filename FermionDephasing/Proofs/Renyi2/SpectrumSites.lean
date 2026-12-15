import FermionDephasing.Proofs.Renyi2.SpectrumKernel
import FermionDephasing.Proofs.Renyi2.SiteOptimization
import FermionDephasing.Proofs.Renyi1.ProductRecords

/-! Splitting the doubled occupation distribution at one site gives four weights.
Gram products on the spectator space bound the weight of unequal occupations. -/
noncomputable section
open Renyi2 Finset
namespace FermionDephasing.Proofs.Renyi2Spectrum

variable {V : ℕ}

private def spectatorKernel (κ : ℝ) (i : Fin V) (X Y : Config V) :=
  ∏ k ∈ univ.erase i, if Renyi1.bits X k = Renyi1.bits Y k then (1 : ℝ) else κ

private theorem kernel_split (κ : ℝ) (i : Fin V) (X Y : Config V) :
    siteKernel κ X Y = (if Renyi1.bits X i = Renyi1.bits Y i then 1 else κ) * spectatorKernel κ i X Y := by
  have h : siteKernel κ X Y = ∏ k, if Renyi1.bits X k = Renyi1.bits Y k then (1:ℝ) else κ := by
    rw [Finset.prod_ite]
    simp only [prod_const_one, one_mul, prod_const, siteKernel]
    congr 1
    congr 1
    ext k
    simp [Renyi1.bits, Finset.mem_symmDiff]
    tauto
  rw [h]
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

private def cut (ψ : Config V → ℂ) (i : Fin V) (a : Bool) (X : Config V) : ℝ :=
  if Renyi1.bits X i = a then Complex.normSq (ψ X) else 0

private def siteGram (κ : ℝ) (ψ : Config V → ℂ) (i : Fin V) (a b : Bool) : ℝ :=
  ∑ X, ∑ Y, spectatorKernel κ i X Y * cut ψ i a X * cut ψ i b Y

private theorem gram_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (ψ : Config V → ℂ) (i : Fin V) (a b : Bool) :
    0 ≤ siteGram κ ψ i a b := by
  apply Finset.sum_nonneg
  intro X _
  apply Finset.sum_nonneg
  intro Y _
  have hn (b : Bool) (Z : Config V) : 0 ≤ cut ψ i b Z := by
    unfold cut; split
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun _ _ => by split <;> positivity)) (hn _ _)) (hn _ _)

private def recordCut (κ : ℝ) (ψ : Config V → ℂ) (i : Fin V) (a : Bool)
    (s : Renyi1.Register ((univ.erase i).toList.length)) :=
  ∑ X, cut ψ i a X * Renyi1.recordVec κ (univ.erase i).toList X s

private theorem gram_eq_inner {κ : ℝ} (hκ : 0 ≤ κ) (h1 : κ ≤ 1)
    (ψ : Config V → ℂ) (i : Fin V) (a b : Bool) :
    siteGram κ ψ i a b = ∑ s, recordCut κ ψ i a s * recordCut κ ψ i b s := by
  let L := (univ.erase i).toList
  have hgram (X Y : Config V) : spectatorKernel κ i X Y =
      ∑ s, Renyi1.recordVec κ L X s * Renyi1.recordVec κ L Y s := by
    rw [Renyi1.recordVec_gram _ hκ h1]
    simp only [spectatorKernel, L, Finset.prod_map_toList]
  simp only [siteGram, recordCut, hgram, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro Y _
  dsimp [L]
  ring

private theorem gram_symm {κ : ℝ} (hκ : 0 ≤ κ) (h1 : κ ≤ 1)
    (ψ : Config V → ℂ) (i : Fin V) :
    siteGram κ ψ i false true = siteGram κ ψ i true false := by
  simp only [gram_eq_inner hκ h1]
  simp_rw [mul_comm]

private theorem gram_cs {κ : ℝ} (hκ : 0 ≤ κ) (h1 : κ ≤ 1) (ψ : Config V → ℂ) (i : Fin V) :
    siteGram κ ψ i true false ^ 2 ≤ siteGram κ ψ i false false * siteGram κ ψ i true true := by
  simp only [gram_eq_inner hκ h1]
  rw [mul_comm (∑ s, recordCut κ ψ i false s * _)]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq univ (recordCut κ ψ i true) (recordCut κ ψ i false)

private theorem split_weights {κ : ℝ} (hκ : 0 ≤ κ) (h1 : κ ≤ 1) (ψ : Config V → ℂ) (i : Fin V)
    (f : Bool → Bool → ℝ) :
    siteSum κ ψ (fun X Y => f (Renyi1.bits X i) (Renyi1.bits Y i)) =
      siteGram κ ψ i false false * f false false + κ*siteGram κ ψ i true false * f false true +
      κ*siteGram κ ψ i true false * f true false + siteGram κ ψ i true true * f true true := by
  nth_rw 1 [← gram_symm hκ h1 ψ i]
  simp only [siteSum, siteGram, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  rw [kernel_split κ i]
  cases hx : Renyi1.bits X i <;> cases hy : Renyi1.bits Y i <;> simp [cut, hx, hy] <;> ring_nf <;> simp

/-- The local companion factor has weighted sum at most the total mass.
The input amplitude and the doubled weights can have arbitrary normalization. -/
theorem siteSum_factor_le {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (ψ : Config V → ℂ) (i : Fin V) :
    siteSum κ ψ (siteFactor κ i) ≤ siteSum κ ψ 1 := by
  let b := siteGram κ ψ i false false
  let d := siteGram κ ψ i true true
  let q := κ * siteGram κ ψ i true false
  have hq : 0 ≤ q := mul_nonneg hκ.le (gram_nonneg hκ.le ψ i _ _)
  have hcs : q^2 ≤ κ^2 * b*d := by
    simpa only [q, mul_pow, b, d, mul_assoc] using mul_le_mul_of_nonneg_left (gram_cs hκ.le hκ₁ ψ i) (sq_nonneg κ)
  have h := siteFactor_le_mass hκ hκ₁ (add_nonneg (gram_nonneg hκ.le ψ i _ _) (gram_nonneg hκ.le ψ i _ _)) hq hcs
  let f := fun (a b : Bool) => if a = b then κ else κ⁻¹
  have he (X Y : Config V) : siteFactor κ i X Y = f (Renyi1.bits X i) (Renyi1.bits Y i) := by
    simp [siteFactor, f, Renyi1.bits]
  change siteSum κ ψ (fun X Y => siteFactor κ i X Y) ≤ _
  simp_rw [he]
  rw [split_weights hκ.le hκ₁, show siteSum κ ψ 1 = _ from split_weights hκ.le hκ₁ ψ i (fun _ _ => 1)]
  change b*κ + q*κ⁻¹ + q*κ⁻¹ + d*κ ≤ b*1 + q*1 + q*1 + d*1
  linarith only [h]

/-- Bound the weighted sum of one plus the squared local companion factor. -/
theorem siteSum_factor_sq_le {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (ψ : Config V → ℂ) (i : Fin V) :
    siteSum κ ψ (fun X Y => 1 + (siteFactor κ i X Y)^2) ≤ (κ+κ⁻¹)*siteSum κ ψ 1 := by
  calc
    _ = (κ+κ⁻¹) * siteSum κ ψ (siteFactor κ i) := by
      simp only [siteSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro X _
      apply Finset.sum_congr rfl
      intro Y _
      unfold siteFactor
      split <;> field_simp [hκ.ne']
      all_goals ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (siteSum_factor_le hκ hκ₁ ψ i) (by positivity)

/-- The optimized single-site diagonal bound for the hopping companion matrix. -/
theorem siteSum_hopping_le {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (ψ : Config V → ℂ) (i : Fin V) :
    siteSum κ ψ (fun X Y => if i ∈ X ∧ i ∈ Y then 1 else if i ∈ X ∧ i ∉ Y then κ⁻¹^2 else 0) ≤
      hoppingConstant κ * siteSum κ ψ 1 := by
  let f := fun a b : Bool => if a = true then (if b = true then 1 else κ⁻¹^2) else 0
  have he (X Y : Config V) : (if i ∈ X ∧ i ∈ Y then (1 : ℝ) else if i ∈ X ∧ i ∉ Y then κ⁻¹^2 else 0) =
      f (Renyi1.bits X i) (Renyi1.bits Y i) := by
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [f, Renyi1.bits, hx, hy]
  simp_rw [he]
  rw [split_weights hκ.le hκ₁, show siteSum κ ψ 1 = _ from split_weights hκ.le hκ₁ ψ i (fun _ _ => 1)]
  have hcs := mul_le_mul_of_nonneg_left (gram_cs hκ.le hκ₁ ψ i) (sq_nonneg κ)
  have h := hopping_site_le hκ (gram_nonneg hκ.le ψ i false false) (gram_nonneg hκ.le ψ i true true)
    (mul_nonneg hκ.le (gram_nonneg hκ.le ψ i true false)) (by simpa only [mul_pow, mul_assoc] using hcs)
  simpa [f, mul_comm, mul_left_comm, two_mul, mul_add, add_comm, add_left_comm, add_assoc] using h

end FermionDephasing.Proofs.Renyi2Spectrum
