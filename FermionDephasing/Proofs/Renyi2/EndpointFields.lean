import FermionDephasing.Proofs.Renyi2.Hirsch
import FermionDephasing.Proofs.Renyi2.FlipTrace

/-! Integrating the two endpoint fields replaces their physical occupation
weights by κ², independently of the creation/annihilation channel. -/

noncomputable section
open Matrix Renyi2 Renyi2.Slater
open FermionDephasing.Proofs.Renyi2Spectrum
namespace FermionDephasing.Proofs.Hirsch

variable {V : ℕ}
def signature (i j : Fin V) (X : Config V) := (occ X i, !occ X j)

def blockKernel (κ : ℝ) (p q : Bool × Bool) :=
  localK κ p.1 q.1 * localK κ p.2 q.2

def balanced (g : ℝ) (s : Field V) (i j : Fin V) (X : Config V) :=
  D g s (pairFlip i j X) * D g s X

private theorem occ_flip (k i : Fin V) (X : Config V) :
    occ (flipAt i X) k = if k = i then !occ X k else occ X k := by
  by_cases h : k = i <;> simp [occ,h,flipAt_mem_ne]

private theorem endpoint_local {g : ℝ} (hg : 0 ≤ g) (b c : Bool) :
    ∑ s, prior g s * (entry g s (!b) * entry g s b) * (entry g s (!c) * entry g s c) =
      Real.exp (-g) := by
  have he := local_kernel hg true false
  cases b <;> cases c <;> simpa [entry,localK,pow_two,mul_assoc] using he

private theorem local_balance {g : ℝ} (hg : 0 ≤ g) {i j : Fin V} (hij : i ≠ j)
    (k : Fin V) (X Y : Config V) :
    ∑ t, prior g t * (entry g t (occ (pairFlip i j X) k) * entry g t (occ X k)) *
      (entry g t (occ (pairFlip i j Y) k) * entry g t (occ Y k)) =
      if k = i ∨ k = j then Real.exp (-g) else localK (Real.exp (-g)) (occ X k) (occ Y k) := by
  by_cases hi : k = i
  · subst k; simpa [pairFlip,occ_flip,hij] using endpoint_local hg (occ X i) (occ Y i)
  by_cases hj : k = j
  · subst k; simpa [pairFlip,occ_flip,hi] using endpoint_local hg (occ X j) (occ Y j)
  simpa [pairFlip,occ_flip,hi,hj,pow_two] using local_kernel hg (occ X k) (occ Y k)

private theorem prod_pair (i j : Fin V) (hij : i ≠ j) (f : Fin V → ℝ) :
    (∏ k, if k = i ∨ k = j then f k else 1) = f i * f j := by
  have he : Finset.univ.filter (fun k : Fin V => k = i ∨ k = j) = {i,j} := by ext; simp
  rw [Finset.prod_ite,Finset.prod_const_one,mul_one,he]
  simp [hij]

theorem balanced_kernel {g : ℝ} (hg : 0 ≤ g) {i j : Fin V} (hij : i ≠ j) (X Y : Config V) :
    blockKernel (Real.exp (-g)) (signature i j X) (signature i j Y) *
      (∑ s, prob g s * balanced g s i j X * balanced g s i j Y) =
      Real.exp (-g)^2 * siteKernel (Real.exp (-g)) X Y := by
  let κ := Real.exp (-g)
  let f := fun k => localK κ (occ X k) (occ Y k)
  have hf : blockKernel κ (signature i j X) (signature i j Y) = f i * f j := by
    by_cases h : occ X i = occ Y i <;> simp [blockKernel,signature,f,localK,h]
  have hb : (∑ s, prob g s * balanced g s i j X * balanced g s i j Y) =
      ∏ k, if k = i ∨ k = j then κ else f k := by
    simp only [prob,balanced,D,← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun k t => prior g t *
      (entry g t (occ (pairFlip i j X) k) * entry g t (occ X k)) *
      (entry g t (occ (pairFlip i j Y) k) * entry g t (occ Y k)))]
    simp only [local_balance hg hij,κ,f]
  change blockKernel κ _ _ * _ = κ ^ 2 * siteKernel κ X Y
  rw [hf,hb,← prod_pair i j hij f,← product_kernel]
  rw [show κ^2 = κ*κ by ring, ← prod_pair i j hij (fun _ => κ)]
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  by_cases he : k = i ∨ k = j <;> simp [he,f,mul_comm]

end FermionDephasing.Proofs.Hirsch
