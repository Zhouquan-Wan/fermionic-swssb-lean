import FermionDephasing.Proofs.Renyi2.SpectrumKernel
import FermionDephasing.Proofs.Renyi2.FilteredProjector
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The onsite Hirsch field and its normalized physical law, Eqs. (S35)–(S36). -/

noncomputable section
open Matrix Renyi2 Renyi2.Slater
open FermionDephasing.Proofs.Renyi2Spectrum
namespace FermionDephasing.Proofs.Hirsch

variable {V : ℕ}
abbrev Field (V : ℕ) := Fin V → Bool
def radius (g : ℝ) := Real.arcosh (Real.exp g)
def h (g : ℝ) (s : Bool) := ising s * radius g
def prior (g : ℝ) (s : Bool) := Real.exp (-g - h g s) / 2
def field (g : ℝ) (s : Field V) (i : Fin V) := h g (s i)
def prob (g : ℝ) (s : Field V) := ∏ i, prior g (s i)
def entry (g : ℝ) (s b : Bool) := Real.exp (if b then h g s / 2 else 0)
def occ (X : Config V) (i : Fin V) : Bool := decide (i ∈ X)
def D (g : ℝ) (s : Field V) (X : Config V) := ∏ i, entry g (s i) (occ X i)
def localK (κ : ℝ) (b c : Bool) := if b = c then 1 else κ

theorem field_bound {g : ℝ} (hg : 0 ≤ g) (s : Field V) (i : Fin V) : |field g s i| ≤ radius g := by
  have hp : 0 ≤ radius g := Real.arcosh_nonneg (Real.one_le_exp hg)
  cases hs : s i <;> simp [field,h,ising,hs,abs_of_nonneg hp]

theorem prior_pos (g : ℝ) (s : Field V) : 0 < prob g s :=
  Finset.prod_pos fun _ _ => by unfold prior; positivity

theorem D_filter (g : ℝ) (s : Field V) (ψ : Config V → ℂ) (X : Config V) :
    filterState (halfWeight (field g s)) ψ X = (D g s X : ℂ) * ψ X := by
  simp only [filterState,D,entry,occ,halfWeight,field,decide_eq_true_eq,apply_ite Real.exp,
    Real.exp_zero,Finset.prod_ite,Finset.prod_const_one,mul_one,Complex.ofReal_prod]
  simp

theorem local_kernel {g : ℝ} (hg : 0 ≤ g) (b c : Bool) :
    ∑ s, prior g s * (entry g s b)^2 * (entry g s c)^2 = localK (Real.exp (-g)) b c := by
  have hc : Real.cosh (radius g) = Real.exp g := Real.cosh_arcosh (Real.one_le_exp hg)
  have hd : Real.exp (-g) * (Real.exp (radius g) + Real.exp (-radius g)) / 2 = 1 := by
    rw [mul_div_assoc, ← Real.cosh_eq, hc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he : Real.exp (-g + radius g) / 2 + Real.exp (-g + -radius g) / 2 = 1 := by
    rw [Real.exp_add, Real.exp_add]
    linarith only [hd]
  cases b <;> cases c <;>
    simp only [Fintype.sum_bool,prior,entry,h,ising,Bool.false_eq_true,ite_false,ite_true,
      one_mul,neg_one_mul,Real.exp_zero,one_pow,mul_one,localK,reduceCtorEq,← Real.exp_nat_mul]
  all_goals try simp only [div_mul_eq_mul_div, ← Real.exp_add]
  all_goals push_cast; ring_nf at he ⊢
  all_goals assumption

theorem product_kernel (κ : ℝ) (X Y : Config V) :
    (∏ i, localK κ (occ X i) (occ Y i)) = siteKernel κ X Y := by
  simp only [localK, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,siteKernel]
  congr 1
  congr 1
  ext i
  simp [occ,Finset.mem_symmDiff]
  tauto

theorem expansion {g : ℝ} (hg : 0 ≤ g) (X Y : Config V) :
    (∑ s, prob g s * D g s X ^ 2 * D g s Y ^ 2) = siteKernel (Real.exp (-g)) X Y := by
  simp only [prob,D,← Finset.prod_pow,← Finset.prod_mul_distrib,← product_kernel]
  rw [← Fintype.prod_sum (fun i (b : Bool) => prior g b * entry g b (occ X i)^2 * entry g b (occ Y i)^2)]
  simp only [local_kernel hg]

def law (g : ℝ) (ψ : Config V → ℂ) (s : Field V) : ℝ :=
  prob g s * (sampleMass (field g s) ψ)^2 / purity (siteKernel (Real.exp (-g))) ψ

theorem law_pos {g : ℝ} (ψ : Config V → ℂ) (hn : mass ψ = 1) (s : Field V) :
    0 < law g ψ s := by
  have hp := weightedMass_pos (siteKernel (Real.exp (-g)))
    (fun _ _ => pow_pos (Real.exp_pos _) _) ψ hn
  rw [← purity_eq_weightedMass (siteKernel (Real.exp (-g))) ψ] at hp
  exact div_pos (mul_pos (prior_pos _ _) (sq_pos_of_pos (sampleMass_pos _ _ hn))) hp

theorem mass_eq (g : ℝ) (ψ : Config V → ℂ) (s : Field V) :
    sampleMass (field g s) ψ = ∑ X, D g s X ^ 2 * Complex.normSq (ψ X) := by
  simp [sampleMass,mass,D_filter,Complex.normSq_mul,Complex.normSq_ofReal,sq]

theorem purity_sum {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ) :
    purity (siteKernel (Real.exp (-g))) ψ = ∑ s, prob g s * (sampleMass (field g s) ψ)^2 := by
  rw [purity_eq_weightedMass (siteKernel (Real.exp (-g))) ψ]
  simp only [weightedMass,← expansion hg,mass_eq,sq,Finset.sum_mul,Finset.mul_sum]
  conv_lhs => enter [2,X]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  ring

theorem law_total {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ) (hn : mass ψ = 1) :
    ∑ s, law g ψ s = 1 := by
  have hp := weightedMass_pos (siteKernel (Real.exp (-g))) (fun _ _ => pow_pos (Real.exp_pos _) _) ψ hn
  rw [← purity_eq_weightedMass (siteKernel (Real.exp (-g))) ψ] at hp
  simp only [law,← Finset.sum_div,← purity_sum hg,div_self hp.ne']

end FermionDephasing.Proofs.Hirsch
