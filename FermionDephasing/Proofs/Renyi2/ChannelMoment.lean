import FermionDephasing.Proofs.Renyi2.EndpointFields
import FermionDephasing.Proofs.Renyi2.Nambu

/-! The four filtered Nambu entries and their endpoint quadratic form. -/

noncomputable section
open Matrix Renyi2 Renyi2.Slater
open FermionDephasing.Proofs.Renyi2Spectrum
open FermionDephasing.Proofs.Renyi2.Nambu
namespace FermionDephasing.Proofs.Hirsch
variable {V : ℕ}
abbrev Channel := Bool × Bool

def probe (c : Bool → ℂ) (i : Fin V) : FockMatrix V :=
  onsiteOddProbe (fun _ => c false) (fun _ => c true) i

def signs (i j : Fin V) (X : Config V) :=
  star (phase i (flipAt j X)) * phase j (flipAt j X)

def channelCoeff (L R : Bool → ℂ) (p : Channel) := star (L p.1) * R p.2

theorem mixed_sparse (L R : Bool → ℂ) {i j : Fin V} (hij : i ≠ j) :
    (probe L i)ᴴ * probe R j = sparse (pairFlip i j)
      (fun X => channelCoeff L R (signature i j X) * signs i j X) := by
  let α := fun k => if k = i then L false else R false
  let β := fun k => if k = i then L true else R true
  have hi : probe L i = onsiteOddProbe α β i := by simp [probe,onsiteOddProbe,α,β]
  have hj : probe R j = onsiteOddProbe α β j := by simp [probe,onsiteOddProbe,α,β,hij.symm]
  rw [hi,hj,pair_sparse]
  congr 1
  funext X
  by_cases hx : i ∈ X <;> by_cases hy : j ∈ X <;>
    simp [channelCoeff,signature,occ,pairWeight,Renyi2Spectrum.weight,amplitude,signs,α,β,hij,hij.symm,hx,hy] <;> ring

def fiber {ι : Type*} [Fintype ι] (σ : ι → Channel) (f : ι → ℂ) (p : Channel) :=
  ∑ X, if σ X = p then f X else 0

private theorem collapse {ι : Type*} [Fintype ι] (σ : ι → Channel) (f : ι → ℂ) (w : Channel → ℂ) :
    ∑ p, w p * fiber σ f p = ∑ X, w (σ X) * f X := by
  simp only [fiber,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp

private theorem collapse_gram {ι : Type*} [Fintype ι] (σ : ι → Channel) (f : ι → ℂ)
    (K : Channel → Channel → ℂ) :
    (∑ p, ∑ q, star (fiber σ f p) * K p q * fiber σ f q) =
      ∑ X, ∑ Y, star (f X) * K (σ X) (σ Y) * f Y := by
  simp_rw [collapse]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Y _
  have hs (p) : star (fiber σ f p) = fiber σ (fun X => star (f X)) p := by
    simp [fiber,apply_ite star]
  simp only [hs]
  convert collapse σ (fun X => star (f X)) (fun p => K p (σ Y) * f Y) using 1 <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

def balancedChannel (g : ℝ) (s : Field V) (i j : Fin V) (f : Config V → ℂ) :=
  fiber (signature i j) (fun X => (balanced g s i j X : ℂ) * f X)

theorem channel_moment {g : ℝ} (hg : 0 ≤ g) {i j : Fin V} (hij : i ≠ j) (f : Config V → ℂ) :
    (Real.exp (-g) : ℂ)^2 * bilin (siteKernel (Real.exp (-g))) f f =
      ∑ s, (prob g s : ℂ) * ∑ p, ∑ q, star (balancedChannel g s i j f p) *
        (blockKernel (Real.exp (-g)) p q : ℂ) * balancedChannel g s i j f q := by
  simp only [balancedChannel,collapse_gram,bilin,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Y _
  have he := congrArg Complex.ofReal (balanced_kernel hg hij X Y)
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sum,Finset.mul_sum] at he
  calc
    _ = (star (f X) * f Y) * ((Real.exp (-g) : ℂ)^2 * siteKernel (Real.exp (-g)) X Y) := by ring
    _ = _ := by
      rw [← he,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp only [star_mul',Complex.star_def,Complex.conj_ofReal]
      ring

def component (g : ℝ) (s : Field V) (ψ : Config V → ℂ) (i j : Fin V) (p : Channel) :=
  filteredCovariance (field g s) ψ (i,p.1) (j,p.2)

theorem component_eq (g : ℝ) (s : Field V) (ψ : Config V → ℂ) {i j : Fin V} (hij : i ≠ j)
    (p : Channel) :
    component g s ψ i j p =
      balancedChannel g s i j (transition (pairFlip i j) (signs i j) ψ) p /
        (sampleMass (field g s) ψ : ℂ) := by
  let unit := fun (b c : Bool) => if b = c then (1 : ℂ) else 0
  have hop (k : Fin V) (b : Bool) : op (k,b) = probe (unit b) k := by
    cases b <;> simp [op,probe,onsiteOddProbe,unit] <;> rfl
  have hu (q : Channel) : channelCoeff (unit p.1) (unit p.2) q = if q = p then 1 else 0 := by
    rcases p with ⟨a,b⟩; rcases q with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> simp [channelCoeff,unit]
  simp only [component,filteredCovariance,Matrix.smul_apply,Complex.real_smul,covariance_apply,
    hop,mixed_sparse _ _ hij,expect_sparse,div_eq_inv_mul,Complex.ofReal_inv]
  congr 1
  apply Finset.sum_congr rfl
  intro X _
  by_cases hx : signature i j X = p <;>
    simp [hu,hx,transition,D_filter,balanced]
  ring

theorem phased_channel (g : ℝ) (s : Field V) (ψ : Config V → ℂ) (i j : Fin V) (c : Channel → ℂ)
    (p : Channel) :
    balancedChannel g s i j (transition (pairFlip i j) (fun X => c (signature i j X) * signs i j X) ψ) p =
      c p * balancedChannel g s i j (transition (pairFlip i j) (signs i j) ψ) p := by
  simp only [balancedChannel,fiber,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  by_cases he : signature i j X = p <;> simp [he,transition]
  ring

end FermionDephasing.Proofs.Hirsch
