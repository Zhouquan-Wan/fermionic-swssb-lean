import FermionDephasing.Proofs.Renyi2.ChannelMoment
import FermionDephasing.Proofs.Renyi2.MajoranaQuadratic

/-! Four-channel trace identities for hopping and Majorana correlators. -/

noncomputable section
open Matrix Renyi2 Renyi2.Slater
open FermionDephasing.Proofs.Renyi2Spectrum
open scoped Kronecker
open FermionDephasing.Proofs.Majorana
namespace FermionDephasing.Proofs.Hirsch
variable {V : ℕ}

/-- The physical Rényi-2 correlator with independently chosen probes at its two endpoints. -/
def measured (g : ℝ) (ψ : Config V → ℂ) (L R : Bool → ℂ) (i j : Fin V) :=
  let A := (probe L i)ᴴ * probe R j
  let ρ := dephased g 1 ψ
  (ρ * A * ρ * Aᴴ).trace.re / (ρ * ρ).trace.re

def majoranaPair (g : ℝ) (ψ : Config V → ℂ) (a b : Bool) := measured g ψ (coeff a) (coeff b)

def axisAverage (g : ℝ) (ψ : Config V → ℂ) (i j : Fin V) :=
  (∑ a : Bool, ∑ b : Bool, majoranaPair g ψ a b i j) / 4

private theorem quad_real_smul (κ t : ℝ) (z : Channel → ℂ) :
    quad κ (fun p => (t : ℂ) * z p) = t^2 * quad κ z := by
  have he (p q : Channel) : star ((t : ℂ) * z p) * Complex.ofReal ((Hκ κ ⊗ₖ Hκ κ) p q) * ((t : ℂ) * z q) =
      ((t^2 : ℝ) : ℂ) * (star (z p) * Complex.ofReal ((Hκ κ ⊗ₖ Hκ κ) p q) * z q) := by
    simp
    ring
  simp only [quad,he,← Finset.mul_sum,Complex.re_ofReal_mul]

theorem pair_formula {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ) (hn : mass ψ = 1)
    (L R : Bool → ℂ) {i j : Fin V} (hij : i ≠ j) :
    measured g ψ L R i j = Real.exp (2*g) * ∑ s, law g ψ s *
      quad (Real.exp (-g)) (fun p => channelCoeff L R p * component g s ψ i j p) := by
  let κ := Real.exp (-g)
  let c := channelCoeff L R
  let f := transition (pairFlip i j) (fun X => c (signature i j X) * signs i j X) ψ
  let z := fun s p => c p * component g s ψ i j p
  let m := fun s => sampleMass (field g s) ψ
  have hf (s p) : balancedChannel g s i j f p = (m s : ℂ) * z s p := by
    rw [show balancedChannel g s i j f p = _ from phased_channel g s ψ i j c p]
    simp only [z,component_eq g s ψ hij]
    have hm : (m s : ℂ) ≠ 0 := by exact_mod_cast (sampleMass_pos _ _ hn).ne'
    change _ = (m s : ℂ) * (c p * (_ / (m s : ℂ)))
    field_simp
  have hm := congrArg Complex.re (channel_moment hg hij f)
  simp only [← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.re_sum,hf] at hm
  change κ^2 * (bilin (siteKernel κ) f f).re =
    ∑ s, prob g s * quad κ (fun p => (m s : ℂ) * z s p) at hm
  simp only [quad_real_smul] at hm
  have he : Real.exp (2*g) * κ^2 = 1 := by
    simp only [κ,← Real.exp_nat_mul,← Real.exp_add]
    convert Real.exp_zero using 2
    push_cast
    ring
  dsimp only [measured]
  rw [mixed_sparse _ _ hij, trace_purity, trace_sparse _ _ _ _ (fun _ _ => by simp only [pairFlip,kernel_flip_both])]
  change (bilin (siteKernel κ) f f).re / purity (siteKernel κ) ψ =
    Real.exp (2*g) * ∑ s, law g ψ s * quad κ (z s)
  calc
    _ = Real.exp (2*g) * (κ^2 * (bilin (siteKernel κ) f f).re) / purity (siteKernel κ) ψ := by rw [← mul_assoc,he,one_mul]
    _ = _ := by
      rw [hm,mul_div_assoc, Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      dsimp [law,m,κ]
      ring

theorem majorana_formula {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ) (hn : mass ψ = 1)
    (a b : Bool) {i j : Fin V} (hij : i ≠ j) :
    majoranaPair g ψ a b i j = Real.exp (2*g) * ∑ s, law g ψ s *
      quad (Real.exp (-g)) (fun p => phases a b p * component g s ψ i j p) :=
  pair_formula hg ψ hn _ _ hij

theorem averaged_formula {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ) (hn : mass ψ = 1)
    {i j : Fin V} (hij : i ≠ j) :
    axisAverage g ψ i j = Real.exp (2*g) * ∑ s, law g ψ s *
      ∑ p, Complex.normSq (component g s ψ i j p) := by
  simp only [axisAverage,majorana_formula hg ψ hn _ _ hij,← Finset.mul_sum,mul_div_assoc]
  congr 1
  conv_lhs => enter [1,2,a]; rw [Finset.sum_comm]
  conv_lhs => enter [1]; rw [Finset.sum_comm]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  simp only [← Finset.mul_sum,mul_div_assoc,quad_phase_average]

theorem axis_comparison {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ) (hn : mass ψ = 1)
    (a b : Bool) {i j : Fin V} (hij : i ≠ j) :
    (1 - Real.exp (-g))^2 * axisAverage g ψ i j ≤ majoranaPair g ψ a b i j ∧
    majoranaPair g ψ a b i j ≤ (1 + Real.exp (-g))^2 * axisAverage g ψ i j := by
  have hph (p : Channel) : Complex.normSq (phases a b p) = 1 := by
    rcases p with ⟨u,v⟩
    cases a <;> cases b <;> cases u <;> cases v <;> simp [phases,coeff]
  have hb (s : Field V) := quad_bounds (Real.exp_pos (-g)).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hg)) (fun p => phases a b p * component g s ψ i j p)
  simp only [Complex.normSq_mul,hph,one_mul] at hb
  rw [averaged_formula hg ψ hn hij,majorana_formula hg ψ hn a b hij]
  constructor
  · rw [mul_left_comm,Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact Finset.sum_le_sum fun s _ => by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hb s).1 (law_pos ψ hn s).le
  · rw [mul_left_comm ((1 + _)^2)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => by rw [mul_left_comm ((1 + _)^2)]; exact mul_le_mul_of_nonneg_left (hb s).2 (law_pos ψ hn s).le

end FermionDephasing.Proofs.Hirsch
