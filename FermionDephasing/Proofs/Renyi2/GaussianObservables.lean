import FermionDephasing.Proofs.Renyi2.SlaterNambu
import FermionDephasing.Proofs.Renyi2.MajoranaTail

/-! Finite-volume comparison of hopping and Majorana tails with the averaged
Nambu block. For Slater states the hopping comparison is an identity. -/
noncomputable section
open Filter Topology Matrix Renyi2 Renyi2.Slater
open scoped ComplexOrder MatrixOrder
open FermionDephasing.Proofs FermionDephasing.Proofs.Hirsch
open FermionDephasing.Proofs.Renyi2.Nambu FermionDephasing.Proofs.TailGeometry
namespace FermionDephasing

/-- Clean one-body projector with entries Πᵢⱼ = ⟨cⱼ† cᵢ⟩. -/
def slaterProjector {V : ℕ} (ψ : Config V → ℂ) : Matrix (Fin V) (Fin V) ℂ := (oneBody ψ)ᵀ

theorem slaterProjector.apply {V : ℕ} (ψ : Config V → ℂ) (i j : Fin V) :
    slaterProjector ψ i j = expect ψ ((annih j)ᴴ * annih i) := oneBody_eq_expect ψ j i

/-- Probe used to measure the Rényi-2 tail. -/
inductive TailProbe
  | hopping
  | majorana (left right : Bool)
  | majoranaAverage

namespace TailProbe
variable {V : ℕ}

/-- Hopping uses a Slater input. Majorana probes also allow paired pure Gaussian states. -/
def input (p : TailProbe) (ψ : Config V → ℂ) : Prop :=
  match p with
  | .hopping => slaterProjector ψ * slaterProjector ψ = slaterProjector ψ
  | _ => IsPureGaussian ψ

/-- Transposing Π² = Π gives idempotence in the Gram convention Gᵢⱼ = ⟨cᵢ† cⱼ⟩. -/
theorem input_hopping_iff (ψ : Config V → ℂ) :
    TailProbe.hopping.input ψ ↔ oneBody ψ * oneBody ψ = oneBody ψ := by
  change (oneBody ψ)ᵀ * (oneBody ψ)ᵀ = (oneBody ψ)ᵀ ↔ _
  rw [← Matrix.transpose_mul, Matrix.transpose_inj]

/-- The lower comparison for a single Majorana component needs positive g. -/
def strength (p : TailProbe) (g : ℝ) : Prop :=
  match p with
  | .majorana .. => 0 < g
  | _ => 0 ≤ g

def measured (p : TailProbe) (g : ℝ) (ψ : Config V → ℂ) : Fin V → Fin V → ℝ :=
  match p with
  | .hopping => renyiHopping (dephased g 1 ψ)
  | .majorana a b => majoranaPair g ψ a b
  | .majoranaAverage => axisAverage g ψ

theorem input_gaussian (p : TailProbe) {ψ : Config V → ℂ} (hn : mass ψ = 1)
    (hp : p.input ψ) : IsPureGaussian ψ := by
  cases p
  · exact gaussian_of_slater ψ hn ((input_hopping_iff ψ).mp hp)
  all_goals exact hp

def lower (p : TailProbe) (g : ℝ) : ℝ :=
  match p with
  | .hopping => 1/2
  | .majorana .. => (1 - Real.exp (-g))^2
  | .majoranaAverage => 1

def upper (p : TailProbe) (g : ℝ) : ℝ :=
  match p with
  | .hopping => 1/2
  | .majorana .. => (1 + Real.exp (-g))^2
  | .majoranaAverage => 1

theorem upper_pos (p : TailProbe) (g : ℝ) : 0 < p.upper g := by
  cases p <;> simp only [upper] <;> positivity

theorem lower_nonneg (p : TailProbe) (g : ℝ) : 0 ≤ p.lower g := by
  cases p <;> simp only [lower] <;> positivity

private theorem lower_pos (p : TailProbe) {g : ℝ} (hg : p.strength g) : 0 < p.lower g := by
  cases p with
  | majorana a b =>
    exact sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hg)))
  | _ => norm_num [lower]

end TailProbe

/-- For Slater input the clean normal-plus-anomalous weight in the common
tail hypothesis reduces to the ordinary one-body weight. -/
theorem Proofs.Renyi2.Nambu.bareWeight_slater {V : ℕ} (ψ : Config V → ℂ) (hn : mass ψ = 1)
    (hp : TailProbe.hopping.input ψ) (i j : Fin V) :
    bareWeight ψ i j = ‖slaterProjector ψ i j‖^2 := by
  have hg := (TailProbe.input_hopping_iff ψ).mp hp
  have h : covariance ψ (i,true) (j,false) = 0 := by
    rw [← (covariance_psd ψ).isHermitian.apply (i,true) (j,false),slater_cross_zero ψ hn hg,star_zero]
  have hh : expect ψ (annih i * annih j) = 0 := by simpa [covariance_apply,op] using h
  have he : ‖slaterProjector ψ i j‖ = ‖oneBody ψ i j‖ := by
    change ‖oneBody ψ j i‖ = _
    rw [← (oneBody_psd ψ).isHermitian.apply j i, norm_star]
  rw [he]
  simp [bareWeight,hh,oneBody_eq_expect,hop]

namespace Proofs.Hirsch
open Majorana

variable {V : ℕ}

private def annihCoeff (b : Bool) : ℂ := if b then 0 else 1

/-- The onsite hopping trace ratio is exactly half the averaged Majorana
weight off site for Slater input, at all nonnegative strengths. -/
theorem slater_average {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ) (hn : mass ψ = 1)
    (hp : oneBody ψ * oneBody ψ = oneBody ψ) {i j : Fin V} (hij : i ≠ j) :
    renyiHopping (dephased g 1 ψ) i j = 1/2 * axisAverage g ψ i j := by
  have hop := pair_formula hg ψ hn annihCoeff annihCoeff hij
  have hO (k : Fin V) : probe annihCoeff k = annih k := by simp [probe, onsiteOddProbe, annihCoeff]
  simp only [Hirsch.measured,hO] at hop
  change renyiHopping (dephased g 1 ψ) i j = _ at hop
  rw [hop,averaged_formula hg ψ hn hij,mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_left_comm]
  congr 1
  let Q := filteredCovariance (field g s) ψ
  have hz (a b) : Q (a,false) (b,true) = 0 := filtered_cross_zero _ ψ hn hp a b
  have hQ : Q.IsHermitian := (filteredCovariance_psd (field g s) ψ).isHermitian
  have hz' (a b) : Q (a,true) (b,false) = 0 := by
    rw [← hQ.apply (a,true) (b,false),hz,star_zero]
  have hflip : ‖Q (i,true) (j,true)‖ = ‖Q (i,false) (j,false)‖ := by
    have he := flip_norm (filterState (halfWeight (field g s)) ψ) (i,false) (j,false)
      (fun h => hij (congrArg Prod.fst h))
    simpa only [Q,filteredCovariance,Matrix.smul_apply,norm_smul,Renyi2.Nambu.flip,Bool.not_false] using
      congrArg (‖(sampleMass (field g s) ψ)⁻¹‖ * ·) he
  have hq : quad (Real.exp (-g)) (fun p => channelCoeff annihCoeff annihCoeff p * component g s ψ i j p) =
      ‖Q (i,false) (j,false)‖^2 := by
    simp [quad,Hκ,channelCoeff,annihCoeff,Fintype.sum_prod_type,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,Q,component]
  rw [hq]
  change _ = 1/2 * ∑ p : Bool × Bool, Complex.normSq (Q (i,p.1) (j,p.2))
  simp [Fintype.sum_prod_type,Complex.normSq_eq_norm_sq,hz,hz',hflip]
  ring

theorem tail_comparison (p : TailProbe) {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ) (hn : mass ψ = 1)
    (hp : p.input ψ) (D : Fin V → Fin V → ℕ) (hd : ∀ i, D i i = 0) (R : ℕ) :
    p.lower g * finiteExterior D R (axisAverage g ψ) ≤ finiteExterior D R (p.measured g ψ) ∧
      finiteExterior D R (p.measured g ψ) ≤ p.upper g * finiteExterior D R (axisAverage g ψ) := by
  cases p with
  | hopping =>
    have he := exterior_congr D hd R (fun i j hij => slater_average hg ψ hn ((TailProbe.input_hopping_iff ψ).mp hp) hij)
    rw [exterior_smul] at he
    exact ⟨he.ge,he.le⟩
  | majorana a b => exact axis_exterior hg ψ hn D hd R a b
  | majoranaAverage => simp [TailProbe.measured,TailProbe.lower,TailProbe.upper]

/-- All the probes inherit the exponent from the same mean Nambu projector tail.
The probe-dependent work is the finite-volume comparison above. -/
theorem tail_eventual {d orb : ℕ} [NeZero orb] (p : TailProbe)
    (ψ : (n : ℕ) → Config (Fintype.card (Lattice d orb n)) → ℂ)
    (hn : ∀ n, mass (ψ n) = 1) (hp : ∀ n, p.input (ψ n))
    {g β : ℝ} (hg : p.strength g) (hβ : 0 < β) {T₀ : ℕ → ℝ}
    (hlim : ∀ R, 0 < R → Tendsto (fun n => finiteExterior (@euclideanModeDist d orb n) R
      (bareWeight (ψ n))) atTop (𝓝 (T₀ R))) (hbare : PowerTail T₀ β) :
    FinitePowerTail (fun n R => finiteExterior (@euclideanModeDist d orb n) R (p.measured g (ψ n))) β := by
  have hg₀ : 0 ≤ g := by cases p <;> first | exact hg | exact le_of_lt hg
  obtain ⟨c,C,hc,hC,h⟩ := average_eventual ψ hn (fun n => p.input_gaussian (hn n) (hp n))
    hβ hlim hbare hg₀
  refine ⟨p.lower g * c,p.upper g * C,mul_pos (p.lower_pos hg) hc,mul_pos (p.upper_pos g) hC,?_⟩
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hh
  obtain ⟨hl,hu⟩ := tail_comparison p hg₀ (ψ n) (hn n) (hp n) (@euclideanModeDist d orb n)
    (fun i => by simp [euclideanModeDist,euclideanCellDist]) R
  exact ⟨by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hh.1 (p.lower_nonneg g)).trans hl,
    by rw [mul_assoc]; exact hu.trans (mul_le_mul_of_nonneg_left hh.2 (p.upper_pos g).le)⟩

end Proofs.Hirsch
end FermionDephasing
