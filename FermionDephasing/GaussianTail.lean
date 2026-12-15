import FermionDephasing.Proofs.Renyi2.GaussianObservables
import FermionDephasing.Proofs.Renyi2.CellLimit
import FermionDephasing.Proofs.Renyi2.RapidGeometry
import FermionDephasing.Proofs.Renyi2.RapidTailTransfer
import FermionDephasing.Proofs.Renyi1.Physical
import FermionDephasing.Proofs.Renyi2.SpectrumKernel

/-! Rényi-2 spatial tails of pure Gaussian states under onsite dephasing.
The bounds cover power laws, pointwise thermodynamic limits and rapid decay. -/
noncomputable section
open Filter Topology Matrix Renyi2 Renyi2.Slater
open scoped MatrixOrder ComplexOrder
open FermionDephasing.Proofs.Hirsch FermionDephasing.Proofs.TailGeometry
open FermionDephasing.Proofs.Renyi2.Nambu
namespace FermionDephasing

/-- The measured tail has the clean normal-plus-anomalous power exponent.
Choose `.hopping` for Slater determinants, `.majorana a b` for a fixed pair
of Majorana axes, or `.majoranaAverage` for the four-axis mean. Hopping and
the average include zero dephasing. Each fixed pair requires positive strength. -/
theorem gaussianTail {d orb : ℕ} [NeZero orb] (probe : TailProbe)
    (ψ : (n : ℕ) → Config (Fintype.card (Lattice d orb n)) → ℂ)
    (hn : ∀ n, mass (ψ n) = 1) (hp : ∀ n, probe.input (ψ n))
    {g β : ℝ} (hg : probe.strength g) (hβ : 0 < β) {T₀ : ℕ → ℝ}
    (hlim : ∀ R, 0 < R → Tendsto (fun n => finiteExterior (@euclideanModeDist d orb n) R
      (bareWeight (ψ n))) atTop (𝓝 (T₀ R))) (hbare : PowerTail T₀ β) :
    ∃ c_g c'_g : ℝ, 0 < c_g ∧ c_g ≤ c'_g ∧ ∀ᶠ R : ℕ in atTop,
      let T_gL := fun n => finiteExterior (@euclideanModeDist d orb n) R (probe.measured g (ψ n))
      c_g*(R:ℝ)^(-β) ≤ liminf T_gL atTop ∧ liminf T_gL atTop ≤ limsup T_gL atTop ∧
        limsup T_gL atTop ≤ c'_g*(R:ℝ)^(-β) :=
  envelopes (Proofs.Hirsch.tail_eventual probe ψ hn hp hg hβ hlim hbare)

private theorem sandwich_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B C : Matrix ι ι ℂ} (hB : 0 ≤ B) (hC : 0 ≤ C) (A : Matrix ι ι ℂ) :
    0 ≤ (B*A*C*Aᴴ).trace.re := by
  let S := CFC.sqrt B
  have hS : Sᴴ = S := (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  have hs : S*S = B := CFC.sqrt_mul_sqrt_self B hB
  have h := Complex.nonneg_iff.mp (hC.posSemidef.mul_mul_conjTranspose_same (S*A)).trace_nonneg
  have he : ((S*A)*C*(S*A)ᴴ).trace = (B*A*C*Aᴴ).trace := by
    rw [Matrix.conjTranspose_mul, hS, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ S, ← hs]
    simp only [Matrix.mul_assoc]
  rw [he] at h
  exact h.1

private theorem traceRatio_nonneg {V : ℕ} {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ)
    (A : Matrix (Config V) (Config V) ℂ) :
    let ρ := dephased g 1 ψ
    0 ≤ (ρ * A * ρ * Aᴴ).trace.re / (ρ * ρ).trace.re := by
  intro ρ
  have he : ρ = Renyi1.density (Real.exp (-(g / 2))) ψ := by
    ext X Y
    simp only [ρ, dephased, FermionDephasing.Proofs.Renyi2Spectrum.dephasingKernel_onsite,
      FermionDephasing.Proofs.Renyi2Spectrum.siteKernel, Renyi1.density, Complex.ofReal_pow]
  have hρ : 0 ≤ ρ := he ▸ (Renyi1.density_posSemidef (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith)) ψ).nonneg
  exact div_nonneg (sandwich_nonneg hρ hρ A) (by simpa using sandwich_nonneg hρ hρ (1 : Matrix _ _ ℂ))

private theorem measured_nonneg {V : ℕ} (p : TailProbe) {g : ℝ} (hg : 0 ≤ g)
    (ψ : Config V → ℂ) (i j : Fin V) : 0 ≤ p.measured g ψ i j := by
  have h (a b : Bool) : 0 ≤ majoranaPair g ψ a b i j := traceRatio_nonneg hg ψ _
  cases p with
  | hopping => exact traceRatio_nonneg hg ψ _
  | majorana a b => exact h a b
  | majoranaAverage =>
    exact div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => h a b) (by norm_num)

/-- Along a pointwise convergent subsequence of the cell-averaged physical
observable, all full exterior sums converge and retain the clean exponent. -/
theorem gaussianCellLimit {d orb : ℕ} [NeZero orb] (p : TailProbe)
    (ψ : (n : ℕ) → Config (Fintype.card (Lattice d orb n)) → ℂ)
    (hn : ∀ n, mass (ψ n) = 1) (hp : ∀ n, p.input (ψ n))
    {g β : ℝ} (hg : p.strength g) (hβ : 0 < β) {T₀ : ℕ → ℝ}
    (hlim : ∀ R, 0 < R → Tendsto (fun n => finiteExterior (@euclideanModeDist d orb n) R
      (bareWeight (ψ n))) atTop (𝓝 (T₀ R))) (hbare : PowerTail T₀ β)
    {v : ℕ → ℕ} (hv : StrictMono v) {f : (Fin d → ℤ) → ℝ}
    (hpoint : ∀ y, Tendsto (fun k => modeAverage (d := d) (orb := orb) (n := v k)
      (p.measured g (ψ (v k))) y) atTop (𝓝 (f y))) :
    Summable f ∧ (∀ R, Tendsto (fun k => finiteExterior (@euclideanModeDist d orb (v k)) R
      (p.measured g (ψ (v k)))) atTop (𝓝 (euclideanExterior f R))) ∧ PowerTail (euclideanExterior f) β := by
  have hg₀ : 0 ≤ g := by cases p <;> first | exact hg | exact le_of_lt hg
  exact euclideanTailOfCellLimit hβ _ (fun n => measured_nonneg p hg₀ (ψ n))
    (tail_eventual p ψ hn hp hg hβ hlim hbare) hv hpoint

/-- A tail obeys a power-law upper bound for every positive exponent. -/
def RapidTail (T : ℕ → ℝ) : Prop := ∀ β : ℝ, 0 < β → UpperPower T β

private theorem upper_scale {F G : ℕ → ℕ → ℝ} {c β : ℝ} (hc : 0 < c)
    (h : ∀ n R, F n R ≤ c*G n R) (hG : FiniteUpperPower G β) : FiniteUpperPower F β := by
  obtain ⟨C,hC,hR⟩ := hG
  refine ⟨c*C,mul_pos hc hC,?_⟩
  filter_upwards [hR] with R hR
  filter_upwards [hR] with n hn
  exact (h n R).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn hc.le)

private theorem mean_weight {V : ℕ} (g : ℝ) (ψ : Config V → ℂ) (D : Mode V → Mode V → ℕ) (R : ℕ) :
    finiteExterior D R (fun a b => ∑ s, law g ψ s * ‖filteredCovariance (field g s) ψ a b‖^2) =
      meanExterior D R (law g ψ) (field g) ψ := by
  simp only [finiteExterior_sum, meanExterior, tailNorm_sq_exterior]

/-- For all onsite tail probes, rapid Euclidean decay of the clean normal and
anomalous correlations passes to the physical trace ratio at every finite g ≥ 0.
The upper bound includes each fixed Majorana pair even at zero strength. -/
theorem gaussianRapidTail {d orb : ℕ} [NeZero orb] (p : TailProbe)
    (ψ : (n : ℕ) → Config (Fintype.card (Lattice d orb n)) → ℂ)
    (hn : ∀ n, mass (ψ n) = 1) (hp : ∀ n, p.input (ψ n)) {g : ℝ} (hg : 0 ≤ g)
    {T₀ : ℕ → ℝ} (hlim : ∀ R, 0 < R → Tendsto (fun n =>
      finiteExterior (@euclideanModeDist d orb n) R (bareWeight (ψ n))) atTop (𝓝 (T₀ R)))
    (hbare : RapidTail T₀) :
    RapidTail (fun R => limsup (fun n =>
      finiteExterior (@euclideanModeDist d orb n) R (p.measured g (ψ n))) atTop) := by
  let idx := fun (n : ℕ) (a : Modes d orb n × Bool) => a.1
  let D := fun n => @euclideanModeDist d orb n
  have hD (n : ℕ) (i : Modes d orb n) : D n i i = 0 := by simp [D,euclideanModeDist,euclideanCellDist]
  let W := fun (n : ℕ) (a b : Modes d orb n × Bool) => ∑ s, law g (ψ n) s *
    ‖filteredCovariance (field g s) (ψ n) a b‖^2
  have hW (n a b) : 0 ≤ W n a b := Finset.sum_nonneg fun s _ =>
    mul_nonneg (law_pos _ (hn n) s).le (sq_nonneg _)
  have hcmp n R := tail_comparison p hg (ψ n) (hn n) (hp n) (D n) (hD n) R
  have hA n R : 0 ≤ finiteExterior (D n) R (axisAverage g (ψ n)) := by
    rw [average_exterior hg _ (hn n) _ (hD n)]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ =>
      mul_nonneg (law_pos _ (hn n) s).le (sq_nonneg _))
  intro β hβ
  apply upper_envelope (fun n R => (mul_nonneg (p.lower_nonneg g) (hA n R)).trans (hcmp n R).1)
  apply upper_scale (p.upper_pos g) (fun n R => (hcmp n R).2)
  have hl (R : ℕ) (hR : 0 < R) : Tendsto (fun n => tailNorm (fun a b => D n (idx n a) (idx n b)) R
      (covariance (ψ n))^2) atTop (𝓝 (T₀ R)) := by
    have he (n : ℕ) := bare_exterior (D n) (hD n) R (ψ n)
    change Tendsto (fun n => tailNorm (fun a b => D n a.1 b.1) R (covariance (ψ n))^2) _ _
    simp_rw [← he]
    exact hlim R hR
  have hc := clean_box_upper (d := d) (orb := orb) idx (fun n => covariance (ψ n)) hβ.le hl (hbare β hβ)
  have hb := nambu_upper_eventual ψ hn (fun n => p.input_gaussian (hn n) (hp n)) hg hβ hc
  have hbox : FiniteUpperPower (fun n R => finiteExterior (@Proofs.Renyi2.Nambu.dist d orb n) R (W n)) β := by
    simp only [FiniteUpperPower,W,mean_weight]
    exact hb
  have hm := observed_euclidean_upper (d := d) (orb := orb) idx W hW hβ.le hbox
  apply upper_scale (c := 2*Real.exp (2*g)) (by positivity) _ hm
  intro n R
  rw [average_exterior hg _ (hn n) _ (hD n) R]
  exact le_of_eq (by rw [show finiteExterior _ _ (W n) = _ from mean_weight g (ψ n) _ R])

end FermionDephasing
