import FermionDephasing.Proofs.OnsiteProbe
import FermionDephasing.Proofs.Renyi1.Onsite.OnsiteBitFlip
import FermionDephasing.Proofs.Renyi1.Onsite.OnsiteHopping
import FermionDephasing.Proofs.Renyi1.Bounds.ProbeBounds
import QICLean.Analysis.JordanBlockPower

/-! Four creation/annihilation channels for a general one-site odd probe. -/

open Renyi1 Matrix
open scoped MatrixOrder ComplexOrder Matrix Matrix.Norms.L2Operator
noncomputable section
namespace FermionDephasing.Proofs

variable {V : ℕ}

/-- The annihilation (false) or creation (true) channel at one site. -/
def onsiteChannel (b : Bool) (i : Fin V) : Matrix (Config V) (Config V) ℂ :=
  if b then (annih i)ᴴ else annih i

private def coeff (α β : Fin V → ℂ) (b : Bool) (i : Fin V) : ℂ :=
  if b then β i else α i

private theorem coeff_bound (α β : Fin V → ℂ) (i : Fin V)
    (hO : ‖onsiteOddProbe α β i‖ ≤ 1) (b : Bool) : ‖coeff α β b i‖ ≤ 1 := by
  cases b
  · have h := (Matrix.norm_apply_le_l2_opNorm (onsiteOddProbe α β i) ∅ {i}).trans hO
    simpa [coeff, onsiteOddProbe, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      adjoint_annih_apply, annih, Fock.annih, phase] using h
  · have h := (Matrix.norm_apply_le_l2_opNorm (onsiteOddProbe α β i) {i} ∅).trans hO
    simpa [coeff, onsiteOddProbe, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      adjoint_annih_apply, annih, Fock.annih, phase] using h

private def rowFlip (i : Fin V) (p : Bool × Bool) : Config V :=
  Finset.univ.filter fun k => if k = i then p.1 else p.2

/-- In one channel the same occupation permutation works for every target in
the row, allowing the hopping row estimate to be applied before summing channels. -/
private theorem channel_fidelity (i j : Fin V) (hij : j ≠ i) (p : Bool × Bool)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ψ : Config V → ℂ) :
    rectangularTraceNorm (root t ψ * ((onsiteChannel p.1 i)ᴴ * onsiteChannel p.2 j) * root t ψ) =
      F t (ψ ∘ occupationFlip (rowFlip i p)) i j := by
  simpa [rowFlip, onsiteChannel, hij] using fidelity_flip (rowFlip i p) ht ht' ψ i j

/-- The triangle inequality for a general one-mode odd probe, before using any
particular state or dephasing kernel. -/
theorem onsiteOddFidelity_le_channels (ρ : Matrix (Config V) (Config V) ℂ)
    (α β : Fin V → ℂ) (hO : ∀ k, ‖onsiteOddProbe α β k‖ ≤ 1)
    (i j : Fin V) :
    fidelityMatrix ρ (onsiteOddProbe α β) i j ≤
      ∑ p : Bool × Bool, rectangularTraceNorm (CFC.sqrt ρ *
        ((onsiteChannel p.1 i)ᴴ * onsiteChannel p.2 j) * CFC.sqrt ρ) := by
  let D := CFC.sqrt ρ
  let term := fun p : Bool × Bool => D * ((onsiteChannel p.1 i)ᴴ * onsiteChannel p.2 j) * D
  let weight := fun p : Bool × Bool => star (coeff α β p.1 i) * coeff α β p.2 j
  have hsum : D * ((onsiteOddProbe α β i)ᴴ * onsiteOddProbe α β j) * D =
      ∑ p : Bool × Bool, weight p • term p := by
    simp [term, weight, Fintype.sum_prod_type, coeff, onsiteChannel, onsiteOddProbe,
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.mul_add, Matrix.add_mul,
      smul_smul]
    module
  change rectangularTraceNorm (D * _ * D) ≤ _
  rw [hsum]
  refine (rectangularTraceNorm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [rectangularTraceNorm_smul]
  have hw : ‖weight p‖ ≤ 1 := by
    simpa [weight, norm_mul, norm_star] using mul_le_mul
      (coeff_bound α β i (hO i) p.1) (coeff_bound α β j (hO j) p.2)
      (norm_nonneg _) zero_le_one
  exact mul_le_of_le_one_left (rectangularTraceNorm_nonneg _) hw

/-- Four elementary channel estimates imply a row bound for the full odd
probe. The same constant must bound a complete row for each channel. -/
theorem onsiteOddFourth_of_channels (ρ : Matrix (Config V) (Config V) ℂ)
    (α β : Fin V → ℂ) (hO : ∀ k, ‖onsiteOddProbe α β k‖ ≤ 1) (i : Fin V) {C : ℝ}
    (hC : 0 ≤ C) (hchannel : ∀ p : Bool × Bool, ∑ j ∈ Finset.univ.erase i,
      rectangularTraceNorm (CFC.sqrt ρ * ((onsiteChannel p.1 i)ᴴ * onsiteChannel p.2 j)
        * CFC.sqrt ρ) ^ 4 ≤ C) :
    ∑ j ∈ Finset.univ.erase i, fidelityMatrix ρ (onsiteOddProbe α β) i j ^ 4 ≤ 256 * C := by
  let s := Finset.univ.erase i
  let f := fidelityMatrix ρ (onsiteOddProbe α β) i
  let B := fun (p : Bool × Bool) (j : Fin V) => rectangularTraceNorm
    (CFC.sqrt ρ * ((onsiteChannel p.1 i)ᴴ * onsiteChannel p.2 j) * CFC.sqrt ρ)
  let c := C ^ (1/4 : ℝ)
  have hB (p : Bool × Bool) : rowL4 s (B p) ≤ c :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) (hchannel p) (by norm_num)
  have hle : rowL4 s f ≤ 4 * c := calc
    _ ≤ rowL4 s (fun j => ∑ p, B p j) := rowL4_mono
      (fun _ _ => rectangularTraceNorm_nonneg _)
      (fun j _ => onsiteOddFidelity_le_channels ρ α β hO i j)
    _ ≤ ∑ p, rowL4 s (B p) :=
      rowL4_sum_le s Finset.univ B fun _ _ _ _ => rectangularTraceNorm_nonneg _
    _ ≤ ∑ _p : Bool × Bool, c := Finset.sum_le_sum fun p _ => hB p
    _ = _ := by simp
  have hc : c ^ 4 = C := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC]
    norm_num
  have hpow := pow_le_pow_left₀ (rowL4_nonneg s f) hle 4
  rw [rowL4_fourth, mul_pow, hc] at hpow
  exact hpow.trans_eq (by ring)

/-- Single-channel onsite row estimate for all four particle/hole endpoint
choices. The state permutation may depend on the row anchor and channel. -/
theorem onsiteChannelFourth {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ) (hψ : mass ψ = 1)
    (i : Fin V) (p : Bool × Bool) :
    let D := root (Real.exp (-g / 2)) ψ
    ∑ j ∈ Finset.univ.erase i, rectangularTraceNorm
      (D * ((onsiteChannel p.1 i)ᴴ * onsiteChannel p.2 j) * D) ^ 4 ≤ Real.exp g / 2 := by
  let t := Real.exp (-g / 2)
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have ht' : t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc
    _ = ∑ j ∈ Finset.univ.erase i, F t (ψ ∘ occupationFlip (rowFlip i p)) i j ^ 4 :=
      Finset.sum_congr rfl fun j hj =>
        congrArg (· ^ 4) (channel_fidelity i j (Finset.mem_erase.mp hj).1 p ht ht' ψ)
    _ ≤ _ := onsiteHoppingFourth hg _ ((mass_flip _ ψ).trans hψ) i

/-- The off-diagonal fidelity row of arbitrary contractive one-mode odd probes
has the explicit constant `128 * exp g` from the four hopping channels. -/
theorem onsiteOddFourth {g : ℝ} (hg : 0 ≤ g) (ψ : Config V → ℂ) (hψ : mass ψ = 1)
    (α β : Fin V → ℂ) (hO : ∀ k, ‖onsiteOddProbe α β k‖ ≤ 1) (i : Fin V) :
    ∑ j ∈ Finset.univ.erase i, fidelityMatrix (density (Real.exp (-g / 2)) ψ)
      (onsiteOddProbe α β) i j ^ 4 ≤ 128 * Real.exp g := by
  exact (onsiteOddFourth_of_channels (density (Real.exp (-g / 2)) ψ) α β hO i
    (C := Real.exp g / 2) (by positivity)
    (onsiteChannelFourth hg ψ hψ i)).trans_eq (by ring)

end FermionDephasing.Proofs
