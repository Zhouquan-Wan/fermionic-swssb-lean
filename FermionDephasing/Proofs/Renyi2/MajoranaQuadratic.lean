import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The four occupation channels of the Majorana bilinear in Eqs. (S44)–(S45). -/
noncomputable section
namespace FermionDephasing.Proofs.Majorana

abbrev Ch := Bool × Bool

def coeff (axis u : Bool) : ℂ := if axis then (if u then Complex.I else -Complex.I) else 1

def phases (a b : Bool) (p : Ch) : ℂ := star (coeff a p.1) * coeff b p.2

def H (κ : ℝ) (p q : Ch) : ℝ :=
  (if p.1 = q.1 then 1 else κ) * (if p.2 = q.2 then 1 else κ)

def quad (κ : ℝ) (z : Ch → ℂ) : ℝ :=
  (∑ p, ∑ q, star (z p) * (H κ p q : ℂ) * z q).re

set_option maxHeartbeats 2000000 in
/-- Uniform averaging over both Majorana axes removes the off-diagonal channels. -/
theorem quad_phase_average (κ : ℝ) (z : Ch → ℂ) :
    (∑ a : Bool, ∑ b : Bool, quad κ (fun p => phases a b p * z p)) / 4 =
      ∑ p, Complex.normSq (z p) := by
  simp [quad, phases, coeff, H, Fintype.sum_prod_type,
    Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- The Walsh transform diagonalizes the two-site overlap kernel. -/
private theorem walsh_identity (κ : ℝ) (z : Ch → ℂ) :
    let a := z (false,false)
    let b := z (false,true)
    let c := z (true,false)
    let d := z (true,true)
    4 * quad κ z = (1+κ)^2 * Complex.normSq (a+b+c+d) +
      (1-κ^2) * (Complex.normSq (a-b+c-d) + Complex.normSq (a+b-c-d)) +
      (1-κ)^2 * Complex.normSq (a-b-c+d) := by
  dsimp only
  simp [quad, H, Fintype.sum_prod_type,
    Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- Sharp extremal eigenvalue bounds for the four-channel kernel in (S45). -/
theorem quad_bounds {κ : ℝ} (h₀ : 0 ≤ κ) (h₁ : κ ≤ 1) (z : Ch → ℂ) :
    (1-κ)^2 * (∑ p, Complex.normSq (z p)) ≤ quad κ z ∧
      quad κ z ≤ (1+κ)^2 * (∑ p, Complex.normSq (z p)) := by
  let a := z (false,false)
  let b := z (false,true)
  let c := z (true,false)
  let d := z (true,true)
  let u := Complex.normSq (a+b+c+d)
  let v := Complex.normSq (a-b+c-d) + Complex.normSq (a+b-c-d)
  let w := Complex.normSq (a-b-c+d)
  have hp : 4 * (∑ p, Complex.normSq (z p)) = u+v+w := by
    simp [u,v,w,a,b,c,d,Fintype.sum_prod_type,Complex.normSq_apply]
    ring
  have he : 4 * quad κ z = (1+κ)^2*u + (1-κ^2)*v + (1-κ)^2*w := walsh_identity κ z
  have hv : 0 ≤ v := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hsmall : (1-κ)^2 ≤ 1-κ^2 := by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  have hbig : 1-κ^2 ≤ (1+κ)^2 := by nlinarith [sq_nonneg κ]
  constructor
  · nlinarith only [he, congrArg (fun x => (1-κ)^2*x) hp,
      mul_le_mul_of_nonneg_right (hsmall.trans hbig) (show 0 ≤ u from Complex.normSq_nonneg _),
      mul_le_mul_of_nonneg_right hsmall hv]
  · nlinarith only [he, congrArg (fun x => (1+κ)^2*x) hp,
      mul_le_mul_of_nonneg_right (hsmall.trans hbig) (show 0 ≤ w from Complex.normSq_nonneg _),
      mul_le_mul_of_nonneg_right hbig hv]

end FermionDephasing.Proofs.Majorana
