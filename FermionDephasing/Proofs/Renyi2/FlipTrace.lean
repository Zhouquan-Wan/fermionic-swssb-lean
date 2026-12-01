import FermionDephasing.Proofs.Renyi2.SpectrumProbe
import FermionDephasing.Proofs.Renyi2.OccupiedModes

/-! Occupation-basis trace and expectation for a sparse onsite pair. -/

noncomputable section
open Matrix Renyi2 Renyi2.Slater
open FermionDephasing.Proofs.Renyi2Spectrum
namespace FermionDephasing.Proofs.Hirsch

variable {V : ℕ}
abbrev FockMatrix (V : ℕ) := Matrix (Config V) (Config V) ℂ

def transition (τ : Config V → Config V) (a ψ : Config V → ℂ) (X : Config V) : ℂ :=
  star (ψ (τ X)) * a X * ψ X

def sparse (τ : Config V → Config V) (a : Config V → ℂ) : FockMatrix V :=
  fun X Y => if X = τ Y then a Y else 0

theorem expect_sparse (ψ : Config V → ℂ) (τ : Config V → Config V) (a : Config V → ℂ) :
    expect ψ (sparse τ a) = ∑ X, transition τ a ψ X := by
  simp [expect,ket,Matrix.mul_apply,Matrix.conjTranspose_apply,sparse,mul_ite,transition]

theorem sparse_sandwich (τ : Config V → Config V) (a : Config V → ℂ) (ρ : FockMatrix V)
    (X Y : Config V) : ((sparse τ a)ᴴ * ρ * sparse τ a) X Y =
    star (a X) * ρ (τ X) (τ Y) * a Y := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,sparse,apply_ite star,ite_mul,mul_ite]

def pairFlip (i j : Fin V) (X : Config V) := flipAt i (flipAt j X)
def pairWeight (α β : Fin V → ℂ) (i j : Fin V) (X : Config V) :=
  star (weight α β i (flipAt j X)) * weight α β j (flipAt j X)

theorem pair_sparse (α β : Fin V → ℂ) (i j : Fin V) :
    (onsiteOddProbe α β i)ᴴ * onsiteOddProbe α β j = sparse (pairFlip i j) (pairWeight α β i j) := by
  ext X Y
  have he (T : Config V) : flipAt j T = Y ↔ T = flipAt j Y := by
    constructor <;> intro h
    · simpa using congrArg (flipAt j) h
    · simp [h]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, probe_apply, apply_ite star,
    he, mul_ite, ite_mul, sparse, pairFlip, pairWeight, eq_comm]
  rfl

theorem trace_sparse (g : ℝ) (ψ a : Config V → ℂ) (τ : Config V → Config V)
    (hinv : ∀ X Y, siteKernel (Real.exp (-(g/2))) (τ X) (τ Y) =
      siteKernel (Real.exp (-(g/2))) X Y) :
    let ρ := dephased g 1 ψ
    (ρ * sparse τ a * ρ * (sparse τ a)ᴴ).trace =
      bilin (siteKernel (Real.exp (-g))) (transition τ a ψ) (transition τ a ψ) := by
  intro ρ
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm ((sparse τ a)ᴴ * ρ * sparse τ a)]
  rw [Matrix.trace_mul_comm]
  change (∑ X, ∑ Y, ((sparse τ a)ᴴ * ρ * sparse τ a) X Y * ρ Y X) = _
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  have he : siteKernel (Real.exp (-(g/2))) X Y * siteKernel (Real.exp (-(g/2))) X Y =
      siteKernel (Real.exp (-g)) X Y := by
    simp only [siteKernel,← mul_pow,← Real.exp_add,show -(g/2) + -(g/2) = -g by ring]
  simp only [ρ,sparse_sandwich,density_entry,hinv,siteKernel_symm _ X Y,transition,
    star_mul',star_star]
  have he' := congrArg Complex.ofReal he
  rw [Complex.ofReal_mul] at he'
  linear_combination (norm := ring) he' *
    (ψ (τ X) * star (ψ (τ Y)) * ψ Y * star (ψ X) * star (a X) * a Y)

theorem trace_purity (g : ℝ) (ψ : Config V → ℂ) :
    (dephased g 1 ψ * dephased g 1 ψ).trace = (purity (siteKernel (Real.exp (-g))) ψ : ℂ) := by
  have h := trace_sparse g ψ (fun _ => 1) id (fun _ _ => rfl)
  have hi : sparse (id : Config V → Config V) (fun _ => 1) = 1 := by ext; simp [sparse,Matrix.one_apply]
  have hd : transition id (fun _ => 1) ψ = density ψ := by
    ext X
    simp [transition,density,Complex.normSq_eq_conj_mul_self]
  rw [hi,hd] at h
  simpa [purity,bilin,density,← Complex.ofReal_mul,← Complex.ofReal_sum] using h

end FermionDephasing.Proofs.Hirsch
