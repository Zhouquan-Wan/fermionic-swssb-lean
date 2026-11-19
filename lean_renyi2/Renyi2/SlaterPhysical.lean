module

public import Renyi2.SlaterHole
public import Renyi2.SlaterFields

/-! Occupation-basis expressions for the merged channel and its one-hole matrix. -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix
namespace Renyi2.Slater

variable {V : ℕ}

def bilin (K : Matrix (Config V) (Config V) ℝ) (v w : Config V → ℂ) : ℂ :=
  ∑ X, ∑ Y, star (v X) * (K X Y : ℂ) * w Y

def density (ψ : Config V → ℂ) (X : Config V) : ℂ := (Complex.normSq (ψ X) : ℂ)

def holeCoeff (ψ : Config V → ℂ) (i j : Fin V) (X : Config V) : ℂ :=
  star (lower i ψ X) * lower j ψ X

def purity (K : Matrix (Config V) (Config V) ℝ) (ψ : Config V → ℂ) : ℝ :=
  (bilin K (density ψ) (density ψ)).re

def oneHole (K : Matrix (Config V) (Config V) ℝ) (ψ : Config V → ℂ) :
    Matrix (Fin V) (Fin V) ℂ := fun i j ↦
  bilin K (density ψ) (holeCoeff ψ i j) / (purity K ψ : ℂ)

def hopping (K : Matrix (Config V) (Config V) ℝ) (ψ : Config V → ℂ) (i j : Fin V) : ℝ :=
  (bilin K (holeCoeff ψ i j) (holeCoeff ψ i j)).re / purity K ψ

def dephasingKernel (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ) (X Y : Config V) : ℝ :=
  Real.exp (-t * ∑ i, ∑ j, (bit (decide (i ∈ X)) - bit (decide (i ∈ Y))) * Γ i j *
    (bit (decide (j ∈ X)) - bit (decide (j ∈ Y))))

variable {Ω : Type*} [Fintype Ω]

def fieldEnergy (h : Fin V → ℝ) (X : Config V) : ℝ := ∑ i ∈ X, h i

/-- A positive single-field expansion of the actual occupation kernel, with
volume-independent pointwise field bound supplied separately. -/
def IsRealFieldExpansion (K : Matrix (Config V) (Config V) ℝ) (α : Ω → ℝ)
    (up dn : Ω → Fin V → ℝ) : Prop :=
  ∀ X Y, K X Y = ∑ s, α s * Real.exp (fieldEnergy (up s) X + fieldEnergy (dn s) Y)

end Renyi2.Slater
