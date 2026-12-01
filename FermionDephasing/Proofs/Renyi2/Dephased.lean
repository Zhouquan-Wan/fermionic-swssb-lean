module

public import FermionDephasing.Proofs.Fock
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! The dephased density matrix and the physical hopping trace ratio in the occupation basis. -/
@[expose] public section
noncomputable section
open Matrix
namespace Renyi2.Slater

variable {V : ℕ}

/-- Binary density and auxiliary Ising field. -/
def bit (m : Bool) : ℝ := if m then 1 else 0

def ising (η : Bool) : ℝ := if η then 1 else -1

def dephasingKernel (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ) (X Y : Config V) : ℝ :=
  Real.exp (-t * ∑ i, ∑ j, (bit (decide (i ∈ X)) - bit (decide (i ∈ Y))) * Γ i j *
    (bit (decide (j ∈ X)) - bit (decide (j ∈ Y))))

/-- The exact dephased density matrix in the occupation-number basis. -/
def dephased (t : ℝ) (Γ : Matrix (Fin V) (Fin V) ℝ) (ψ : Config V → ℂ) :
    Matrix (Config V) (Config V) ℂ := fun X Y =>
  ψ X * star (ψ Y) * (dephasingKernel (t/2) Γ X Y : ℂ)

/-- Rényi-2 hopping correlator with adjoint insertions in the Hilbert–Schmidt trace. -/
def renyiHopping (ρ : Matrix (Config V) (Config V) ℂ) (i j : Fin V) : ℝ :=
  (ρ * hop i j * ρ * (hop i j)ᴴ).trace.re / (ρ * ρ).trace.re

end Renyi2.Slater
