import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

namespace FermionDephasing.Proofs.Renyi1.Graded

/-- Product occupation basis of a finite family of graded cells. -/
abbrev Config {K : ℕ} (d : Fin K → Type) := (k : Fin K) → d k

end FermionDephasing.Proofs.Renyi1.Graded
