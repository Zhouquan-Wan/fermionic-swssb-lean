import Renyi2.Spectrum
import Renyi2.Slater
import Lean.Util.CollectAxioms

/-! The default build audits the two headline proofs, including their
transitive dependencies, and rejects unexpected axioms. -/

#print axioms Renyi2.general
#print axioms Renyi2.slatertail

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in #[``Renyi2.general, ``Renyi2.slatertail] do
    for a in ← Lean.collectAxioms theoremName do
      unless allowed.contains a do
        throwError "{theoremName} depends on unexpected axiom {a}"
