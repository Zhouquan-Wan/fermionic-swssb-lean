import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace FermionDephasing.Audit
open Lean Elab Command

/-- Check the transitive axioms of the public results and the import boundary
of the entry point through which they were loaded. -/
def check (theorems forbiddenImports : Array Name) (releaseRoot : Option Name := none) :
    CommandElabM Unit := do
  let env ← getEnv
  for imported in env.allImportedModuleNames do
    if forbiddenImports.any (fun prefixName => prefixName.isPrefixOf imported) then
      throwError "Unexpected import in release entry point: {imported}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in theorems do
    let some info := env.find? decl | throwError "Missing release declaration: {decl}"
    unless info.isTheorem do throwError "Expected a theorem: {decl}"
    for axiomName in ← Lean.collectAxioms decl do
      unless allowed.contains axiomName do
        throwError "{decl} depends on unexpected axiom {axiomName}"
  if let some root := releaseRoot then
    let some rootIdx := env.getModuleIdx? root | throwError "Missing release entry point: {root}"
    let resultModules := env.header.moduleData[rootIdx]!.imports.map (·.module)
    let mut count := 0
    for modName in env.allImportedModuleNames do
      unless root.isPrefixOf modName do continue
      let some idx := env.getModuleIdx? modName | throwError "Missing imported module: {modName}"
      -- The root namespace is public everywhere. Its nested namespaces in the
      -- result modules are public too, while proof modules contain nested helpers.
      let resultModule := modName == root || resultModules.contains modName
      let isResultName (n : Name) := n.getPrefix == root || (resultModule && root.isPrefixOf n)
      for decl in env.header.moduleData[idx]!.constants do
        -- Lean can emit a reserved equation lemma in the module that first uses it.
        if isResultName decl.name && decl.isTheorem && !isReservedName env decl.name then
          unless theorems.contains decl.name do throwError "Unexpected public theorem {decl.name}"
          count := count + 1
      -- An `export` introduces another public name without declaring a constant.
      for (aliasName, target) in aliasExtension.getModuleEntries env idx do
        if isResultName aliasName && (env.find? target).any (·.isTheorem) then
          throwError "Unexpected exported theorem {aliasName}"
    unless count == theorems.size do
      throwError "{root} exposes {count} theorems, expected {theorems.size}"
  logInfo m!"Checked {theorems.size} release theorems and the import boundary."

end FermionDephasing.Audit
