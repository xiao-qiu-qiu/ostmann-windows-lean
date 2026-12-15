import OstmannWindows

open Lean
open scoped Pointwise symmDiff

set_option pp.proofs false
set_option pp.funBinderTypes true
set_option pp.fullNames true

#check Ostmann.finite_window
#check Ostmann.finite_window_eps
#print axioms Ostmann.match_count
#print axioms Ostmann.window_comparison
#print axioms Ostmann.sift_bound
#print axioms Ostmann.raw_tuples
#print axioms Ostmann.euler_bound
#print axioms Ostmann.tuple_bound
#print axioms Ostmann.parameters
#print axioms Ostmann.parameters_eps
#print axioms Ostmann.finite_window
#print axioms Ostmann.finite_window_eps

-- Check the entire non-library source inventory and the origin of every
-- constant in the two theorem types, including notation and instances.
run_cmd do
  let env ← getEnv
  let modules := #["Square", "Buchstab", "Orthogonal", "Statement", "CoeffBound",
    "SingleHits", "FiniteSelberg", "Level", "Markov", "CRTCount", "DivisorBound",
    "Conjectures.Goldbach.Landau1900Selberg1954KPrimeFactorsAsymptotic.Mertens",
    "OWMatching", "OWWindow", "OWParams", "OWSelberg", "OWResidues", "OWEuler",
    "OWEstimates", "OWTuples", "OstmannWindows"]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, contents in env.header.moduleData do
    unless modules.contains mod.toString do continue
    count := count + 1
    for info in contents.constants do
      if let .axiomInfo _ := info then throwError "Unexpected postulate {info.name}"
      for ax in ← collectAxioms info.name do
        unless allowed.contains ax do throwError "{info.name} uses {ax}"
        found := found.insert ax
      decls := decls + 1
      if info.isTheorem then proofs := proofs + 1
    logInfo m!"Audited {mod} ({contents.constants.size} declarations)"
  unless count == modules.size do throwError "Audited only {count} of {modules.size} modules"
  for ax in allowed do
    unless found.contains ax do throwError "Missing expected axiom {ax}"
  logInfo m!"{count} modules, {decls} declarations, {proofs} theorems"
  logInfo m!"Axiom union {found.toList}"
  for name in #[``Ostmann.finite_window, ``Ostmann.finite_window_eps] do
    let some (.thmInfo info) := env.find? name | throwError "Missing theorem {name}"
    let used := info.type.getUsedConstants
    for c in used do
      let some idx := env.getModuleIdxFor? c | throwError "Unknown constant {c}"
      let mod := env.header.moduleNames[idx.toNat]!
      unless #[`Init, `Lean, `Std, `Mathlib, `Batteries].any (·.isPrefixOf mod) do
        throwError "{name} mentions {c} from {mod} in its statement"
    logInfo m!"Native type {name} ({used.size} constants): {used.toList}"
