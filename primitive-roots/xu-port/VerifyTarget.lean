import AcceptedSourcesBridge

#check (archived_accepted_sieve_sources : Artin.AcceptedSieveSources)
#check (archived_sources_prove_target : PrimitiveRootPrimes.Target)

open Lean Elab Command in
run_cmd do
  for name in [``archived_bombieri_vinogradov_source, ``archived_accepted_sieve_sources,
      ``ArtinPrimitiveRoots.prop_splitting_le_x, ``PrimitiveRootPrimes.target_of_archived_sources,
      ``archived_sources_prove_target] do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on nonstandard axiom {axiomName}"
    logInfo m!"{name}: {axioms.toList}"
