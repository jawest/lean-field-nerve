import FieldNerve
import Lean.Util.CollectAxioms

/-!
Collect kernel dependencies of every kernel-safe declaration in every package module,
including private and generated constants. Share the traversal's visited set.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let mut roots := #[]
  let mut count := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`FieldNerve).isPrefixOf m then
      count := count + 1
      for ci in data.constants do
        if !ci.isUnsafe then roots := roots.push ci.name
  unless count == 40 do throwError "expected 40 package modules, found {count}"
  unless roots.size > 700 do throwError "unexpectedly small declaration inventory"
  let scan : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, acc) := (scan.run env).run {}
  for n in acc.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "unexpected transitive axiom {n}"
  logInfo m!"FieldNerve audit passed for {count} modules and {roots.size} safe declarations. Axioms {acc.axioms}"

#print axioms GLCFoundations.cochainDgModel
#print axioms GLCFoundations.cochainDgShift
#print axioms GLCFoundations.dgShiftAddIso_assoc
#print axioms GLCFoundations.mappingEnrichment
#print axioms GLCFoundations.mappingSimplicialCategory
#print axioms FieldNerve.enrichedShift
#print axioms FieldNerve.nerveShift
#print axioms FieldNerve.shiftMap_isIso
#print axioms FieldNerve.quasicategory
#print axioms FieldNerve.homotopyCategory
