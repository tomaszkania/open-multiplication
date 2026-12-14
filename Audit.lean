import OpenMultiplication
import Lean.Util.CollectAxioms

/-!
Run after building the library with `lake env lean Audit.lean`.
The first check inspects all declarations in the imported project modules,
with their transitive dependencies. It fails if any dependency falls outside Lean's
three usual logical axioms. The list below also checks that the public names
are usable through the single root import.
-/

open Lean
open OpenMultiplication

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`OpenMultiplication).isPrefixOf mod then
      modules := modules + 1
      for name in data.constNames do
        let deps ← collectAxioms name
        for dep in deps do
          unless allowed.contains dep do
            throwError "Unexpected axiom {dep} in {name} ({mod})"
        decls := decls + 1
  for entry in ← System.FilePath.readDir "OpenMultiplication" do
    if entry.path.extension == some "lean" then
      let name := Name.str `OpenMultiplication (entry.path.fileStem.getD "")
      unless env.header.moduleNames.contains name do
        throwError "Module missing from the root imports: {name}"
  unless modules > 1 && decls > 0 do
    throwError "No project declarations found"
  logInfo m!"Axiom check passed for {decls} declarations in {modules} project modules."

#print axioms OpenMultiplication.openMul_iff_isOpenMap
#print axioms OpenMultiplication.proposition_2_1_ii
#print axioms OpenMultiplication.GroupL1.coeff_mul
#print axioms OpenMultiplication.GroupL1.coeff_norm
#print axioms OpenMultiplication.GroupL1.coeff_push
#print axioms OpenMultiplication.GroupL1.norm_push_le
#print axioms OpenMultiplication.GroupL1.push_lift
#print axioms OpenMultiplication.GroupL1.push_mul
#print axioms OpenMultiplication.GroupL1.push_wiener
#print axioms OpenMultiplication.GroupL1.lift_rational_bound
#print axioms OpenMultiplication.GroupL1.phase_limit
#print axioms OpenMultiplication.GroupL1.atom_product_limit
#print axioms OpenMultiplication.chord_ne_zero
#print axioms OpenMultiplication.hasContinuousLog_of_closed_disc
#print axioms OpenMultiplication.truncation_lower
#print axioms OpenMultiplication.torus_obstruction_chord
#print axioms OpenMultiplication.transverse_endpoint
#print axioms OpenMultiplication.GroupL1.fibre_estimate_uniform
#print axioms OpenMultiplication.GroupL1.rational_endpoint
#print axioms OpenMultiplication.GroupL1.theoremA_quantitative
#print axioms OpenMultiplication.GroupL1.endpoint_exclusion
#print axioms OpenMultiplication.GroupL1.constant_symbol_bound
#print axioms OpenMultiplication.GroupL1.obstruction
#print axioms OpenMultiplication.GroupL1.theoremA
#print axioms OpenMultiplication.GroupL1.every_zero_pair
#print axioms OpenMultiplication.GroupL1.integers_not_open
#print axioms OpenMultiplication.GroupL1.theoremB
#print axioms OpenMultiplication.GroupL1.reversible_iff
#print axioms OpenMultiplication.GroupL1.asymmetric_pair
#print axioms OpenMultiplication.GroupL1.torsion_abelian
#print axioms OpenMultiplication.MatrixObstruction.proposition33
#print axioms OpenMultiplication.theoremC
#print axioms OpenMultiplication.theoremC_best
#print axioms OpenMultiplication.GroupL1.theoremD
#print axioms OpenMultiplication.theoremE
#print axioms OpenMultiplication.theoremEi
#print axioms OpenMultiplication.theoremEii
#print axioms OpenMultiplication.theoremEiii
#print axioms OpenMultiplication.sharpMul_compacts
#print axioms OpenMultiplication.uniformMul_compacts
#print axioms OpenMultiplication.extension_counterexample
#print axioms OpenMultiplication.boundedOperators_not_open
#print axioms OpenMultiplication.cyclic_invertible_at_pair
#print axioms OpenMultiplication.theoremF
#print axioms OpenMultiplication.theoremG
#print axioms OpenMultiplication.finite_decomposition
#print axioms OpenMultiplication.finite_classification
#print axioms OpenMultiplication.finite_open_iff_generator
#print axioms OpenMultiplication.commutes_of_finite_commutator_span
#print axioms OpenMultiplication.commutes_of_finite_radical
#print axioms OpenMultiplication.proposition_7_1
#print axioms OpenMultiplication.innerDerivation_root_tendsto_zero
#print axioms OpenMultiplication.proposition_7_2
#print axioms OpenMultiplication.zeroProductDetermined_continuousMap
#print axioms OpenMultiplication.commutes_of_continuousMap_equiv
