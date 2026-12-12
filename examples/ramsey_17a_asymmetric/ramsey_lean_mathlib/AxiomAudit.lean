import RamseyLean.AsymBook
import RamseyLean.AsymDescent
import RamseyLean.AsymCertBridge

/-!
# Zero-Trust Axiom Audit for Asymmetric Higher-Moment Ramsey Formalization

Verifies that every public theorem in `RamseyLean.AsymBook`,
`RamseyLean.AsymDescent`, and `RamseyLean.AsymCertBridge` depends solely on
Lean's three standard mathematical axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`,
zero `native_decide`, and zero custom axioms.
-/

#print axioms RamseyLean.exists_redDegreeRegularized_asym
#print axioms RamseyLean.asymBookMoment_child_ge
#print axioms RamseyLean.exists_asymBookSlack
#print axioms RamseyLean.Candidate.isGood_of_density_asym_card_product
#print axioms RamseyLean.exists_balanced_cut_density_ge
#print axioms RamseyLean.asymRamseyBound_of_redDensity
#print axioms RamseyLean.asym_dense_case_uniform
#print axioms RamseyLean.uniformRamseyExpBound_of_asymDescent
#print axioms RamseyLean.uniformRamseyExpBound_of_constTheta_asymDescent
#print axioms RamseyLean.ramsey_diag_root_eventually_le
#print axioms RamseyLean.limsup_ramsey_root_le_exp_F1
#print axioms RamseyLean.InTwoSidedLogRegion.mem_asymptoticRegion
#print axioms RamseyLean.InTwoSidedLogRegion.convex
#print axioms RamseyLean.InTwoSidedLogRegion.lower
#print axioms RamseyLean.convex_tangent_cert_interior
#print axioms RamseyLean.convex_tangent_cert_one
#print axioms RamseyLean.analytic_tail_asymDescent
#print axioms RamseyLean.logAffineChord_eightCorner_cert
#print axioms RamseyLean.bootstrap_stage_of_tail_and_body
