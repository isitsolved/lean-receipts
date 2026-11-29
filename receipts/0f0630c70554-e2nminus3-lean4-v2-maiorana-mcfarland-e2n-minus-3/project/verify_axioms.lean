import E2nMinus3

/-!
One-command axiom audit for all 19 headline theorems of `E2nMinus3`.
Run with: `lake env lean verify_axioms.lean`
Every theorem must report only `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms E2nMinus3.e2n_minus_3_real_complete
#print axioms E2nMinus3.e2n_minus_3_real_complete_l2
#print axioms E2nMinus3.e2n_minus_3_all_dimensions_complete
#print axioms E2nMinus3.e2n_minus_3_all_dimensions_l2
#print axioms E2nMinus3.bessel_l2_deficit_contradiction
#print axioms E2nMinus3.bessel_l2_deficit_simple
#print axioms E2nMinus3.e2n_minus_3_subcase_Ib_complete
#print axioms E2nMinus3.e2n_minus_3_class_IIb_r_ge_3
#print axioms E2nMinus3.e2n_minus_3_class_IIb_d4_r2
#print axioms E2nMinus3.e2n_minus_3_class_IIb_complete
#print axioms E2nMinus3.e2n_minus_3_class_IIa_d_ge_5
#print axioms E2nMinus3.e2n_minus_3_class_IIa_d4
#print axioms E2nMinus3.e2n_minus_3_class_IIa_complete
#print axioms E2nMinus3.maioranaMcFarland_isBent
#print axioms E2nMinus3.maiorana_mcfarland_flat_reduction
#print axioms E2nMinus3.maiorana_mcfarland_E2n_minus_3_walsh_lb
#print axioms E2nMinus3.maiorana_mcfarland_E2n_minus_3_nonlinearity_ub
#print axioms E2nMinus3.maiorana_mcfarland_E9_dobbertin_12var
#print axioms E2nMinus3.maiorana_mcfarland_affine_pi_E2n_minus_3
