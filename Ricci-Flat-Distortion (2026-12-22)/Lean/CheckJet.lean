module

import NormalDisk
import NormalJet

/-! Audit the dependencies of every public theorem and named definition. -/

-- NormalDisk
#print axioms CYDistortion.normalA
#print axioms CYDistortion.normalB
#print axioms CYDistortion.normalD
#print axioms CYDistortion.normal_disk_identity
#print axioms CYDistortion.normal_residual
#print axioms CYDistortion.normal_graph_of_square

-- NormalJet
#print axioms CYDistortion.RealJet
#print axioms CYDistortion.jetAdd
#print axioms CYDistortion.jetNeg
#print axioms CYDistortion.jetMul
#print axioms CYDistortion.jetAction
#print axioms CYDistortion.diskNumeratorJet
#print axioms CYDistortion.diskDenominatorJet
#print axioms CYDistortion.graph_jet_values
#print axioms CYDistortion.jetQuot
#print axioms CYDistortion.jetQuot_spec
#print axioms CYDistortion.normalGraphJet
#print axioms CYDistortion.normalized_graph_slope
#print axioms CYDistortion.normal_matrix_stationary
#print axioms CYDistortion.normal_jet_intertwines
