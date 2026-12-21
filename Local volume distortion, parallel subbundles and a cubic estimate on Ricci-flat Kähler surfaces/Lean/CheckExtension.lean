module

import BottGraph
import KummerLinear
import KummerFrame
import KummerSymbol

/-! Audit the dependencies of every public theorem and named definition. -/

-- BottGraph
#print axioms CYDistortion.PlaneJet
#print axioms CYDistortion.graph_defect
#print axioms CYDistortion.plane_jet_estimate
#print axioms CYDistortion.bott_graph_derivative

-- KummerLinear
#print axioms CYDistortion.flat_trace_controls
#print axioms CYDistortion.adapted_square
#print axioms CYDistortion.error_row
#print axioms CYDistortion.correctedArea
#print axioms CYDistortion.corrected_area_bounds
#print axioms CYDistortion.radial_error_exact

-- KummerFrame
#print axioms CYDistortion.FlatTriple
#print axioms CYDistortion.tripleSq
#print axioms CYDistortion.tripleDot
#print axioms CYDistortion.CorrectionRows
#print axioms CYDistortion.correctionSq
#print axioms CYDistortion.directionArea
#print axioms CYDistortion.simultaneous_area
#print axioms CYDistortion.columnSq
#print axioms CYDistortion.correction_by_columns
#print axioms CYDistortion.bad_direction_covered
#print axioms CYDistortion.tail_gap_identity
#print axioms CYDistortion.tail_gap_bound

-- KummerSymbol
#print axioms CYDistortion.closed_mode_symbol
#print axioms CYDistortion.symbol_sphere_identity
#print axioms CYDistortion.flat_first_line
