module

import CalabiYauDistortion
import MatrixField
import Hermitian
import Mixed
import Volume
import Spectral
import CompactGap
import Infinitesimal
import TangentRigidity
import MidpointLimit
import IntegratedLimit
import Degeneration
import UniformFamily
import LevelRecovery
import NonlinearRigidity
import OptimalLimit
import ParallelForms
import TangentDeformation
import SplitPencil
import SharpCurve
import PotentialObstruction
import SplitRicci
import SharpDeformation
import MetricIdentification
import PotentialClasses
import PeriodAttainment
import FlipRigidity
import SpectralSign
import NearRigidity
import Eigenbundle
import LeafRigidity
import LeafAtlas
import KummerModel
import KummerResolution
import K3Holonomy
import TwoTraceStability
import KummerTrace
import KummerBoundary

/-! Audit the dependencies of every public theorem and named definition. -/

-- CalabiYauDistortion
#print axioms CYDistortion.mixed_volume_distortion_tail
#print axioms CYDistortion.midpoint_two_sided_tail
#print axioms CYDistortion.threefold_one_percent
#print axioms CYDistortion.surface_doubling_bound

-- MatrixField
#print axioms CYDistortion.hermitian_blocks
#print axioms CYDistortion.hermitian_field_tail

-- Hermitian
#print axioms CYDistortion.det_one_add_smul_eigenvalues
#print axioms CYDistortion.posDef_log_spectrum

-- Mixed
#print axioms CYDistortion.mixedDensity
#print axioms CYDistortion.mixedProfile
#print axioms CYDistortion.mixedDensity_ge_profile
#print axioms CYDistortion.mixedDensity_baseline
#print axioms CYDistortion.two_level_mixed_attainment
#print axioms CYDistortion.midpoint_reciprocal

-- Volume
#print axioms CYDistortion.event_volume_budget
#print axioms CYDistortion.two_trace_volume_budget
#print axioms CYDistortion.disjoint_event_volume_budget
#print axioms CYDistortion.strict_event_volume_budget

-- Spectral
#print axioms CYDistortion.traceProfile
#print axioms CYDistortion.block_trace_bounds
#print axioms CYDistortion.balanced_trace_baseline
#print axioms CYDistortion.traceProfile_gt_dim
#print axioms CYDistortion.two_level_attainment

-- CompactGap
#print axioms CYDistortion.eventually_event_volume_lt
#print axioms CYDistortion.upperSemicontinuous_event_volume
#print axioms CYDistortion.upperSemicontinuous_superlevel_volume
#print axioms CYDistortion.compact_uniform_gap

-- Infinitesimal
#print axioms CYDistortion.tracefree_energy_decomposition
#print axioms CYDistortion.tracefree_energy_threshold
#print axioms CYDistortion.tracefree_energy_equality_iff

-- TangentRigidity
#print axioms CYDistortion.closed_event_budget_equality
#print axioms CYDistortion.tangentEnergy
#print axioms CYDistortion.tangent_budget_equality_forces_splitting_spectrum

-- MidpointLimit
#print axioms CYDistortion.cosh_half_quadratic_limit
#print axioms CYDistortion.midpoint_quadratic_limit

-- IntegratedLimit
#print axioms CYDistortion.midpointQuotient
#print axioms CYDistortion.midpointQuotient_bound
#print axioms CYDistortion.integrated_midpoint_of_dominated
#print axioms CYDistortion.integrated_midpoint_quadratic_limit

-- Degeneration
#print axioms CYDistortion.event_volume_tends_to_one
#print axioms CYDistortion.no_uniform_improvement
#print axioms CYDistortion.no_uniform_improvement_fixed_threshold
#print axioms CYDistortion.kummerMidpointDeficit
#print axioms CYDistortion.kummer_deficit_formula
#print axioms CYDistortion.kummer_fixed_threshold_obstruction
#print axioms CYDistortion.local_surface_constant_tends_to_one
#print axioms CYDistortion.gap_bound_from_bulk

-- UniformFamily
#print axioms CYDistortion.uniform_closed_event_family

-- LevelRecovery
#print axioms CYDistortion.shifted_superlevel_volume_tendsto

-- NonlinearRigidity
#print axioms CYDistortion.determinant_factor_midpoint_gap
#print axioms CYDistortion.mixedDensity_eq_profile_iff
#print axioms CYDistortion.midpoint_eq_profile_iff

-- OptimalLimit
#print axioms CYDistortion.shifted_midpoint_ratio_tendsto
#print axioms CYDistortion.shifted_spectral_midpoint_ratio_tendsto
#print axioms CYDistortion.moving_midpoint_ratio_cluster_bound

-- ParallelForms
#print axioms CYDistortion.cartanThree
#print axioms CYDistortion.cartanThree_zero_of_parallel

-- TangentDeformation
#print axioms CYDistortion.PreservesSubbundle
#print axioms CYDistortion.DifferentiableProjector
#print axioms CYDistortion.preserves_orthogonal
#print axioms CYDistortion.cov_project_section
#print axioms CYDistortion.blockScale
#print axioms CYDistortion.blockMetric
#print axioms CYDistortion.blockMetric_orthogonal_sum
#print axioms CYDistortion.blockMetric_pos
#print axioms CYDistortion.blockMetric_symmetric
#print axioms CYDistortion.blockMetric_covariant_product_rule
#print axioms CYDistortion.blockMetricCLM
#print axioms CYDistortion.blockMetricCLM_apply
#print axioms CYDistortion.blockMetric_coercive
#print axioms CYDistortion.blockRiemannianMetric
#print axioms CYDistortion.blockMetric_smooth_sections
#print axioms CYDistortion.blockMetricCLM_smooth
#print axioms CYDistortion.smoothBlockRiemannianMetric
#print axioms CYDistortion.starProjection_commutes_of_skew_preserving
#print axioms CYDistortion.cartanThree_block_fundamental_zero

-- SplitPencil
#print axioms CYDistortion.orthogonalRescale
#print axioms CYDistortion.orthogonalRescale_on_plane
#print axioms CYDistortion.orthogonalRescale_on_complement
#print axioms CYDistortion.planeVolumeFactor
#print axioms CYDistortion.planeVolumeFactor_orthogonalRescale
#print axioms CYDistortion.orthogonalRescale_pencil_det
#print axioms CYDistortion.orthogonalRescale_unit_det

-- SharpCurve
#print axioms CYDistortion.planeDistortionEvent
#print axioms CYDistortion.split_curve_attains_midpoint

-- PotentialObstruction
#print axioms CYDistortion.chartLine
#print axioms CYDistortion.chartLeviDiagonal
#print axioms CYDistortion.exists_nonpositive_levi_diagonal
#print axioms CYDistortion.no_global_levi_potential

-- SplitRicci
#print axioms CYDistortion.frameGram
#print axioms CYDistortion.frameGram_det
#print axioms CYDistortion.split_chart_logdet_levi

-- SharpDeformation
#print axioms CYDistortion.rescale_apply_projections
#print axioms CYDistortion.rescale_uniform_bound
#print axioms CYDistortion.nearby_exact_fibre_attainment
#print axioms CYDistortion.split_metric_has_no_global_potential
#print axioms CYDistortion.nearby_split_curve

-- MetricIdentification
#print axioms CYDistortion.realPlane
#print axioms CYDistortion.identify_plane_projection
#print axioms CYDistortion.realPlane_complex_invariant
#print axioms CYDistortion.identify_block_metric
#print axioms CYDistortion.parallel_distribution_nearby_attainment

-- PotentialClasses
#print axioms CYDistortion.LineRegular
#print axioms CYDistortion.potentialSpace
#print axioms CYDistortion.different_potential_classes
#print axioms CYDistortion.splitDiagonal
#print axioms CYDistortion.split_diagonal_identity
#print axioms CYDistortion.split_periods_tendsto

-- PeriodAttainment
#print axioms CYDistortion.parallel_distribution_period_attainment

-- FlipRigidity
#print axioms CYDistortion.signedSpectrum
#print axioms CYDistortion.split_of_two_roots
#print axioms CYDistortion.signedSpectrum_on_blocks
#print axioms CYDistortion.original_times_flip
#print axioms CYDistortion.spectral_value_of_signed_eigenvector
#print axioms CYDistortion.orthogonal_flipped_complex_structure
#print axioms CYDistortion.flippedTwoForm
#print axioms CYDistortion.flippedTwoForm_closed_at
#print axioms CYDistortion.flippedTwoForm_is_fundamental
#print axioms CYDistortion.IsParallelEndomorphism
#print axioms CYDistortion.covariantDerivative_preserves_product_eigenspaces
#print axioms CYDistortion.covariantDerivative_preserves_first_block

-- SpectralSign
#print axioms CYDistortion.global_two_value_spectrum
#print axioms CYDistortion.smooth_flipped_endomorphism
#print axioms CYDistortion.hermitian_two_value_polynomial
#print axioms CYDistortion.hermitian_two_value_real_identity
#print axioms CYDistortion.hermitian_two_value_splitting

-- NearRigidity
#print axioms CYDistortion.profileDirection
#print axioms CYDistortion.profile_quotient_limit
#print axioms CYDistortion.near_ratio_closed_limit
#print axioms CYDistortion.near_ratio_global_spectrum

-- Eigenbundle
#print axioms CYDistortion.eigenspace_rank_of_blocks
#print axioms CYDistortion.rootProjector
#print axioms CYDistortion.projector_exact_range
#print axioms CYDistortion.near_ratio_rank_projector

-- LeafRigidity
#print axioms CYDistortion.kernel_bracket_test
#print axioms CYDistortion.leafDensity
#print axioms CYDistortion.leaf_density_maximum

-- LeafAtlas
#print axioms CYDistortion.leaf_density_change
#print axioms CYDistortion.compact_leaf_graph_rigidity

-- KummerModel
#print axioms CYDistortion.Kummer.SquareTorus
#print axioms CYDistortion.Kummer.squareCover
#print axioms CYDistortion.Kummer.squareCover_surjective
#print axioms CYDistortion.Kummer.squareCover_neg
#print axioms CYDistortion.Kummer.inversion_hasFDerivAt
#print axioms CYDistortion.Kummer.halfPeriod
#print axioms CYDistortion.Kummer.circle_neg_fixed_iff
#print axioms CYDistortion.Kummer.fixedPointsEquiv
#print axioms CYDistortion.Kummer.sixteen_fixed_points
#print axioms CYDistortion.Kummer.signSetoid
#print axioms CYDistortion.Kummer.TangentOrbit
#print axioms CYDistortion.Kummer.PointOrbit
#print axioms CYDistortion.Kummer.tangentClass
#print axioms CYDistortion.Kummer.orbitBase
#print axioms CYDistortion.Kummer.orbitProject
#print axioms CYDistortion.Kummer.orbitProject_first
#print axioms CYDistortion.Kummer.orbitProject_second
#print axioms CYDistortion.Kummer.orbitProject_over_base
#print axioms CYDistortion.Kummer.orbitProject_idempotent
#print axioms CYDistortion.Kummer.regular_tangentClass_injective
#print axioms CYDistortion.Kummer.fixed_tangentClass_neg

-- KummerResolution
#print axioms CYDistortion.Kummer.nodeMap
#print axioms CYDistortion.Kummer.node_fibres
#print axioms CYDistortion.Kummer.node_range
#print axioms CYDistortion.Kummer.chartA
#print axioms CYDistortion.Kummer.chartB
#print axioms CYDistortion.Kummer.overlap
#print axioms CYDistortion.Kummer.node_chart_glue
#print axioms CYDistortion.Kummer.node_chart_inverse
#print axioms CYDistortion.Kummer.node_chart_inverse_second
#print axioms CYDistortion.Kummer.node_exceptional_fibre
#print axioms CYDistortion.Kummer.jacobian2
#print axioms CYDistortion.Kummer.resolution_transition_det
#print axioms CYDistortion.Kummer.quotient_volume_det

-- K3Holonomy
#print axioms CYDistortion.K3Holonomy.C2
#print axioms CYDistortion.K3Holonomy.phase
#print axioms CYDistortion.K3Holonomy.turn
#print axioms CYDistortion.K3Holonomy.phase_specialUnitary
#print axioms CYDistortion.K3Holonomy.turn_specialUnitary
#print axioms CYDistortion.K3Holonomy.no_common_eigenvector
#print axioms CYDistortion.K3Holonomy.no_common_invariant_line
#print axioms CYDistortion.K3Holonomy.specialUnitary_two_no_invariant_line

-- TwoTraceStability
#print axioms CYDistortion.trace_loss_of_missed_stretch
#print axioms CYDistortion.trace_loss_separating_pair
#print axioms CYDistortion.missed_stretch_measure
#print axioms CYDistortion.missed_mass_from_trace_budget

-- KummerTrace
#print axioms CYDistortion.surface_diagonal_product
#print axioms CYDistortion.productTraceLoss
#print axioms CYDistortion.first_line_missed_volume
#print axioms CYDistortion.intersectionSlice
#print axioms CYDistortion.exceptionalPath
#print axioms CYDistortion.exceptional_path_intersections
#print axioms CYDistortion.exceptional_trace_rate

-- KummerBoundary
#print axioms CYDistortion.SurfaceMatrix
#print axioms CYDistortion.lineArea
#print axioms CYDistortion.surfaceEvent
#print axioms CYDistortion.first_coordinate_in_event
#print axioms CYDistortion.surface_event_with_trace_error
#print axioms CYDistortion.boundary_scalar_strict
