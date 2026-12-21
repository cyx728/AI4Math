module

import BottGraph
import CalabiYauDistortion
import CompactGap
import Degeneration
import DiskBracket
import Eigenbundle
import FlipRigidity
import Hermitian
import Infinitesimal
import IntegratedLimit
import K3Holonomy
import KummerBoundary
import KummerFrame
import KummerFrameLimit
import KummerLinear
import KummerModel
import KummerResolution
import KummerSymbol
import KummerTail
import KummerTrace
import LeafAtlas
import LeafBracket
import LeafRigidity
import LevelRecovery
import MatrixField
import MetricIdentification
import MidpointLimit
import Mixed
import NearRigidity
import NonlinearRigidity
import NormalDisk
import NormalJet
import NormalQuotient
import OptimalLimit
import ParallelForms
import PauliTransport
import Pending.Approach07
import Pending.AtlasPeriods
import Pending.BlockEnergy
import Pending.BoundaryGap07
import Pending.BundleProjection06
import Pending.ClosedPair07
import Pending.CompactProfile07
import Pending.CutoffLimit06
import Pending.CutoffMoments07
import Pending.CutoffPeriods07
import Pending.ExactRay07
import Pending.GeometricRoute06
import Pending.GlobalGap06
import Pending.Intersection07
import Pending.KummerDescent06
import Pending.KummerPeriodic
import Pending.KummerTwoLevel
import Pending.L2Geometric06
import Pending.L2Projector06
import Pending.LeafAtlasBridge
import Pending.LeafConnection
import Pending.LevelTransfer06
import Pending.LinePairing07
import Pending.LoopObstruction07
import Pending.MainSurface07
import Pending.MovingSurface07
import Pending.MovingThreshold06
import Pending.Normalize07
import Pending.PlaqueAnalytic
import Pending.PrimitiveCriterion07
import Pending.ProfileGraph07
import Pending.RealLineEvent07
import Pending.SecantEnergy06
import Pending.SecantRigidity07
import Pending.SecantTransfer06
import Pending.SmoothGap07
import Pending.SpectralEvents
import Pending.SpectralLeaf
import Pending.SurfaceRoute06
import Pending.SurfaceSecant06
import Pending.ThresholdExtraction
import Pending.TorusSlices
import Pending.VolumeMaximum
import Pending.VolumePlaque
import Pending.VolumeRecenter
import Pending.WeightedCovariance06
import Pending.WeightedTrace06
import PeriodAttainment
import PotentialClasses
import PotentialObstruction
import SharpCurve
import SharpDeformation
import Spectral
import SpectralSign
import SplitPencil
import SplitRicci
import TangentDeformation
import TangentRigidity
import TwoTraceStability
import UniformFamily
import Volume

-- BottGraph
#print axioms CYDistortion.PlaneJet
#print axioms CYDistortion.graph_defect
#print axioms CYDistortion.plane_jet_estimate
#print axioms CYDistortion.bott_graph_derivative

-- CalabiYauDistortion
#print axioms CYDistortion.mixed_volume_distortion_tail
#print axioms CYDistortion.midpoint_two_sided_tail
#print axioms CYDistortion.threefold_one_percent
#print axioms CYDistortion.surface_doubling_bound

-- CompactGap
#print axioms CYDistortion.eventually_event_volume_lt
#print axioms CYDistortion.upperSemicontinuous_event_volume
#print axioms CYDistortion.upperSemicontinuous_superlevel_volume
#print axioms CYDistortion.compact_uniform_gap

-- Degeneration
#print axioms CYDistortion.event_volume_tends_to_one
#print axioms CYDistortion.no_uniform_improvement
#print axioms CYDistortion.no_uniform_improvement_fixed_threshold
#print axioms CYDistortion.kummerMidpointDeficit
#print axioms CYDistortion.kummer_deficit_formula
#print axioms CYDistortion.kummer_fixed_threshold_obstruction
#print axioms CYDistortion.local_surface_constant_tends_to_one
#print axioms CYDistortion.gap_bound_from_bulk

-- DiskBracket
#print axioms CYDistortion.disk_normal_derivative
#print axioms CYDistortion.disk_coordinate_bracket
#print axioms CYDistortion.differentiable_chart_field
#print axioms CYDistortion.chart_bracket_pullback

-- Eigenbundle
#print axioms CYDistortion.eigenspace_rank_of_blocks
#print axioms CYDistortion.rootProjector
#print axioms CYDistortion.projector_exact_range
#print axioms CYDistortion.near_ratio_rank_projector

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

-- Hermitian
#print axioms CYDistortion.det_one_add_smul_eigenvalues
#print axioms CYDistortion.posDef_log_spectrum

-- Infinitesimal
#print axioms CYDistortion.tracefree_energy_decomposition
#print axioms CYDistortion.tracefree_energy_threshold
#print axioms CYDistortion.tracefree_energy_equality_iff

-- IntegratedLimit
#print axioms CYDistortion.midpointQuotient
#print axioms CYDistortion.midpointQuotient_bound
#print axioms CYDistortion.integrated_midpoint_of_dominated
#print axioms CYDistortion.integrated_midpoint_quadratic_limit

-- K3Holonomy
#print axioms CYDistortion.K3Holonomy.C2
#print axioms CYDistortion.K3Holonomy.phase
#print axioms CYDistortion.K3Holonomy.turn
#print axioms CYDistortion.K3Holonomy.phase_specialUnitary
#print axioms CYDistortion.K3Holonomy.turn_specialUnitary
#print axioms CYDistortion.K3Holonomy.no_common_eigenvector
#print axioms CYDistortion.K3Holonomy.no_common_invariant_line
#print axioms CYDistortion.K3Holonomy.specialUnitary_two_no_invariant_line

-- KummerBoundary
#print axioms CYDistortion.SurfaceMatrix
#print axioms CYDistortion.lineArea
#print axioms CYDistortion.surfaceEvent
#print axioms CYDistortion.first_coordinate_in_event
#print axioms CYDistortion.surface_event_with_trace_error
#print axioms CYDistortion.boundary_scalar_strict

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

-- KummerFrameLimit
#print axioms CYDistortion.simultaneous_frame_limit
#print axioms CYDistortion.common_linear_rate

-- KummerLinear
#print axioms CYDistortion.flat_trace_controls
#print axioms CYDistortion.adapted_square
#print axioms CYDistortion.error_row
#print axioms CYDistortion.correctedArea
#print axioms CYDistortion.corrected_area_bounds
#print axioms CYDistortion.radial_error_exact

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

-- KummerSymbol
#print axioms CYDistortion.closed_mode_symbol
#print axioms CYDistortion.symbol_sphere_identity
#print axioms CYDistortion.flat_first_line

-- KummerTail
#print axioms CYDistortion.frameBulk
#print axioms CYDistortion.columnLoss
#print axioms CYDistortion.joint_frame_tail
#print axioms CYDistortion.frameConstant
#print axioms CYDistortion.frame_constant_le
#print axioms CYDistortion.frame_deficit

-- KummerTrace
#print axioms CYDistortion.surface_diagonal_product
#print axioms CYDistortion.productTraceLoss
#print axioms CYDistortion.first_line_missed_volume
#print axioms CYDistortion.intersectionSlice
#print axioms CYDistortion.exceptionalPath
#print axioms CYDistortion.exceptional_path_intersections
#print axioms CYDistortion.exceptional_trace_rate

-- LeafAtlas
#print axioms CYDistortion.leaf_density_change
#print axioms CYDistortion.compact_leaf_graph_rigidity

-- LeafBracket
#print axioms CYDistortion.plaqueProjection
#print axioms CYDistortion.plaqueGraph
#print axioms CYDistortion.PlaqueChart
#print axioms CYDistortion.plaque_axis
#print axioms CYDistortion.plaqueGraph_center
#print axioms CYDistortion.plaque_bracket

-- LeafRigidity
#print axioms CYDistortion.kernel_bracket_test
#print axioms CYDistortion.leafDensity
#print axioms CYDistortion.leaf_density_maximum

-- LevelRecovery
#print axioms CYDistortion.shifted_superlevel_volume_tendsto

-- MatrixField
#print axioms CYDistortion.hermitian_blocks
#print axioms CYDistortion.hermitian_field_tail

-- MetricIdentification
#print axioms CYDistortion.realPlane
#print axioms CYDistortion.identify_plane_projection
#print axioms CYDistortion.realPlane_complex_invariant
#print axioms CYDistortion.identify_block_metric
#print axioms CYDistortion.parallel_distribution_nearby_attainment

-- MidpointLimit
#print axioms CYDistortion.cosh_half_quadratic_limit
#print axioms CYDistortion.midpoint_quadratic_limit

-- Mixed
#print axioms CYDistortion.mixedDensity
#print axioms CYDistortion.mixedProfile
#print axioms CYDistortion.mixedDensity_ge_profile
#print axioms CYDistortion.mixedDensity_baseline
#print axioms CYDistortion.two_level_mixed_attainment
#print axioms CYDistortion.midpoint_reciprocal

-- NearRigidity
#print axioms CYDistortion.profileDirection
#print axioms CYDistortion.profile_quotient_limit
#print axioms CYDistortion.near_ratio_closed_limit
#print axioms CYDistortion.near_ratio_global_spectrum

-- NonlinearRigidity
#print axioms CYDistortion.determinant_factor_midpoint_gap
#print axioms CYDistortion.mixedDensity_eq_profile_iff
#print axioms CYDistortion.midpoint_eq_profile_iff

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

-- NormalQuotient
#print axioms CYDistortion.negativeLine
#print axioms CYDistortion.negative_line_equation

-- OptimalLimit
#print axioms CYDistortion.shifted_midpoint_ratio_tendsto
#print axioms CYDistortion.shifted_spectral_midpoint_ratio_tendsto
#print axioms CYDistortion.moving_midpoint_ratio_cluster_bound

-- ParallelForms
#print axioms CYDistortion.cartanThree
#print axioms CYDistortion.cartanThree_zero_of_parallel

-- PauliTransport
#print axioms CYDistortion.PairScalar
#print axioms CYDistortion.PairMatrix
#print axioms CYDistortion.pairMul
#print axioms CYDistortion.pairAdd
#print axioms CYDistortion.pairMatMul
#print axioms CYDistortion.pauli
#print axioms CYDistortion.pauli_sandwich
#print axioms CYDistortion.pauli_transport
#print axioms CYDistortion.pauli_trace
#print axioms CYDistortion.pauli_displacement
#print axioms CYDistortion.bounded_error_transfer

-- Pending.Approach07
#print axioms CYDistortion.meanDefect
#print axioms CYDistortion.ClosedComparison.mean_defect
#print axioms CYDistortion.admissibleMetric
#print axioms CYDistortion.approachable
#print axioms CYDistortion.approachable_iff_movingNear
#print axioms CYDistortion.approachable_iff_parallel
#print axioms CYDistortion.approachable_iff_every_defect

-- Pending.AtlasPeriods
#print axioms CYDistortion.spectral_atlas_period_attainment

-- Pending.BlockEnergy
#print axioms CYDistortion.block_energy_sum

-- Pending.BoundaryGap07
#print axioms CYDistortion.twoLoopData
#print axioms CYDistortion.smoothProfiles
#print axioms CYDistortion.strict_scores_tend_to_one

-- Pending.BundleProjection06
#print axioms CYDistortion.real_plane_projectable
#print axioms CYDistortion.real_plane_finrank
#print axioms CYDistortion.real_plane_orthogonal
#print axioms CYDistortion.real_symmetric_of_complex
#print axioms CYDistortion.root_real_formula
#print axioms CYDistortion.root_tangent_fibre
#print axioms CYDistortion.TangentEndDifferentiable
#print axioms CYDistortion.differentiable_projector_of_affine_formula
#print axioms CYDistortion.tangentRootPlane
#print axioms CYDistortion.tangent_root_projectable
#print axioms CYDistortion.rank_projector_differentiable
#print axioms CYDistortion.rank_projector_parallel
#print axioms CYDistortion.near_ratio_tangent_projection

-- Pending.ClosedPair07
#print axioms CYDistortion.lineFundamental
#print axioms CYDistortion.closedOnSections
#print axioms CYDistortion.equalLinePeriods
#print axioms CYDistortion.ClosedComparison
#print axioms CYDistortion.ClosedComparison.periods
#print axioms CYDistortion.ClosedComparison.positive_roots

-- Pending.CompactProfile07
#print axioms CYDistortion.profileFunctions
#print axioms CYDistortion.unitProfiles
#print axioms CYDistortion.unitProfiles.to_family
#print axioms CYDistortion.uniform_to_square
#print axioms CYDistortion.compact_profile_score_eq_one

-- Pending.CutoffLimit06
#print axioms CYDistortion.cutoff_unit_regular
#print axioms CYDistortion.cutoff_square_bound
#print axioms CYDistortion.cutoff_L2_tendsto
#print axioms CYDistortion.levelCharge_congr_ae
#print axioms CYDistortion.cutoff_level_bound
#print axioms CYDistortion.cutoff_Q_of_L2
#print axioms CYDistortion.cutoff_boundary_limit
#print axioms CYDistortion.cutoff_level_le_one
#print axioms CYDistortion.cutoffFamilyScore
#print axioms CYDistortion.cutoffWeakScore
#print axioms CYDistortion.cutoff_family_bounds
#print axioms CYDistortion.cutoff_family_limit
#print axioms CYDistortion.cutoff_weak_score_limit

-- Pending.CutoffMoments07
#print axioms CYDistortion.first_second_moments
#print axioms CYDistortion.cutoff_from_regular_locus

-- Pending.CutoffPeriods07
#print axioms CYDistortion.Secant.resolvedClass
#print axioms CYDistortion.Secant.polar_cutoff
#print axioms CYDistortion.Secant.boundary_by_cutoff_periods

-- Pending.ExactRay07
#print axioms CYDistortion.parallel_closed_blocks
#print axioms CYDistortion.rayForm
#print axioms CYDistortion.parallel_ray

-- Pending.GeometricRoute06
#print axioms CYDistortion.ParallelComplexDistribution
#print axioms CYDistortion.ParallelComplexDistribution.period_attainment
#print axioms CYDistortion.spectral_rescale_form
#print axioms CYDistortion.ExactPeriodCurve
#print axioms CYDistortion.affine_projector_exact_period_curve
#print axioms CYDistortion.ParallelComplexDistribution.exact_period_curve
#print axioms CYDistortion.parallel_of_one_closed_rescaling
#print axioms CYDistortion.fixed_distribution_iff_exact_period_curve
#print axioms CYDistortion.ApproachableSplit
#print axioms CYDistortion.fixed_split_approachable_iff_parallel
#print axioms CYDistortion.moving_threshold_geometric_route

-- Pending.GlobalGap06
#print axioms CYDistortion.Secant.harmonic_floor_point
#print axioms CYDistortion.Secant.family_gap_cube
#print axioms CYDistortion.Secant.SurfacePeriods.harmonic_floor
#print axioms CYDistortion.Secant.SurfacePeriods.global_gap

-- Pending.Intersection07
#print axioms CYDistortion.Secant.Components
#print axioms CYDistortion.Secant.baseComponents
#print axioms CYDistortion.Secant.mixedArea
#print axioms CYDistortion.Secant.samePeriods
#print axioms CYDistortion.Secant.mixed_base
#print axioms CYDistortion.Secant.mixed_comm
#print axioms CYDistortion.Secant.divided
#print axioms CYDistortion.Secant.divided_sq
#print axioms CYDistortion.Secant.divided_pair
#print axioms CYDistortion.Secant.from_intersection
#print axioms CYDistortion.Secant.mean_trace_gt_one
#print axioms CYDistortion.Secant.periods_of_representative

-- Pending.KummerDescent06
#print axioms CYDistortion.Kummer.SesqSurface
#print axioms CYDistortion.Kummer.StrictHermitian
#print axioms CYDistortion.Kummer.surfaceGram
#print axioms CYDistortion.Kummer.gram_sesq
#print axioms CYDistortion.Kummer.gram_line_area
#print axioms CYDistortion.Kummer.gram_posDef
#print axioms CYDistortion.Kummer.sesq_real_smul
#print axioms CYDistortion.Kummer.SurfaceField
#print axioms CYDistortion.Kummer.tangentEnergy
#print axioms CYDistortion.Kummer.tangentLineEvent
#print axioms CYDistortion.Kummer.gram_event_iff
#print axioms CYDistortion.Kummer.closed_tangentLineEvent
#print axioms CYDistortion.Kummer.torusLift
#print axioms CYDistortion.Kummer.squareCover_center
#print axioms CYDistortion.Kummer.torusLift_center
#print axioms CYDistortion.Kummer.BiholomorphicOffFixed
#print axioms CYDistortion.Kummer.torusDerivative
#print axioms CYDistortion.Kummer.torusDerivative_bijective
#print axioms CYDistortion.Kummer.torusGram
#print axioms CYDistortion.Kummer.torusGram_fixed
#print axioms CYDistortion.Kummer.torusGram_posDef
#print axioms CYDistortion.Kummer.torusGram_det
#print axioms CYDistortion.Kummer.torusGram_event_iff
#print axioms CYDistortion.Kummer.regular_torus_ae
#print axioms CYDistortion.Kummer.measurable_torusGram₀
#print axioms CYDistortion.Kummer.squareCover_local_section
#print axioms CYDistortion.Kummer.continuousAt_free
#print axioms CYDistortion.Kummer.measurable_off_fixed
#print axioms CYDistortion.Kummer.pushed_squareMass_prob
#print axioms CYDistortion.Kummer.pushforward_extension_independent
#print axioms CYDistortion.Kummer.pushed_line_event_mass
#print axioms CYDistortion.Kummer.PulledPair
#print axioms CYDistortion.Kummer.pushed_boundary_limit
#print axioms CYDistortion.Kummer.FreeDoubleFibres
#print axioms CYDistortion.Kummer.LocalDoubleDensity
#print axioms CYDistortion.Kummer.isOpen_free_image
#print axioms CYDistortion.Kummer.squareMass_preimage_neg
#print axioms CYDistortion.Kummer.pushed_chart_mass
#print axioms CYDistortion.Kummer.measure_eq_pushed
#print axioms CYDistortion.Kummer.missed_set_null
#print axioms CYDistortion.Kummer.local_density_boundary_limit
#print axioms CYDistortion.Kummer.topSquareDensity
#print axioms CYDistortion.Kummer.topSquareDensity_of_det_one
#print axioms CYDistortion.Kummer.LocalTopSquare
#print axioms CYDistortion.Kummer.density_of_top_square
#print axioms CYDistortion.Kummer.top_square_boundary_limit

-- Pending.KummerPeriodic
#print axioms CYDistortion.Kummer.PeriodicEntry
#print axioms CYDistortion.Kummer.periodic_diagonal_mean
#print axioms CYDistortion.Kummer.PeriodicDiagonal
#print axioms CYDistortion.Kummer.axisFirst
#print axioms CYDistortion.Kummer.axisSecond
#print axioms CYDistortion.Kummer.axisStep_add
#print axioms CYDistortion.Kummer.TorusPotential
#print axioms CYDistortion.Kummer.diagonal_of_torus_potential
#print axioms CYDistortion.Kummer.periodic_product_trace
#print axioms CYDistortion.Kummer.periodic_boundary_strict
#print axioms CYDistortion.Kummer.exceptional_budget_ge
#print axioms CYDistortion.Kummer.periodic_boundary_limit

-- Pending.KummerTwoLevel
#print axioms CYDistortion.twoLevelScore
#print axioms CYDistortion.twoLevelConstant
#print axioms CYDistortion.two_level_sup
#print axioms CYDistortion.two_level_minimax
#print axioms CYDistortion.two_level_equality
#print axioms CYDistortion.two_level_extremizer
#print axioms CYDistortion.radial_atom_tail
#print axioms CYDistortion.two_level_column_tail

-- Pending.L2Geometric06
#print axioms CYDistortion.cofinal_of_event_ratio
#print axioms CYDistortion.l2_geometric_route

-- Pending.L2Projector06
#print axioms CYDistortion.cofinal_levels_iff_constant_of_l2_budget
#print axioms CYDistortion.l2_threshold_projector

-- Pending.LeafAtlasBridge
#print axioms CYDistortion.plaqueD
#print axioms CYDistortion.volumeColumn
#print axioms CYDistortion.plaqueTransition
#print axioms CYDistortion.VolumeBoxes
#print axioms CYDistortion.LeafDiskAtlas
#print axioms CYDistortion.VolumeBoxes.complexLeaf
#print axioms CYDistortion.volume_column_analytic
#print axioms CYDistortion.volume_same_point
#print axioms CYDistortion.volume_center_columns
#print axioms CYDistortion.compact_plaque_stationary
#print axioms CYDistortion.compact_plaque_bracket

-- Pending.LeafConnection
#print axioms CYDistortion.LeafData
#print axioms CYDistortion.leaf_geodesic_pairing
#print axioms CYDistortion.parallel_of_leaf_atlases

-- Pending.LevelTransfer06
#print axioms CYDistortion.levelCharge
#print axioms CYDistortion.cofinalLevels
#print axioms CYDistortion.transfer_level
#print axioms CYDistortion.cofinal_transfer
#print axioms CYDistortion.cofinal_levels_congr_L2
#print axioms CYDistortion.fixed_levels_iff

-- Pending.LinePairing07
#print axioms CYDistortion.Secant.lineCos
#print axioms CYDistortion.Secant.lineCos_comm
#print axioms CYDistortion.Secant.lineCos_sq
#print axioms CYDistortion.Secant.lineCos_self
#print axioms CYDistortion.Secant.LineForm
#print axioms CYDistortion.Secant.polar
#print axioms CYDistortion.Secant.polar_comm
#print axioms CYDistortion.Secant.polar_self
#print axioms CYDistortion.Secant.aligned
#print axioms CYDistortion.Secant.inclined
#print axioms CYDistortion.Secant.aligned_norm
#print axioms CYDistortion.Secant.inclined_norm
#print axioms CYDistortion.Secant.paired_dot
#print axioms CYDistortion.Secant.component_polarization
#print axioms CYDistortion.Secant.polarized_self
#print axioms CYDistortion.Secant.component_periods

-- Pending.LoopObstruction07
#print axioms CYDistortion.K3Holonomy.ParallelAlong
#print axioms CYDistortion.K3Holonomy.TransportChain
#print axioms CYDistortion.K3Holonomy.normalSq
#print axioms CYDistortion.K3Holonomy.normalSq_eq_zero
#print axioms CYDistortion.K3Holonomy.normalSq_derivWithin
#print axioms CYDistortion.K3Holonomy.normalSq_segment
#print axioms CYDistortion.K3Holonomy.transport_chain_mem
#print axioms CYDistortion.K3Holonomy.RealizesLoop
#print axioms CYDistortion.K3Holonomy.no_parallel_line_of_loops

-- Pending.MainSurface07
#print axioms CYDistortion.nearAtSurface
#print axioms CYDistortion.weightedMoment
#print axioms CYDistortion.smallWeightedMoment
#print axioms CYDistortion.nearAtSurface.has_constant
#print axioms CYDistortion.global_moment_bound
#print axioms CYDistortion.smallWeightedMoment.has_constant
#print axioms CYDistortion.parallel_near_and_zero
#print axioms CYDistortion.surface_equivalences

-- Pending.MovingSurface07
#print axioms CYDistortion.profileGraph
#print axioms CYDistortion.movingNear
#print axioms CYDistortion.movingNear.has_constant
#print axioms CYDistortion.movingNear_iff_parallel

-- Pending.MovingThreshold06
#print axioms CYDistortion.moving_threshold_saturation
#print axioms CYDistortion.continuous_spectral_budget
#print axioms CYDistortion.moving_threshold_projector

-- Pending.Normalize07
#print axioms CYDistortion.closedOnSections.mix
#print axioms CYDistortion.closedOnSections.solve_right
#print axioms CYDistortion.RawComparison
#print axioms CYDistortion.normalizedLineProfile
#print axioms CYDistortion.lineFundamental_split
#print axioms CYDistortion.RawComparison.normalize_of_pos
#print axioms CYDistortion.RawComparison.scale_pos
#print axioms CYDistortion.RawComparison.normalize
#print axioms CYDistortion.RawComparison.to_closed
#print axioms CYDistortion.ClosedComparison.to_raw
#print axioms CYDistortion.ClosedComparison.profile_eq
#print axioms CYDistortion.rawComparison_iff_unique_profile

-- Pending.PlaqueAnalytic
#print axioms CYDistortion.LeafCR
#print axioms CYDistortion.analytic_plaque_variation
#print axioms CYDistortion.analytic_volume_minor

-- Pending.PrimitiveCriterion07
#print axioms CYDistortion.signedBlock
#print axioms CYDistortion.primitiveProfiles
#print axioms CYDistortion.primitive_unit
#print axioms CYDistortion.closedLineCharts
#print axioms CYDistortion.constant_primitive_parallel
#print axioms CYDistortion.parallel_constant_primitive
#print axioms CYDistortion.primitive_score_iff_parallel

-- Pending.ProfileGraph07
#print axioms CYDistortion.compactOver
#print axioms CYDistortion.compactOver.of_sphere
#print axioms CYDistortion.compact_profiles_of_sphere

-- Pending.RealLineEvent07
#print axioms CYDistortion.stretchRoot
#print axioms CYDistortion.stretchRoot_gt
#print axioms CYDistortion.stretchRoot_le
#print axioms CYDistortion.lineAreaAt
#print axioms CYDistortion.lineEventAt
#print axioms CYDistortion.line_bounds
#print axioms CYDistortion.ClosedComparison.event

-- Pending.SecantEnergy06
#print axioms CYDistortion.Secant.dot_bound
#print axioms CYDistortion.Secant.gram_of_coordinates
#print axioms CYDistortion.Secant.remainder
#print axioms CYDistortion.Secant.remainder_rigidity
#print axioms CYDistortion.Secant.normalize_period
#print axioms CYDistortion.Secant.remainder_mass
#print axioms CYDistortion.Secant.covariance_nonneg
#print axioms CYDistortion.Secant.covariance_eq_iff

-- Pending.SecantRigidity07
#print axioms CYDistortion.Secant.square_from_profiles
#print axioms CYDistortion.Secant.limiting_constant
#print axioms CYDistortion.Secant.limiting_constant_of_intersections

-- Pending.SecantTransfer06
#print axioms CYDistortion.Secant.comparison
#print axioms CYDistortion.Secant.comparison_integral
#print axioms CYDistortion.Secant.strong_comparison
#print axioms CYDistortion.Secant.levels_of_tangent_limit

-- Pending.SmoothGap07
#print axioms CYDistortion.strict_interior_of_loops

-- Pending.SpectralEvents
#print axioms CYDistortion.spectralAmplitude
#print axioms CYDistortion.spectralAmplitude_continuous
#print axioms CYDistortion.spectralAmplitude_bound
#print axioms CYDistortion.spectral_event_rank_projector

-- Pending.SpectralLeaf
#print axioms CYDistortion.CartanForm
#print axioms CYDistortion.cartan_form_mix
#print axioms CYDistortion.spectralBlock
#print axioms CYDistortion.spectral_block_data
#print axioms CYDistortion.parallel_of_spectral_forms

-- Pending.SurfaceRoute06
#print axioms CYDistortion.surface_periods_parallel

-- Pending.SurfaceSecant06
#print axioms CYDistortion.Secant.SurfacePeriods
#print axioms CYDistortion.Secant.SurfacePeriods.distance
#print axioms CYDistortion.Secant.surface_subsequence

-- Pending.ThresholdExtraction
#print axioms CYDistortion.positive_threshold_subsequence
#print axioms CYDistortion.near_sequence_rank_projector

-- Pending.TorusSlices
#print axioms CYDistortion.Kummer.squareMass
#print axioms CYDistortion.Kummer.axisStep
#print axioms CYDistortion.Kummer.continuous_axisStep
#print axioms CYDistortion.Kummer.periodic_axisStep
#print axioms CYDistortion.Kummer.almost_every_regular_circle
#print axioms CYDistortion.Kummer.AxisDerivative
#print axioms CYDistortion.Kummer.axis_derivative_mean

-- Pending.VolumeMaximum
#print axioms CYDistortion.volume_family_stationary

-- Pending.VolumePlaque
#print axioms CYDistortion.normalContraction
#print axioms CYDistortion.volume_horizontal
#print axioms CYDistortion.volume_graph_eq

-- Pending.VolumeRecenter
#print axioms CYDistortion.volPlus
#print axioms CYDistortion.volMinus
#print axioms CYDistortion.split_normal_covector
#print axioms CYDistortion.change_normal_coefficients
#print axioms CYDistortion.normal_center_change
#print axioms CYDistortion.normal_disk_change

-- Pending.WeightedCovariance06
#print axioms CYDistortion.Secant.weightedSquare
#print axioms CYDistortion.Secant.weighted_point
#print axioms CYDistortion.Secant.weighted_covariance

-- Pending.WeightedTrace06
#print axioms CYDistortion.WeightedTrace.pair
#print axioms CYDistortion.WeightedTrace.swap
#print axioms CYDistortion.WeightedTrace.square_factor
#print axioms CYDistortion.WeightedTrace.inverse_difference
#print axioms CYDistortion.WeightedTrace.trace_difference
#print axioms CYDistortion.WeightedTrace.split
#print axioms CYDistortion.WeightedTrace.pythagoras_point
#print axioms CYDistortion.WeightedTrace.integrated_orthogonality
#print axioms CYDistortion.WeightedTrace.error_identity

-- PeriodAttainment
#print axioms CYDistortion.parallel_distribution_period_attainment

-- PotentialClasses
#print axioms CYDistortion.LineRegular
#print axioms CYDistortion.potentialSpace
#print axioms CYDistortion.different_potential_classes
#print axioms CYDistortion.splitDiagonal
#print axioms CYDistortion.split_diagonal_identity
#print axioms CYDistortion.split_periods_tendsto

-- PotentialObstruction
#print axioms CYDistortion.chartLine
#print axioms CYDistortion.chartLeviDiagonal
#print axioms CYDistortion.exists_nonpositive_levi_diagonal
#print axioms CYDistortion.no_global_levi_potential

-- SharpCurve
#print axioms CYDistortion.planeDistortionEvent
#print axioms CYDistortion.split_curve_attains_midpoint

-- SharpDeformation
#print axioms CYDistortion.rescale_apply_projections
#print axioms CYDistortion.rescale_uniform_bound
#print axioms CYDistortion.nearby_exact_fibre_attainment
#print axioms CYDistortion.split_metric_has_no_global_potential
#print axioms CYDistortion.nearby_split_curve

-- Spectral
#print axioms CYDistortion.traceProfile
#print axioms CYDistortion.block_trace_bounds
#print axioms CYDistortion.balanced_trace_baseline
#print axioms CYDistortion.traceProfile_gt_dim
#print axioms CYDistortion.two_level_attainment

-- SpectralSign
#print axioms CYDistortion.global_two_value_spectrum
#print axioms CYDistortion.smooth_flipped_endomorphism
#print axioms CYDistortion.hermitian_two_value_polynomial
#print axioms CYDistortion.hermitian_two_value_real_identity
#print axioms CYDistortion.hermitian_two_value_splitting

-- SplitPencil
#print axioms CYDistortion.orthogonalRescale
#print axioms CYDistortion.orthogonalRescale_on_plane
#print axioms CYDistortion.orthogonalRescale_on_complement
#print axioms CYDistortion.planeVolumeFactor
#print axioms CYDistortion.planeVolumeFactor_orthogonalRescale
#print axioms CYDistortion.orthogonalRescale_pencil_det
#print axioms CYDistortion.orthogonalRescale_unit_det

-- SplitRicci
#print axioms CYDistortion.frameGram
#print axioms CYDistortion.frameGram_det
#print axioms CYDistortion.split_chart_logdet_levi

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

-- TangentRigidity
#print axioms CYDistortion.closed_event_budget_equality
#print axioms CYDistortion.tangentEnergy
#print axioms CYDistortion.tangent_budget_equality_forces_splitting_spectrum

-- TwoTraceStability
#print axioms CYDistortion.trace_loss_of_missed_stretch
#print axioms CYDistortion.trace_loss_separating_pair
#print axioms CYDistortion.missed_stretch_measure
#print axioms CYDistortion.missed_mass_from_trace_budget

-- UniformFamily
#print axioms CYDistortion.uniform_closed_event_family

-- Volume
#print axioms CYDistortion.event_volume_budget
#print axioms CYDistortion.two_trace_volume_budget
#print axioms CYDistortion.disjoint_event_volume_budget
#print axioms CYDistortion.strict_event_volume_budget
