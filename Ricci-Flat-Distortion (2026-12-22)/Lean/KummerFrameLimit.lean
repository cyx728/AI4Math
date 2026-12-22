module
public import KummerTail
import Mathlib.Tactic.Linarith
public section
open MeasureTheory Filter
open scoped Topology
namespace CYDistortion
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Only three scalar convergence-in-measure statements are required.
The optimizing thresholds, common good sets, and values of the functional
are constructed internally. -/
theorem simultaneous_frame_limit (F : ℕ → X → CorrectionRows)
    (hx : ∀ t : ℝ, 0 < t → Tendsto (fun j => columnLoss μ (F j) t FlatTriple.x) atTop (𝓝 0))
    (hy : ∀ t : ℝ, 0 < t → Tendsto (fun j => columnLoss μ (F j) t FlatTriple.y) atTop (𝓝 0))
    (hz : ∀ t : ℝ, 0 < t → Tendsto (fun j => columnLoss μ (F j) t FlatTriple.z) atTop (𝓝 0)) :
    Tendsto (fun j => frameConstant μ (F j)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    let t : ℝ := min ((1-c)/8) (1/2)
    have ht : 0 < t := lt_min (by linarith) (by linarith)
    have hs : 2*t ≤ 1 := by linarith only [show t ≤ 1/2 from min_le_right _ _]
    have hc' : t ≤ (1-c)/8 := min_le_left _ _
    filter_upwards [(tendsto_order.mp (hx t ht)).2 t ht,
      (tendsto_order.mp (hy t ht)).2 t ht, (tendsto_order.mp (hz t ht)).2 t ht]
      with j h₁ h₂ h₃
    linarith only [h₁,h₂,h₃,hc',ht,frame_deficit μ (F j) ht hs]
  · intro c hc
    exact Eventually.of_forall fun j => (frame_constant_le μ (F j)).trans_lt hc

/-- Finite scale estimate for three weak bounds at the same threshold.
No saturation or limiting value of the frame functional is an assumption. -/
theorem common_linear_rate (F : X → CorrectionRows) {t C : ℝ} (ht : 0 < t) (hs : 2*t ≤ 1)
    (hx : t*columnLoss μ F t FlatTriple.x ≤ C*t^2)
    (hy : t*columnLoss μ F t FlatTriple.y ≤ C*t^2)
    (hz : t*columnLoss μ F t FlatTriple.z ≤ C*t^2) :
    0 ≤ 1-frameConstant μ F ∧ 1-frameConstant μ F ≤ (2+3*C)*t := by
  refine ⟨sub_nonneg.mpr (frame_constant_le μ F),?_⟩
  apply le_of_mul_le_mul_left _ ht
  have h := mul_le_mul_of_nonneg_left (frame_deficit μ F ht hs) ht.le
  linarith only [h,hx,hy,hz]

end CYDistortion

