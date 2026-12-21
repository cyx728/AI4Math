module
public import TangentRigidity
import all TangentRigidity
public section
namespace CYDistortion
theorem block_energy_sum {k l : ℕ} {X : Type*} (a : X → Fin k → ℝ) (b : X → Fin l → ℝ)
    (x : X) : (∑ i, (Sum.elim (a x) (b x) i)^2) = tangentEnergy a b x := by
  simp [Fintype.sum_sum_type, tangentEnergy]
end CYDistortion
