import Mathlib

def wishpool_target_prop : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      sInf {x : ℝ | ∃ z : ℂ,
        ‖z - 2‖ ≤ 1 ∧ x = ‖Finset.sum (Finset.range n) (fun k => z ^ k) / z‖})
    Filter.atTop (nhds (2 * Real.pi))
