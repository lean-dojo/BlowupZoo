/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.SlopeResidual.Conclusion
public import DeGregorio.Certificates.SlopeResidual.Rows

/-!
# Global numerical certificate for the public coarse values and exact-mesh slopes

All 8001 endpoint-normalized values are replayed through thirty simultaneous
binary64 sweeps in the source's operation order. Each is finite and lies in
`[-4,0]`; every interior value is strictly negative. Exact rational decodings
identify the values used by the independently generated binary64 slope candidate.

The exact tridiagonal residual is checked at every row, including the natural
left equation and prescribed exact backward-difference right equation. The
proved dominance-margin bound then controls the candidate's sup-norm error
against the unique exact C² slopes on `i/800`.

The construction is the exact-mesh one specified here, not the MATLAB coarse
spline on its rounded grid. The PDE residual is certified separately in `Residual`.
-/

@[expose] public section

namespace DeGregorio.Profiles.GlobalReplay

open FloatLib.Floats.Formats.BinaryInterchange CAS.Splines HermiteSlopeSystem

/-- The literal integer data have the exact real values of the full replayed profile. -/
theorem all_values_eq (i : Fin 8001) :
    Model.toReal (smoothedProfile 30 i) = certifiedValues i :=
  (all_nodes_certified i).value_eq

/-- Every interior nodal value is strictly negative. -/
theorem interior_values_negative (i : Fin 8001) (hi : 0 < i.val ∧ i.val < 8000) :
    Model.toReal (smoothedProfile 30 i) < 0 :=
  (all_nodes_certified i).value_negative hi

/-- The certified error radius is strictly positive. -/
theorem slopeError_pos : 0 < slopeError := by
  norm_num [slopeError, residualBudget, denominator]

/-- The checked integer residual budget bounds the global sup-norm slope error. -/
theorem global_slope_error :
    ‖candidateSlopes - exactSlopes‖ ≤ slopeError :=
  slope_error_of_nodes all_nodes_certified

/-- A rational interval around each explicit candidate encloses the exact C² slope. -/
theorem exact_slopes_mem (i : Fin 8001) :
    exactSlopes i ∈ Set.Icc
      (candidateSlopes i - slopeError)
      (candidateSlopes i + slopeError) := by
  have hi := (pi_norm_le_iff_of_nonneg slopeError_pos.le).mp global_slope_error i
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_le] at hi
  constructor <;> linarith [hi.1, hi.2]

end DeGregorio.Profiles.GlobalReplay
