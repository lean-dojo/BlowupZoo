/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourceBounds
public import DeGregorio.Stability.Nonlocal.Canonical.MomentTable.Kernel

/-!
# The accumulated rounding error in the canonical convolutions

The imported files check all source coefficients and all logarithmic moments.
The same error bound covers every target midpoint, both reflections, and the
first three jets. Evaluating the resulting rational convolutions is still a
separate finite calculation.
-/

@[expose] public section

open PDE.Analysis CAS.Splines DeGregorio.Profiles
open CAS.Analysis
open DeGregorio.Certificates.Residual
open scoped BigOperators

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- The accumulated kernel error is less than `10⁻¹⁵` on every midpoint. -/
theorem midpointSum_error (k : Fin 3) (reflected : Bool) (j : Fin 8000) :
    |(∑ i : Fin 8000,
        polynomialLogPanel (Polynomial.derivative^[k.val]
            (profilePanel GlobalReplay.candidateSlopes i))
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i)
          (if reflected then -(referenceMidpointQ j : ℝ) else referenceMidpointQ j)) -
      ∑ r : Fin 4,
        (Polynomial.ofFn 8000 (fun i ↦ (candidateCenteredCoefficients k.val i r : ℝ)) *
          Polynomial.ofFn 24000 (fun i ↦ (MomentTable.kernel r i : ℝ))).coeff
          (momentProductIndex reflected j)| < 1 / 10 ^ 15 := by
  refine (candidateMidpointSum_error k.val reflected j
    (fun r i ↦ (MomentTable.kernel r i : ℝ))
    (fun r ↦ (storedMomentRadius r : ℝ)) MomentTable.kernel_error).trans_lt ?_
  calc
    _ ≤ ∑ r : Fin 4, (1600000 : ℝ) * (storedMomentRadius r : ℝ) := by
      apply Finset.sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_right (jetCoefficient_mass_le k r)
      unfold storedMomentRadius
      positivity
    _ < 1 / 10 ^ 15 := by
      norm_num [Fin.sum_univ_succ, storedMomentRadius]

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
