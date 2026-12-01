/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.GramChecks
public import DeGregorio.Stability.Refined.Canonical.GramSums.Bounds
public import DeGregorio.Stability.Refined.Canonical.GramTrace

/-!
# The refined signed Gram trace

The replayed canonical cell enclosures and both analytic endpoint estimates
bound all thirty-six improper integrals. Signed interval matrix arithmetic
then gives the fourth-trace bound for the refined moment matrix.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 8.1: the entries of `X` are inner products of the vectors `η_i` of
  (8.23), and (8.27) with `p = 4` gives `C* < 1` once `tr(X⁴) < 16`.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open PDE.Analysis CAS.Continuum Profiles MeasureTheory Set
open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)
local notation "W₀" => Refined.boundaryWeight 10 A₀ refinedCoefficientRightDeriv φ
local notation "n₀" => Refined.numerators 10 A₀ refinedCoefficientRightDeriv

/-- Every signed Gram integral belongs to its checked compact rational interval. -/
private theorem gramMomentRange_mem (i j : Fin 3 × Bool) :
    (gramMomentRange i j).MemReal
      (∫ x in Ioo (0 : ℝ) 10, n₀ i x * n₀ j x / W₀ x) :=
  gramMomentRange_mem_of_row (GramSums.gram_moment_rows i)
    (gramGlobalIntegralRange_mem gramCellBox_contained i j)

/-- The paired refined moment matrix has fourth trace strictly below `9.8`. -/
theorem trace_pairedMomentMatrix_four_lt :
    Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo (0 : ℝ) 10))
      W₀ n₀ momentPairSwap ^ 4) < (49 / 5 : ℝ) :=
  trace_four_lt_of_gramPairedRange
    (fun i j ↦ gramMomentRange_mem (momentPairSwap i) j)

end DeGregorio.Stability.Refined.Canonical
