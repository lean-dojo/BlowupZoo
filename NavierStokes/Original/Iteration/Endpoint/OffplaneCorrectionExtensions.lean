/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Endpoint.TerminalExtensions
import NavierStokes.Original.Mean.Gauge.Potential.VariableMean
import NavierStokes.Original.Waves.Periodic.PhaseAssembly

/-!
# One-sided extension of the diagonal sum at a nonzero axial endpoint

For the derivative limits of Lemma 10.2, the diagonal sum of Proposition 9.9 has to be continued
past the terminal time at points with `x₃ ≠ 0`. Near such a point the extended `q` coordinate stays
above a positive bound, so only finitely many scaled cutoffs are nonzero.
`diagonal_extension` combines one-sided extensions of these finitely many stages, with the same
scalar cutoffs evaluated at the extended `q`, into a one-sided extension of the whole sum.

## Main definitions

* `physicalQExtension`: the extended `q` coordinate.

## Main results

* `diagonal_extension`: the one-sided extension of the diagonal sum.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.2: the finitely many nonzero cutoff terms of Proposition 9.9 at points with
  `z ≠ 0`.
-/

open NavierStokes.ProblemStatement (SpaceTime)

noncomputable section

namespace NavierStokes.OffplaneCorrectionExtensions

open Set Filter Function
open scoped Topology ContDiff BigOperators

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The `q` coordinate of the Cartesian endpoint extension. -/
noncomputable def physicalQExtension (h : ℝ) (w : SpaceTime) : ℝ :=
  (EndpointCoordinates.cartesianExtension h w).1

/-- Before the terminal time the extended `q` coordinate is the physical `q`. -/
theorem physicalQExtension_eq {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {w : SpaceTime} (ht : w.1 < 1) : physicalQExtension h w = PhysicalWaveSum.physicalQ h w :=
  congrArg Prod.fst (EndpointCoordinates.cartesianExtension_eq_physical hh hh1 ht)

/-- Near a point with `x₃ ≠ 0` only finitely many stages of the diagonal sum survive, so one-sided
extensions of the stages combine, with the same scalar cutoffs, into a one-sided extension of
the sum. -/
theorem diagonal_extension {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {F : ℕ → SpaceTime → V}
    {x : ℝ^3} (hx : x 2 ≠ 0)
    (he : ∀ j, Nonempty (JointResidualLimits.OneSidedExtension (F j) x)) :
    Nonempty (JointResidualLimits.OneSidedExtension
      (SolenoidalDiagonal.potentialSum a (PhysicalWaveSum.physicalQ h) F) x) := by
  classical
  obtain ⟨U, hU, hxU, hUD, _, _, hqU⟩ :=
    EndpointCoordinates.cartesian_endpoint_neighborhood hh hh1 hx
  obtain ⟨N, hN⟩ := SmoothCutoffs.scaledCutoffs_zero_on_common_neighborhood a ha
    (EndpointCoordinates.endpointRoot_pos (2 * h) hx)
  let e : ∀ j, JointResidualLimits.OneSidedExtension (F j) x := fun j ↦ Classical.choice (he j)
  let D : Set SpaceTime := U ∩ ⋂ j ∈ Finset.range N, (e j).domain
  have hD : IsOpen D := hU.inter (isOpen_biInter_finset fun j _ ↦ (e j).isOpen)
  have hxD : (1, x) ∈ D := ⟨hxU, mem_iInter.mpr fun j ↦ mem_iInter.mpr fun _ ↦ (e j).mem⟩
  have hsub (j : ℕ) (hj : j ∈ Finset.range N) : D ⊆ (e j).domain :=
    fun w hw ↦ mem_iInter.mp (mem_iInter.mp hw.2 j) hj
  have hq : ContDiffOn ℝ ∞ (physicalQExtension h) D :=
    (EndpointCoordinates.cartesianExtension_smoothOn hh hh1).fst.mono (fun _ hw ↦ hUD hw.1)
  refine ⟨{
    value := fun w ↦ ∑ j ∈ Finset.range N,
      SmoothCutoffs.scaledCutoff (a j) (physicalQExtension h w) • (e j).value w
    domain := D
    isOpen := hD
    mem := hxD
    smooth := ?_
    agrees := ?_ }⟩
  · exact ContDiffOn.sum fun j hj ↦
      ((SmoothCutoffs.scaledCutoff_contDiff (a j)).comp_contDiffOn hq).smul
        ((e j).smooth.mono (hsub j hj))
  · intro w hw
    have hqt := physicalQExtension_eq hh hh1 hw.2.1
    have hlow :
        EndpointCoordinates.endpointRoot (2 * h) (x 2) / 2 < PhysicalWaveSum.physicalQ h w :=
      hqt ▸ (hqU w hw.1.1).1
    have hsum : SolenoidalDiagonal.potentialSum a (PhysicalWaveSum.physicalQ h) F w =
        ∑ j ∈ Finset.range N,
          SolenoidalDiagonal.cutStage a (PhysicalWaveSum.physicalQ h) F j w := by
      apply tsum_eq_sum
      intro j hj
      simp only [SolenoidalDiagonal.cutStage, hN j
        (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hj)) _ hlow, zero_smul]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans hsum.symm
    change SmoothCutoffs.scaledCutoff (a j) (physicalQExtension h w) • (e j).value w =
      SmoothCutoffs.scaledCutoff (a j) (PhysicalWaveSum.physicalQ h w) • F j w
    rw [hqt, (e j).agrees ⟨hsub j hj hw.1, hw.2⟩]

end NavierStokes.OffplaneCorrectionExtensions
