/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Candidate.Compact
import NavierStokes.Actual.Iteration.Candidate.Assembly

/-!
# The selected sums give a compact whole-space candidate

`selected_compact_candidate` extracts from `SelectedCandidateAssembly.selected_witness` the
potential, direct field and pressure sums of Proposition 9.9 and localizes them with
`of_localized_fields`, giving a compactly supported whole-space flow with the properties
used in Proposition 10.1.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 10.1, applied to the sums of Proposition 9.9.
-/

noncomputable section

namespace NavierStokes.R3CompactCandidate

open ProblemStatement

/-- Some compactly supported whole-space flow has the candidate `Properties`. -/
theorem selected_compact_candidate :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, Properties u p f := by
  obtain ⟨_, _, _, _, _, _, hc, _⟩ := SelectedCandidateAssembly.selected_witness
  exact ⟨_, _, _, of_localized_fields hc⟩

end NavierStokes.R3CompactCandidate
