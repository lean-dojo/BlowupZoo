/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.ProblemStatement
import NavierStokes.Analysis.Smooth.Cutoffs
import PDE.Common.Euclidean

/-!
# A smooth force cutoff separated from initial time

Lemma 10.3 asks for a force in `C_c^∞(ℝ³ × (0, ∞))`. The flow is at rest before time `3/8`,
so a time cutoff equal to one on `[3/8, 1]` and supported in `[1/16, 21/16]` leaves the
equation unchanged there and turns a force with fixed compact spatial support into one with
compact support in strictly positive time.

## Main definitions

* `timeCutoff`: the smooth time cutoff, one on `[3/8, 1]`.
* `force`: the force multiplied by the time cutoff.

## Main results

* `force_compactPositiveTimeSupport`: the cut force has compact support in positive time.

## Implementation notes

The paper reads the positive-time support off (10.2) and the construction of `p`: the fields
vanish near `t = 0`, so the force does too. We multiply the force by `timeCutoff` instead, so
`force_compactPositiveTimeSupport` needs only the spatial support of the force; its time support
comes from the cutoff alone.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 10.3: the support of the force in positive time.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace NavierStokesR3.PositiveTimeForce

open ProblemStatement

/-- A smooth time cutoff, equal to one on `[3/8, 1]` and supported in `[1/16, 21/16]`. -/
def timeCutoff (t : ℝ) : ℝ :=
  NavierStokes.SmoothCutoffs.cutoff ((8 / 5 : ℝ) * (t - 11 / 16))

/-- The time cutoff is smooth. -/
private theorem timeCutoff_contDiff : ContDiff ℝ ∞ timeCutoff :=
  NavierStokes.SmoothCutoffs.cutoff_contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- The time cutoff equals one on `[3/8, 1]`. -/
private theorem timeCutoff_eq_one {t : ℝ} (ht : t ∈ Icc (3 / 8 : ℝ) 1) :
    timeCutoff t = 1 := by
  apply NavierStokes.SmoothCutoffs.cutoff_one_of_abs_le
  rw [abs_le]
  constructor <;> nlinarith [ht.1, ht.2]

/-- The time cutoff vanishes outside `[1/16, 21/16]`. -/
private theorem timeCutoff_eq_zero {t : ℝ} (ht : t ∉ Icc (1 / 16 : ℝ) (21 / 16)) :
    timeCutoff t = 0 := by
  apply NavierStokes.SmoothCutoffs.cutoff_zero_of_one_le_abs
  rw [le_abs']
  rcases not_and_or.mp ht with h | h
  · exact Or.inl (by linarith [lt_of_not_ge h])
  · exact Or.inr (by linarith [lt_of_not_ge h])

/-- The force multiplied by the time cutoff. -/
def force (f : VelocityField) : VelocityField :=
  fun z ↦ timeCutoff z.1 • f z

/-- The time-cut force is smooth when the force is. -/
theorem force_contDiff {f : VelocityField} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (force f) :=
  (timeCutoff_contDiff.comp contDiff_fst).smul hf

/-- The time-cut force agrees with the force on `[3/8, 1]`. -/
theorem force_eq {f : VelocityField} {t : ℝ}
    (ht : t ∈ Icc (3 / 8 : ℝ) 1) (x : ℝ^3) : force f (t, x) = f (t, x) := by
  simp only [force, timeCutoff_eq_one ht, one_smul]

/-- The time-cut force vanishes wherever the force does. -/
theorem force_eq_zero {f : VelocityField} {t : ℝ} {x : ℝ^3}
    (hf : f (t, x) = 0) : force f (t, x) = 0 := by
  simp only [force, hf, smul_zero]

/-- For a force vanishing off a compact `K`, the time-cut force is supported in
`[1/16, 21/16] × K`, a compact set in positive time. -/
theorem force_compactPositiveTimeSupport {f : VelocityField} {K : Set ℝ^3}
    (hK : IsCompact K) (hf : ∀ t x, x ∉ K → f (t, x) = 0) :
    CompactPositiveTimeSupport (force f) := by
  have hs : tsupport (force f) ⊆ Icc (1 / 16 : ℝ) (21 / 16) ×ˢ K := by
    apply closure_minimal _ (isClosed_Icc.prod hK.isClosed)
    rintro ⟨t, x⟩ hz
    constructor
    · by_contra ht
      exact hz (by simp only [force, timeCutoff_eq_zero ht, zero_smul])
    · by_contra hx
      exact hz (force_eq_zero (hf t x hx))
  constructor
  · exact (isCompact_Icc.prod hK).of_isClosed_subset isClosed_closure hs
  · intro z hz
    have ht := (hs hz).1.1
    exact ⟨by change 0 < z.1; linarith, mem_univ _⟩

end NavierStokesR3.PositiveTimeForce
