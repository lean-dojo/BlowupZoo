/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Midpoint
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Transition
public import CAS.Numerics.SlotBlocks
public import CAS.Continuum.Interval.Elementary.Log

/-! # Rational candidate rows for the two moment integrals

Separate finite checks verify these integer rows. The transition rows preserve
the cutoff dependence; the midpoint rows enclose both regularized
kernels with the full logarithmic Taylor error. Each field is embedded from
`candidates.json` as its own table, in blocks of 128 natural slots of 32 bits.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open CAS.Numerics

/-- Proposed upper bounds for the origin factor on the transition panels. -/
def transitionOriginUpperBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "../candidates.json") "transitionRows"
    "originUpper" 1600

/-- Proposed upper bounds for the reflected factor on the transition panels. -/
def transitionEndpointUpperBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "../candidates.json") "transitionRows"
    "endpointUpper" 1600

/-- Proposed lower bounds for the cutoff on the transition panels. -/
def transitionCutoffLowerBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "../candidates.json") "transitionRows"
    "cutoffLower" 1600

/-- Proposed upper bounds for the cutoff on the transition panels. -/
def transitionCutoffUpperBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "../candidates.json") "transitionRows"
    "cutoffUpper" 1600

/-- Candidate for transition panel `i`; missing rows return the default interval.
Only the complete checked transition domain enters the real estimates. -/
def transitionRow (i : ℕ) : TransitionRow :=
  if i < 1600 then
    ⟨blockSlot 32 128 transitionOriginUpperBlocks i,
      blockSlot 32 128 transitionEndpointUpperBlocks i,
      blockSlot 32 128 transitionCutoffLowerBlocks i,
      blockSlot 32 128 transitionCutoffUpperBlocks i⟩
  else ⟨0, 0, 0, 1000000⟩

/-- Proposed upper bounds for the origin kernel at the midpoints. -/
def kernelOriginUpperBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "../candidates.json") "kernelRows" "originUpper"
    7999

/-- Proposed upper bounds for the reflected kernel at the midpoints. -/
def kernelEndpointUpperBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "../candidates.json") "kernelRows" "endpointUpper"
    7999

/-- Candidate for midpoint `i`; lookup outside the proposal table returns zero. -/
def kernelRow (i : ℕ) : KernelRow :=
  if i < 7999 then
    ⟨blockSlot 32 128 kernelOriginUpperBlocks i, blockSlot 32 128 kernelEndpointUpperBlocks i⟩
  else ⟨0, 0⟩

/-- Numerator of the panelwise denominator bound, with denominator `10^12`. -/
def denominatorNumerator (i : ℕ) : ℤ :=
  if 3200 ≤ i ∧ i < 4800 then (transitionRow (i - 3200)).denominatorUpper
  else (Majorant.row i).denominatorUpper * 1000000

/-- Integer numerator of one midpoint contribution including its curvature remainder. -/
def momentNumerator (endpoint : Bool) (i : ℕ) : ℤ :=
  let K := if endpoint then (kernelRow i).endpointUpper else (kernelRow i).originUpper
  let C := if endpoint ∧ 7920 ≤ i then 500000 else 10000
  denominatorNumerator i * (384 * K + 25 * C)

/-- The complete finite numerical certificate for one midpoint row. -/
def MidpointRowCheck (i : ℕ) : Prop :=
  if hi : i < 7999 then MidpointCheck ⟨i, hi⟩ (kernelRow i) else False

instance (i : ℕ) : Decidable (MidpointRowCheck i) := by
  unfold MidpointRowCheck
  split <;> infer_instance

open CAS.Continuum.RationalInterval in
/-- The point logarithm `logPointIntervalWith` depends on its argument only, not on the proof of
its positivity. -/
theorem logPointIntervalWith_congr {terms : ℕ} {q q' : ℚ} (e : q = q') (h : 0 < q)
    (h' : 0 < q') : logPointIntervalWith terms q h = logPointIntervalWith terms q' h' := by
  subst e
  rfl

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
