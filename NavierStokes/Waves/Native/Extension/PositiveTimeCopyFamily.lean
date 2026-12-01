/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Physical.LocalCopyBounds

/-!
# Positive lift-time localization of copy amplitudes

The blowup statement of the paper concerns times before the terminal time, and the physical wave
sum of §9.5 is evaluated through a common lift whose time coordinate is positive exactly before
terminal time. The amplitude of a copy family is gated to zero outside positive lift time. The gate
changes nothing else, so carrier bounds and support cells carry over, and all physical copy fields
and their ambient jets agree with the original fields before terminal time.
-/

open NavierStokes.PhysicalGraphBounds (LiftPoint)

noncomputable section

namespace NavierStokes.PositiveTimeCopyFamily

open Set Function Filter ProblemStatement PhysicalCopyBounds
open PhysicalWaveSum (WaveIndex commonLift preterminal)
open scoped Topology ContDiff BigOperators

/-- Lift points with positive lift time. -/
def liftPast : Set LiftPoint := {x | 0 < x.1.1}

/-- Positive lift time is an open condition. -/
theorem liftPast_open : IsOpen liftPast :=
  isOpen_lt continuous_const continuous_fst.fst

/-- The carrier and gap are unchanged. Only the amplitude is extended by
zero outside positive native lift time. -/
noncomputable def gate {H : ℕ} {K : Type*} (f : CopyFamily H K) : CopyFamily H K := by
  classical
  exact {
    gap := f.gap
    carrier := f.carrier
    amplitude k I x := if x ∈ liftPast then f.amplitude k I x else 0 }

variable {H : ℕ} {K : Type*}

/-- At positive lift time the gated amplitude is the original amplitude. -/
theorem gate_amplitude_eq (f : CopyFamily H K) (k : K) (I : WaveIndex H)
    {x : LiftPoint} (hx : x ∈ liftPast) : (gate f).amplitude k I x = f.amplitude k I x := by
  simp only [gate, ite_eq_left hx]

/-- The gated amplitude is nonzero exactly where the original is nonzero at
positive lift time. -/
theorem gate_amplitude_ne_zero_iff (f : CopyFamily H K) (k : K) (I : WaveIndex H)
    (x : LiftPoint) :
    (gate f).amplitude k I x ≠ 0 ↔ x ∈ liftPast ∧ f.amplitude k I x ≠ 0 := by
  classical
  by_cases hx : x ∈ liftPast <;> simp [gate, hx]

/-- The support of the gated amplitude lies in the original support. -/
private theorem gate_amplitude_support_subset (f : CopyFamily H K) (k : K) (I : WaveIndex H) :
    support ((gate f).amplitude k I) ⊆ support (f.amplitude k I) :=
  fun x hx ↦ ((gate_amplitude_ne_zero_iff f k I x).mp hx).2

/-- The original closed copy cells still contain the gated amplitude. -/
noncomputable def gateCells {f : CopyFamily H K} (hc : SupportCells f) : SupportCells (gate f) where
  cells := hc.cells
  support I k := (gate_amplitude_support_subset f k I).trans (hc.support I k)

/-- Carrier bounds refer to the same carrier and the same cells. -/
noncomputable def gateCarrier {f : CopyFamily H K} (hc : SupportCells f) {a b h r0 : ℝ}
    (hb : CarrierBounds f hc a b h r0) : CarrierBounds (gate f) (gateCells hc) a b h r0 where
  region := hb.region
  open_region := hb.open_region
  jets := hb.jets
  contains := hb.contains

/-- Preterminal points lift to positive lift time. -/
private theorem commonLift_mem_liftPast (h : ℝ) (n d : ℕ) {w : SpaceTime} (hw : w ∈ preterminal) :
    commonLift h n d w ∈ liftPast := by
  change 0 < (PhysicalGraphBounds.physicalChart h n w).1
  rw [PhysicalGraphBounds.physicalChart_time h n w]
  exact div_pos (sub_pos.mpr hw) (ChartScales.Q_pos n)

section PhysicalFields

variable (f : CopyFamily H K) (a h r0 : ℝ)

/-- Before terminal time a gated wave term equals the original term. -/
private theorem term_eq (I : WaveIndex H) (k : K) {w : SpaceTime} (hw : w ∈ preterminal) :
    (gate f).term a h r0 I k w = f.term a h r0 I k w := by
  have hl := commonLift_mem_liftPast h I.1.val.1 (f.gap I.1) hw
  simp only [CopyFamily.term, CopyFamily.copy, PhysicalWaveSum.WaveFamily.term,
    PhysicalWaveSum.globalWave, PhysicalWaveSum.commonWave, gate, ite_eq_left hl]

/-- Before terminal time the gated physical sum equals the original sum. -/
theorem sum_eq {w : SpaceTime} (hw : w ∈ preterminal) :
    (gate f).sum a h r0 w = f.sum a h r0 w :=
  congrArg (fun g : WaveIndex H → ℂ ↦ ∑ᶠ I, g I)
    (funext fun I ↦ tsum_congr fun k ↦ term_eq f a h r0 I k hw)

end PhysicalFields

section VectorFields

variable (f : Fin 3 → CopyFamily H K) (a h r0 : ℝ)

/-- Before terminal time the gated vector sum equals the original vector sum. -/
theorem vectorSum_eq {w : SpaceTime} (hw : w ∈ preterminal) :
    PhysicalCopyBounds.vectorSum (fun i ↦ gate (f i)) a h r0 w =
      PhysicalCopyBounds.vectorSum f a h r0 w := by
  simp only [PhysicalCopyBounds.vectorSum, sum_eq (f _) a h r0 hw]

end VectorFields

end NavierStokes.PositiveTimeCopyFamily
