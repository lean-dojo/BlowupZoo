/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.LeiRen.ExplicitSlots
import NavierStokes.Quantitative.BandScales
import Questions.NavierStokes

/-!
# The first pulse band for the explicit slot radius

## Motivation

How deep does the first pulse band lie when the construction is run with the explicit slot
radius? This belongs to question `zoom` (Hou's fifth question, thought experiment `depth`): the
pulses start no earlier than the first pulse band, and the lower bound for that band depends on
the slot radius.

The prepared data of the primary phase construction
(`NavierStokes.PrimaryGeometryAssembly.Prepared`) carry a common bound `M` with
`1 / (2 r₀) ≤ M` for the slot radius `r₀`, and every pulse band `n` satisfies the smallness
conditions `BasePhaseGeometry.LargeBand h M u n`. The libraries `NavierStokesRobustness` and
`NavierStokesQuantitative` show that every slot system for the directions of the construction
has radius below `1.1 × 10⁻⁷`, hence `M ≥ 4,557,000`, and deduce lower bounds for the scales of
every pulse band
(`NavierStokes.FirstBand.band_lower_of_radius`, `NavierStokes.BandScales.numbers_of_radius`): band
number `n ≥ 5 × 10⁶⁹`, slow scale `S = n² ≥ 3.2 × 10¹³⁹`, carrier frequency `k ≥ 10²⁷⁹`,
`1/ε ≥ 10⁵⁵⁸`. `NavierStokes.LeiRen.ExplicitSlots` gives a slot system with the explicit radius
`r₀ = 1 / 1,633,522,391,424`. This module evaluates the same bounds for that radius.

## The idea

The smallness conditions of a pulse band bound the square of its number from below by an
explicit increasing function of the constant of the prepared data, and that constant is at
least one over twice the slot radius. So a smaller slot radius gives a larger lower bound for
the band. The module puts the explicit radius into this bound and evaluates it:
`M ≥ 1 / (2 r₀) = 816,761,195,712`, and then for every pulse band `n ≥ 4 × 10¹²³`,
`S ≥ 1.6 × 10²⁴⁷`, `k ≥ 10⁴⁹⁴`, `√ε ≤ 10⁻⁴⁹⁴` and `1/ε ≥ 10⁹⁸⁸`. The bounds for `k` and `ε`
follow from the bound for `S`: the carrier frequency `k = ⌈ε^(-1/2)⌉` of a band is at least `S²`
(`NavierStokes.BandScales.carrier_ge`).

## Main results

* **general lemma** `NavierStokes.LeiRen.SlotDepth.numbers_of_bound`: for all real `h` and `u`,
  every `M ≥ 816,761,195,712` and every band `n` with `LargeBand h M u n`: `S = n² ≥ 1.6 × 10²⁴⁷`,
  the carrier frequency is at least `10⁴⁹⁴`, `√ε ≤ 10⁻⁴⁹⁴` and `1/ε ≥ 10⁹⁸⁸`.
* **general lemma** `NavierStokes.LeiRen.SlotDepth.band_lower`: under the same hypotheses
  `n ≥ 4 × 10¹²³`.
* **family** `NavierStokes.LeiRen.SlotDepth.prepared_M_ge`,
  `NavierStokes.LeiRen.SlotDepth.prepared_numbers`,
  `NavierStokes.LeiRen.SlotDepth.prepared_band_lower`: for prepared data whose slot radius is
  the radius of `ExplicitSlots.explicitSlotSystem` with the directions of the construction and
  a slot parameter `0 ≤ hSlot ≤ 1/4`: `M ≥ 816,761,195,712`; every band `n` from the threshold
  band `a.N` of the data on has the four bounds of `numbers_of_bound`; and `a.N ≥ 4 × 10¹²³`.
  The data may belong to any base flow of the family, with any `upper`, budget and requested
  threshold. The slot parameter determines the radius only; the carrier frequency and `ε` of
  the conclusions use the exponent `F.data.h` of the profile, and no equality between the two
  parameters is assumed.
* **family** `NavierStokes.LeiRen.SlotDepth.nonempty_prepared`: the premise has instances. On a
  full true cone, for every `upper` with the box condition `2 X_b ≤ boxRadius W upper`, every
  budget, every requested threshold and every `hSlot ≥ 0`, prepared data with this slot radius
  exist. An `example` gives the instance for the profile that the construction selects.

## Relations

* `numbers_of_bound` is `NavierStokes.FirstBand.scale_lower_of_le`, with `M₀ = 816,761,195,712`
  and `s₀ = 903,748`, followed by `NavierStokes.BandScales.numbers_of_scale`.
  `NavierStokes.BandScales.numbers_of_radius` and `NavierStokes.FirstBand.band_lower_of_radius`
  are the same two lemmas at `M₀ = 4,557,000`, the bound that holds for every slot system.
* `prepared_M_ge` uses `NavierStokes.LeiRen.ExplicitSlots.explicitSlotSystem_radius_eq`.
  `prepared_numbers` and `prepared_band_lower` are `numbers_of_bound` and `band_lower` with
  `prepared_M_ge`.
* `nonempty_prepared` is `PrimaryGeometryAssembly.exists_prepared`, which holds for every slot
  radius.
* No module of the libraries imports this one.

## What stays open

* These are lower bounds: they say that the pulses of a construction run with the explicit slot
  system start no earlier than the stated band. They are conditional on prepared data with that
  slot radius. This library does not rerun the construction with the explicit system, and the
  construction of the default library uses a slot system fixed by a choice, for which the bounds
  of `NavierStokes.BandScales` hold.
* The smaller explicit radius forces a larger lower bound through `1 / (2 r₀) ≤ M`: this is a
  cost of this radius in the existing estimates, not an improvement. It is not shown that the
  mechanism needs these scales.
* This module computes no band from which the conditions hold and proves no upper bound for the
  first pulse band (the constants `M`, `u`, `η` of the prepared data are existential), and it
  makes no claim of optimality. The numbers come from the crude polynomial `frequencyBound` of
  the phase estimates and are far from sharp.
-/

noncomputable section

namespace NavierStokes.LeiRen.SlotDepth

open BasePhaseGeometry

set_option exponentiation.threshold 1000 in
/-- **The scales of a pulse band for `M ≥ 816,761,195,712`.** For every band `n` with
`LargeBand h M u n`, for all real `h` and `u`: `S = n² ≥ 1.6 × 10²⁴⁷`, the carrier frequency is
at least `10⁴⁹⁴`, `√ε ≤ 10⁻⁴⁹⁴` and `1/ε ≥ 10⁹⁸⁸`.

Why it matters: these are the scales of the pulse bands that the explicit slot radius forces
through `1 / (2 r₀) ≤ M`. For every slot system the earlier libraries have `3.2 × 10¹³⁹`,
`10²⁷⁹`, `10⁻²⁷⁹` and `10⁵⁵⁸` (`NavierStokes.BandScales.numbers_of_radius`).
Proof idea: `NavierStokes.FirstBand.scale_lower_of_le` with `M₀ = 816,761,195,712` and
`s₀ = 903,748` bounds `n²` from below, and `NavierStokes.BandScales.numbers_of_scale` turns the
bound for `S` into the bounds for the carrier frequency and for `ε`. -/
theorem numbers_of_bound {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n)
    (hM : 816761195712 ≤ M) :
    (16 * 10 ^ 246 : ℝ) ≤ ChartScales.S n ∧
      (10 ^ 494 : ℝ) ≤ (ChartScales.carrier h n : ℝ) ∧
      Real.sqrt (ChartScales.epsilon h n) ≤ 1 / 10 ^ 494 ∧
      (10 ^ 988 : ℝ) ≤ (ChartScales.epsilon h n)⁻¹ := by
  have hS0 := FirstBand.scale_lower_of_le hn (M₀ := 816761195712) (s₀ := 903748) (by norm_num)
    (by norm_num) hM
  have hS : (16 * 10 ^ 246 : ℝ) ≤ ChartScales.S n := by
    unfold ChartScales.S
    refine le_trans ?_ hS0
    norm_num [frequencyBound]
  obtain ⟨h2, h3, h4⟩ := BandScales.numbers_of_scale hn (by norm_num) hS
  exact ⟨hS, le_trans (by norm_num) h2, h3.trans (by norm_num), le_trans (by norm_num) h4⟩

/-- **The band number for `M ≥ 816,761,195,712`.** Every band `n` with `LargeBand h M u n` has
`n ≥ 4 × 10¹²³`, for all real `h` and `u`.

Why it matters: it is the lower bound for the first pulse band at the explicit slot radius. For
every slot system the bound is `5 × 10⁶⁹` (`NavierStokes.FirstBand.band_lower_of_radius`).
Proof idea: `n² ≥ 1.6 × 10²⁴⁷` by `numbers_of_bound`, and `1.6 × 10²⁴⁷ = (4 × 10¹²³)²`. -/
theorem band_lower {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) (hM : 816761195712 ≤ M) :
    4 * 10 ^ 123 ≤ n := by
  have hS : (16 * 10 ^ 246 : ℝ) ≤ (n : ℝ) ^ 2 := (numbers_of_bound hn hM).1
  by_contra hlt
  have h1 : (n : ℝ) < 4 * 10 ^ 123 := by exact_mod_cast not_le.1 hlt
  have h2 : (n : ℝ) ^ 2 < (4 * 10 ^ 123) ^ 2 :=
    pow_lt_pow_left₀ h1 (Nat.cast_nonneg n) (by norm_num)
  have h3 : ((4 : ℝ) * 10 ^ 123) ^ 2 = 16 * 10 ^ 246 := by norm_num
  linarith

section Prepared

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  {H : NominalConeAssembly.Certificate W} {ld : ModulatedProfileAssembly.LoopData W}
  {v : ModulatedProfileAssembly.Witness ld} {upper : ℝ} {B N0 : ℕ} {D hSlot : ℝ}

/-- Prepared data whose slot radius is the radius `1 / 1,633,522,391,424` of the explicit slot
system with the directions of the construction, for `0 ≤ hSlot ≤ 1/4`, have
`M ≥ 816,761,195,712`: this is the field `1 / (2 r₀) ≤ M`.

Why it matters: this is where the slot radius enters the bounds for the bands of this module.
Proof idea: the radius is `1 / 1,633,522,391,424` by
`ExplicitSlots.explicitSlotSystem_radius_eq`, and half of `1,633,522,391,424` is
`816,761,195,712`. -/
theorem prepared_M_ge (h0 : 0 ≤ hSlot) (h1 : hSlot ≤ 1 / 4)
    (a : PrimaryGeometryAssembly.Prepared H v upper B
      (ExplicitSlots.explicitSlotSystem D hSlot h0 (TorusInverse.vector .radial)
        (TorusInverse.vector .temporal)).radius N0) :
    816761195712 ≤ a.M := by
  have hb := a.length_bound
  have he : (1 : ℝ) / (2 * (ExplicitSlots.explicitSlotSystem D hSlot h0
      (TorusInverse.vector .radial) (TorusInverse.vector .temporal)).radius) =
      816761195712 := by
    rw [ExplicitSlots.explicitSlotSystem_radius_eq D h0 h1]
    norm_num
  linarith

/-- **The pulse bands of prepared data with the explicit slot radius.** For prepared data whose
slot radius is that of the explicit slot system with the directions of the construction,
`0 ≤ hSlot ≤ 1/4`, every band `n` from the threshold `a.N` of the data on has
`S = n² ≥ 1.6 × 10²⁴⁷`, carrier frequency at least `10⁴⁹⁴`, `√ε ≤ 10⁻⁴⁹⁴` and `1/ε ≥ 10⁹⁸⁸`. The
carrier frequency and `ε` are those of the exponent `F.data.h` of the profile; the slot
parameter `hSlot` enters only through the radius.

Why it matters: a construction run with the explicit slot system would have its pulses at
scales beyond these numbers. They are lower bounds, conditional on such data (which exist,
`nonempty_prepared`); the construction is not rerun, and the larger numbers are a cost of the
smaller radius, not a need of the mechanism.
Proof idea: `numbers_of_bound` with `M ≥ 816,761,195,712` from `prepared_M_ge`; the bands from
the threshold on satisfy `LargeBand` by a field of the prepared data. -/
@[answers zoom : family]
theorem prepared_numbers (h0 : 0 ≤ hSlot) (h1 : hSlot ≤ 1 / 4)
    (a : PrimaryGeometryAssembly.Prepared H v upper B
      (ExplicitSlots.explicitSlotSystem D hSlot h0 (TorusInverse.vector .radial)
        (TorusInverse.vector .temporal)).radius N0) {n : ℕ} (hn : a.N ≤ n) :
    (16 * 10 ^ 246 : ℝ) ≤ ChartScales.S n ∧
      (10 ^ 494 : ℝ) ≤ (ChartScales.carrier F.data.h n : ℝ) ∧
      Real.sqrt (ChartScales.epsilon F.data.h n) ≤ 1 / 10 ^ 494 ∧
      (10 ^ 988 : ℝ) ≤ (ChartScales.epsilon F.data.h n)⁻¹ :=
  numbers_of_bound (a.large n hn) (prepared_M_ge h0 h1 a)

/-- The threshold band of prepared data with the explicit slot radius (directions of the
construction, `0 ≤ hSlot ≤ 1/4`) is at least `4 × 10¹²³`.

Why it matters: no pulse band of such data lies before the band `4 × 10¹²³`.
Proof idea: the threshold band satisfies `LargeBand`, so `band_lower` applies with
`prepared_M_ge`. -/
theorem prepared_band_lower (h0 : 0 ≤ hSlot) (h1 : hSlot ≤ 1 / 4)
    (a : PrimaryGeometryAssembly.Prepared H v upper B
      (ExplicitSlots.explicitSlotSystem D hSlot h0 (TorusInverse.vector .radial)
        (TorusInverse.vector .temporal)).radius N0) :
    4 * 10 ^ 123 ≤ a.N :=
  band_lower (a.large a.N le_rfl) (prepared_M_ge h0 h1 a)

/-- The premise of the three statements above has instances when a full true cone exists: on a
full true cone, for every `upper` whose profile rectangle reaches `2 X_b`, every budget `B`,
every requested threshold `N0` and every `hSlot ≥ 0`, there are prepared data whose slot radius
is the radius of the explicit slot system. This is `PrimaryGeometryAssembly.exists_prepared`,
which holds for every slot radius. The example below is the instance for the profile that the
default library selects.

Why it matters: without it the three statements above could be about no data at all.
Proof idea: the existence of prepared data in the default library does not depend on the value
of the slot radius. -/
theorem nonempty_prepared (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ)
    (hbox : 2 * NominalConeAssembly.activeRight W ≤ AnnularSlowBase.boxRadius W upper)
    (N0 : ℕ) (h0 : 0 ≤ hSlot) :
    Nonempty (PrimaryGeometryAssembly.Prepared H v upper B
      (ExplicitSlots.explicitSlotSystem D hSlot h0 (TorusInverse.vector .radial)
        (TorusInverse.vector .temporal)).radius N0) :=
  PrimaryGeometryAssembly.exists_prepared H v hcone upper B _ hbox N0

open CorrectionInitialization in
/-- For the profile that the default library selects, with its full true cone and its `upper`,
prepared data with the explicit slot radius exist, for every budget, every requested threshold
and every `hSlot ≥ 0`. -/
example (B N0 : ℕ) (h0 : 0 ≤ hSlot) : Nonempty (PrimaryGeometryAssembly.Prepared
    SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
    (ExplicitSlots.explicitSlotSystem D hSlot h0 (TorusInverse.vector .radial)
      (TorusInverse.vector .temporal)).radius N0) :=
  nonempty_prepared SelectedPrimary.profile.fullTrueCone _ B (le_max_left _ _) N0 h0

end Prepared

end NavierStokes.LeiRen.SlotDepth

end
