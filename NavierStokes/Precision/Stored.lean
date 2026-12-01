/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Precision.Law
import NavierStokes.Precision.Physical
import Questions.NavierStokes

/-!
# The stored velocity at a space-time point

## Motivation

Question `precision` (Hou's sixth question; the thought experiment `precision`): how many digits
would a computation need to see the waves beside the vortex? Here: what does a format with `p`
digits store of the velocity at a point of space-time where a pulse of band `n` is active? This
file answers for the base velocity plus the velocity of the stage-zero waves, for every radix, every
precision and every round-to-nearest rule: in a band where the ratio of a wave bound is below
`β^(-p) / 2`, the stored azimuthal component is the stored base component up to one unit in the
last place, and it equals the base value when the base value is a number of the format. Equality
of the two stored values is not asserted.

## The idea

The theorems compare two fields of the forced Navier–Stokes blowup: the base velocity
`AnnularSlowBase.velocity` and the curl of the primary potential
`InitialPhysicalData.potential B N0`, the velocity of the stage-zero waves. The rounded quantity
is the sum of one component of each; no theorem here identifies that sum with a named velocity
field of the library. The module `Physical`
shows that the chart inequality of a wave bound `(K, d)` is an inequality between these two physical
fields: the absolute value of each cylindrical component of the wave velocity is at most
`R(n) = K ε_n^(1/2) (max 1 S_n)^d` times the absolute value of the azimuthal component of the
base velocity. The rounding statements are
then `absorbed_of_ratio` for the azimuthal components, and its vector forms for the Cartesian
coordinates: among three coordinates one carries at least the share `1 / √3` of the norm of the base
velocity, and each wave coordinate is at most the norm of the wave velocity. The pair `(K, d)` is a
wave bound of the stage-zero seed oscillation (`IsWaveBound`, one exists by `exists_isWaveBound`)
and is a parameter.

A space-time point is given by `z : ProblemStatement.SpaceTime` holding the time `z.1` and the
cylindrical coordinates `(r, θ, a) = (z.2 0, z.2 1, z.2 2)`; the Cartesian point is `(z.1,
CylindricalResidual.chart z.2)`. The hypothesis on the point is that its chart point of band `n`
lies in the strip: for `t < 1` this says `q / Q_n ∈ (1/2, 2)` and `r / √q` strictly between the two
edge radii, with `q` the similarity scale of the point (`chartPoint_mem_strip_iff`); every band has
such points (`exists_chartPoint_mem_strip`).

## Main results

Every statement is for the fields of the selected construction (every budget `B` and threshold
`N0`), for every band `n` and every space-time point whose chart point of band `n` lies in the
strip. The rounding statements are for all radices, all formats with at most `p` digits and all
round-to-nearest rules. In all bullets but the last, `(K, d)` is any wave bound of the stage-zero
seed oscillation, a parameter, and `R(n) = waveRatio h K d n = K ε_n^(1/2) (max 1 S_n)^d`.

* **construction** `IsWaveBound.abs_curl_potential_le`: the absolute value of every cylindrical
  component of the wave velocity is at most `R(n)` times the absolute value of the azimuthal
  component of the base velocity.
* **construction** `IsWaveBound.norm_curl_potential_le`: the norm of the wave velocity is at most
  `√3 R(n)` times the norm of the base velocity.
* **construction** `IsWaveBound.absorbed_azimuthal`: in every format with at most `p ≥ 0` digits,
  if `R(n) < β^(-p) / 2`, then `Absorbed` holds for the azimuthal components of the base velocity
  and of the wave velocity. With `b` the exact azimuthal component of the base velocity: the
  rounded sum lies between the downward and the upward rounding of `b`; its distance from any
  rounding of `b` is at most `ulp β fexp b`; if `b` is a number of the format, the rounded sum
  equals `b`. For a `b` that is not a number of the format this does not say that rounding the
  sum gives the same number as rounding `b`.
* **construction** `IsWaveBound.exists_absorbed_cartesian`: if `3 R(n) < β^(-p) / 2`, some
  Cartesian coordinate `i` has `‖u‖ ≤ √3 |u i|` for the base velocity `u`, and `Absorbed` holds
  for that coordinate of the base velocity and of the wave velocity.
* **construction** `IsWaveBound.abs_cartesian_lt_half_ulp`: if `√3 R(n) < β^(-p) / 2` and the
  base velocity is not zero at the point, every Cartesian coordinate of the wave velocity is
  below half a unit in the last place of the norm of the base velocity.
* **construction** `exists_band_absorbed_azimuthal` (eventual `Absorbed` bounds for the
  stage-zero physical fields; no parameter `(K, d)`): for every radix and every `p ≥ 0` there is
  a band `n₀` such that in every format with at most `p` digits, for every round-to-nearest rule,
  `Absorbed` holds for the azimuthal components at every such point of every band `n ≥ n₀`.

## Relations

* Uses `abs_curl_potential_le_of_chart` and `norm_curl_potential_le_of_chart` (module `Physical`),
  `IsWaveBound` and `waveRatio` (module `Law`), and `absorbed_of_ratio`, `exists_absorbed_coord`,
  `abs_coord_lt_half_ulp_norm` (module `Absorbed`).

* `IsWaveBound.abs_curl_potential_le` is the physical form of the chart inequality in `IsWaveBound`,
  and `IsWaveBound.absorbed_azimuthal` is the physical form of `IsWaveBound.absorbed_swirl`: the
  chart components are `Q_n^A` times the physical ones (`seed_oscillation_chartPoint`,
  `base_chartPoint`).

* `abs_curl_potential_le_swirl` and `norm_curl_potential_le_base` (module `Physical`) are the
  existential forms of the first two theorems: `exists_isWaveBound` supplies a pair.

* The named formats follow by `absorbed_binary` and `absorbed_decimal` as in the module `Law`; they
  are not repeated here.

## What stays open

`K` and `d` are not computed. A Cartesian coordinate of the base velocity that is small against
its norm is not covered by `Absorbed`: there the wave coordinate can exceed the unit in the last
place of the base coordinate; only the bound against the norm holds. The statements are about one
rounding of the exact real value of a field at a point. They are not statements about a
simulation or a numerical method. This file covers only the stage-zero waves; the mean corrections,
the wave increments of the correction cycles and the cutoffs of the stage sum are not included.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 9.5: the initial fields as curls of the primary potentials.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.Precision.WaveSize

open FloatLib FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open CorrectionInitialization SelectedPrimaryBounds

variable {B N0 : ℕ} {K : ℝ} {d : ℕ} {n : ℕ} {z : ProblemStatement.SpaceTime}

/-- **The wave velocity against the swirl of the base velocity.** For every wave bound `(K, d)` of
the stage-zero seed oscillation, every band `n` and every space-time point whose chart point of
band `n` lies in the strip: the absolute value of every cylindrical component of the curl of the
primary potential is at most `waveRatio h K d n` times the absolute value of the azimuthal
component of the base velocity at the same point.

Why it matters: it is the chart inequality of the wave bound as an inequality between two
physical velocity fields, with the pair `(K, d)` kept as a parameter. Proof idea:
`abs_curl_potential_le_of_chart` with the inequality of the wave bound at the chart point. -/
theorem IsWaveBound.abs_curl_potential_le
    (hW : IsWaveBound B (SelectedInitialCoherence.seed B N0).oscillation K d)
    (hx : chartPoint n z ∈ strip.domain) (i : Fin 3) :
    |CylindricalResidual.frame (-(z.2 1))
        (SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
          (z.1, CylindricalResidual.chart z.2)) i| ≤
      waveRatio SelectedPrimary.h K d n *
        |CylindricalResidual.frame (-(z.2 1))
          (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) 1| :=
  abs_curl_potential_le_of_chart B N0 hx (hW.2 n _ hx (z.2 1) i)

/-- **The wave velocity against the base velocity, in norm.** For every wave bound `(K, d)` of the
stage-zero seed oscillation, every band `n` and every space-time point whose chart point of band
`n` lies in the strip: the norm of the curl of the primary potential is at most
`√3 waveRatio h K d n` times the norm of the base velocity at the same point.

Why it matters: the Cartesian statements below need a bound between norms, because a Cartesian
coordinate is not a cylindrical component. Proof idea: `norm_curl_potential_le_of_chart` with the
three component inequalities of the wave bound. -/
theorem IsWaveBound.norm_curl_potential_le
    (hW : IsWaveBound B (SelectedInitialCoherence.seed B N0).oscillation K d)
    (hx : chartPoint n z ∈ strip.domain) :
    ‖SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
        (z.1, CylindricalResidual.chart z.2)‖ ≤
      Real.sqrt 3 * waveRatio SelectedPrimary.h K d n *
        ‖AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)‖ :=
  norm_curl_potential_le_of_chart B N0 hx (waveRatio_nonneg hW.1 d n)
    fun i ↦ hW.2 n _ hx (z.2 1) i

section Rounding

variable {β : Numerics.Radix} {fexp : ℤ → ℤ} [ValidExp fexp] {p : ℤ}

/-- **The stored azimuthal velocity.** For every wave bound `(K, d)` of the stage-zero seed
oscillation, every band `n` and every space-time point whose chart point of band `n` lies in the
strip: in every format with at most `p ≥ 0` digits, for every radix and every round-to-nearest
rule, if `waveRatio h K d n < β^(-p) / 2`, then `Absorbed` holds for the azimuthal component of
the base velocity and the azimuthal component of the curl of the primary potential at the
point.

Why it matters: this is the statement "the stored velocity is the stored base velocity up to one
unit in the last place" for the component in which the base flow is bounded below. Proof idea:
`absorbed_of_ratio` with the physical inequality `IsWaveBound.abs_curl_potential_le`. -/
@[answers precision : construction]
theorem IsWaveBound.absorbed_azimuthal
    (hW : IsWaveBound B (SelectedInitialCoherence.seed B N0).oscillation K d) (hp : 0 ≤ p)
    (hfexp : ∀ e, e - p ≤ fexp e) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    (hR : waveRatio SelectedPrimary.h K d n < bpow β (-p) / 2)
    (hx : chartPoint n z ∈ strip.domain) :
    Absorbed β fexp rnd
      (CylindricalResidual.frame (-(z.2 1))
        (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) 1)
      (CylindricalResidual.frame (-(z.2 1))
        (SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
          (z.1, CylindricalResidual.chart z.2)) 1) :=
  absorbed_of_ratio hp hfexp rnd hR (hW.abs_curl_potential_le hx 1)

/-- **A stored Cartesian coordinate.** For every wave bound `(K, d)` of the stage-zero seed
oscillation, every band `n` and every space-time point whose chart point of band `n` lies in the
strip: in every format with at most `p ≥ 0` digits, for every radix and every round-to-nearest
rule, if `3 waveRatio h K d n < β^(-p) / 2`, there is a Cartesian coordinate `i` with
`‖u‖ ≤ √3 |u i|`, `u` the base velocity at the point, such that `Absorbed` holds for coordinate
`i` of the base velocity and of the curl of the primary potential.

Why it matters: a code stores Cartesian coordinates; this gives one coordinate of the velocity that
is protected. Proof idea: `exists_absorbed_coord` with the norm inequality
`IsWaveBound.norm_curl_potential_le` and three coordinates. -/
@[answers precision : construction]
theorem IsWaveBound.exists_absorbed_cartesian
    (hW : IsWaveBound B (SelectedInitialCoherence.seed B N0).oscillation K d) (hp : 0 ≤ p)
    (hfexp : ∀ e, e - p ≤ fexp e) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    (hR : 3 * waveRatio SelectedPrimary.h K d n < bpow β (-p) / 2)
    (hx : chartPoint n z ∈ strip.domain) :
    ∃ i : Fin 3,
      ‖AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)‖ ≤
        Real.sqrt 3 *
          |AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2) i| ∧
      Absorbed β fexp rnd
        (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2) i)
        (SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
          (z.1, CylindricalResidual.chart z.2) i) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hR' : Real.sqrt (Fintype.card (Fin 3)) *
      (Real.sqrt 3 * waveRatio SelectedPrimary.h K d n) < bpow β (-p) / 2 := by
    rw [Fintype.card_fin, Nat.cast_ofNat, ← mul_assoc, h3]
    exact hR
  obtain ⟨i, hi, ha⟩ := exists_absorbed_coord hp hfexp rnd hR' (hW.norm_curl_potential_le hx)
  rw [Fintype.card_fin, Nat.cast_ofNat] at hi
  exact ⟨i, hi, ha⟩

/-- **Every Cartesian coordinate of the wave velocity, against the base speed.** For every wave
bound `(K, d)` of the stage-zero seed oscillation, every band `n` and every space-time point whose
chart point of band `n` lies in the strip and at which the base velocity is not zero: in every
format with at most `p` digits, if `√3 waveRatio h K d n < β^(-p) / 2`, every Cartesian coordinate
of the curl of the primary potential is below half a unit in the last place of the norm of the
base velocity.

Why it matters: it holds for all three Cartesian coordinates, also for one in which the base
velocity is small; the unit in the last place is that of the base speed, not of the coordinate.
Proof idea: `abs_coord_lt_half_ulp_norm` with the norm inequality
`IsWaveBound.norm_curl_potential_le`. -/
@[answers precision : construction]
theorem IsWaveBound.abs_cartesian_lt_half_ulp
    (hW : IsWaveBound B (SelectedInitialCoherence.seed B N0).oscillation K d)
    (hfexp : ∀ e, e - p ≤ fexp e)
    (hR : Real.sqrt 3 * waveRatio SelectedPrimary.h K d n < bpow β (-p) / 2)
    (hx : chartPoint n z ∈ strip.domain)
    (hb : AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2) ≠ 0) (i : Fin 3) :
    |SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
        (z.1, CylindricalResidual.chart z.2) i| <
      ulp β fexp
        ‖AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)‖ / 2 :=
  abs_coord_lt_half_ulp_norm hfexp hR (hW.norm_curl_potential_le hx) hb i

end Rounding

/-- **From some band on `Absorbed` holds for the stage-zero physical fields.** For every
budget `B`, every threshold `N0`, every radix `β` and every `p ≥ 0` there is a band `n₀` such that
for every format with at most `p` digits, every round-to-nearest rule, every band `n ≥ n₀` and
every space-time point whose chart point of band `n` lies in the strip: `Absorbed` holds for the
azimuthal component of the base velocity and the azimuthal component of the curl of the primary
potential at the point. No amplitude constant `K`, degree `d` or ratio-test hypothesis appears in
the statement; `n₀` is not computed. Every band has such points (`exists_chartPoint_mem_strip`).
Formats with at most `p` digits exist for `p ≥ 1`; for `p = 0` there is none and the statement
is empty.

Why it matters: for each fixed precision bound, the physical azimuthal values eventually satisfy
all four `Absorbed` bounds. These bounds concern one rounding of the exact value at a point; the
two rounded values need not coincide, and nothing is said about a simulation. Proof
idea: a wave bound exists (`exists_isWaveBound`), its ratio is below `β^(-p) / 2` from some band
on (`eventually_waveRatio_lt`), and `IsWaveBound.absorbed_azimuthal` applies. -/
@[answers precision : construction]
theorem exists_band_absorbed_azimuthal (B N0 : ℕ) (β : Numerics.Radix) {p : ℤ} (hp : 0 ≤ p) :
    ∃ n₀ : ℕ, ∀ (fexp : ℤ → ℤ) [ValidExp fexp], (∀ e, e - p ≤ fexp e) →
      ∀ (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (n : ℕ), n₀ ≤ n →
      ∀ z : ProblemStatement.SpaceTime, chartPoint n z ∈ strip.domain →
        Absorbed β fexp rnd
          (CylindricalResidual.frame (-(z.2 1))
            (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
              SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) 1)
          (CylindricalResidual.frame (-(z.2 1))
            (SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
              (z.1, CylindricalResidual.chart z.2)) 1) := by
  obtain ⟨K, d, hW⟩ := exists_isWaveBound B N0
  obtain ⟨n₀, h₀⟩ := Filter.eventually_atTop.1
    (eventually_waveRatio_lt hW.1 SelectedPrimary.outgoing.data.h_pos d β p)
  exact ⟨n₀, fun fexp _ hfexp rnd _ n hn z hx ↦
    hW.absorbed_azimuthal hp hfexp rnd (h₀ n hn) hx⟩

end NavierStokes.Precision.WaveSize
