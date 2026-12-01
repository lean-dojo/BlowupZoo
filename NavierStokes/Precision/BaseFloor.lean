/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.FirstBand
import Questions.NavierStokes

/-!
# A floor for the swirl of the base flow where the pulses live

## Motivation

Question `precision` (Hou's sixth question; the thought experiment `precision`): how many digits
would a computation need to see the waves beside the vortex? The sentence "the waves are `x` times
smaller than the base flow" needs a lower bound for the base flow at the points where the waves
live. Which component of the base flow is bounded below there, and by what? This file answers for
the swirl (the azimuthal velocity component), with the constant `M` of the phase geometry and no
other constant.

## The idea

The waves of the forced Navier–Stokes blowup live on the carriers of their labels: slow boxes of the
band charts. Here `F` is the normalized angular frequency of the base flow in the chart of a band
and `R F`, with `R` the normalized radius, its normalized azimuthal velocity component. A label has
frozen reference data: the representative point `q₀`, the growth rate `λ` and the eigenvector ratio
`c₀`. The record `BasePhaseGeometry.FamilyData` keeps `1/M ≤ λ`, `|c₀| ≤ M` and the relation `λ / c₀
= 2 F₀(q₀) e` with `|e| ≤ 1`: a pulse grows because the base flow rotates, so a growth rate that is
bounded below forces a rotation rate that is bounded below. Hence `|F₀(q₀)| ≥ 1 / (2 M²)`. At a
large band the frequency `F` differs from the frozen one by at most `M ε²`, and the carrier lies
within `3 / S³` of `q₀`, where the frequency has slope at most `M`. The two errors are at most `4 M
/ S ≤ 1 / (4 M²)` together, because `S ≥ 16 M³` at a large band. So `|F(p)| ≥ 1 / (4 M²)` on the
carrier, and the radius is at least `1 / M` there.

## Main results

The first three bullets are for every phase family
`a : BasePhaseGeometry.FamilyData D h r0 u M` with `M ≥ 1`, every member and every point of its
carrier. The last bullet is for every prepared geometry; the geometry of the selected construction
is one.

* **family** `frozen_frequency_ge`: `1 / (2 M²) ≤ |F₀ (q₀)|` for every member.
* **family** `abs_frequency_ge`: for a member whose band `n` satisfies
  `BasePhaseGeometry.LargeBand h M u n`, `1 / (4 M²) ≤ |F p|` at every point `p` of its carrier.
* **family** `abs_radius_mul_frequency_ge`: there also `1 / (4 M³) ≤ |p.1 · F p|`; `p.1 · F p` is
  the normalized azimuthal velocity component of the base flow.
* **family** `prepared_abs_frequency_ge`, `prepared_abs_swirl_ge`: the two bounds for every label
  of a prepared geometry `PrimaryGeometryAssembly.Prepared`, with its constant `M`. The statements
  do not depend on the sign; the proofs use the phase family of sign `0`.

## Relations

* Uses the fields `eigen12`, `lambda_bound`, `ratio_bound`, `unit`, `base`, `distance` and `radius`
  of `BasePhaseGeometry.FamilyData`, and `FirstBand.scale_lower` (the slow scale of a large band is
  at least `4 √M phaseConstant M`, which is more than `16 M³`).

* `prepared_abs_frequency_ge` and `prepared_abs_swirl_ge` are the instances of `abs_frequency_ge`
  and `abs_radius_mul_frequency_ge` at the phase family of sign `0` of a prepared geometry.

* Used by `WaveSize.abs_base_angular_ge_of_window`, which carries the floor from the chart of the
  band of a label to the chart of a neighbouring band at the cost of the factor `8`, and through it
  by `WaveSize.abs_seed_oscillation_le_base`.

## What stays open

The constant `M` of a prepared geometry comes from an existence statement and is not computed.
The bounds are for the angular component of the base flow in the normalized variables of the band
charts; the meridional components are not bounded from below. The carriers are those of the
labels of the family, in the chart of the label's own band.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.1: the reference growth rate and eigenvector of the frozen frame, (7.10).
-/

open NavierStokes.PhaseCalculus (Slow)

noncomputable section

namespace NavierStokes.Precision.BaseFloor

open BasePhaseGeometry

variable {ι : Type*} {D : PhaseJetBounds.Domain ι Slow} {h r0 u M : ℝ}

/-- **The frozen frequency is not small.** For every phase family with `M ≥ 1`, the frozen
angular frequency of each member satisfies `1 / (2 M²) ≤ |F₀ (q₀)|`: the eigenvector relation
`λ / c₀ = 2 F₀(q₀) e` with `|e| ≤ 1`, `1/M ≤ λ` and `|c₀| ≤ M`.

Why it matters: a pulse grows because the base flow rotates, so a lower bound for the growth rate is
a lower bound for the rotation rate; this is the only lower bound for the base flow that the folder
uses. Proof idea: `λ / c₀ = 2 F₀(q₀) e` with `|e| ≤ 1`, together with `λ ≥ 1 / M` and `|c₀| ≤ M`. -/
@[answers precision : family]
theorem frozen_frequency_ge (a : FamilyData D h r0 u M) (hM : 1 ≤ M) (i : ι) :
    1 / (2 * M ^ 2) ≤ |a.F0 i (a.q0 i)| := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hlam : 1 ≤ a.lam i * M := by
    have h1 := (div_le_iff₀ hM0).1 (a.lambda_bound i).1
    linarith
  have hc0 : 0 < |a.c0 i| := (one_div_pos.2 hM0).trans_le (a.ratio_bound i).1
  have hK : |(MovingFrameODE.quarterTurn (a.K i)) 0| ≤ 1 := by
    have h1 := PiLp.norm_apply_le (MovingFrameODE.quarterTurn (a.K i)) 0
    rwa [PhaseEstimates.quarterTurn_norm, a.unit i, Real.norm_eq_abs] at h1
  have h1 : 1 / M ^ 2 ≤ |a.lam i / a.c0 i| := by
    rw [abs_div, abs_of_pos (a.lambda_pos hM i), div_le_div_iff₀ (by positivity) hc0]
    nlinarith [(a.ratio_bound i).2, mul_nonneg (sub_nonneg.2 hlam) hM0.le]
  rw [a.eigen12 i, abs_mul, abs_mul, abs_two] at h1
  have h2 : 2 * |a.F0 i (a.q0 i)| * |(MovingFrameODE.quarterTurn (a.K i)) 0| ≤
      2 * |a.F0 i (a.q0 i)| * 1 :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < M ^ 2)).1 (h1.trans h2)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **The angular frequency of the base flow on a carrier.** For every phase family with `M ≥ 1`
and every member whose band satisfies `LargeBand h M u`, the normalized angular frequency satisfies
`1 / (4 M²) ≤ |F p|` at every point `p` of the carrier of the member.

Why it matters: it carries the floor from the frozen reference point to every point where a wave
of the member lives. Proof idea: the frequency at `p` differs from the frozen value by at most
`M ε² + 3 M / S³ ≤ 4 M / S`, and `S ≥ 16 M³` at a large band, so the error is at most half of
`1 / (2 M²)`. -/
@[answers precision : family]
theorem abs_frequency_ge (a : FamilyData D h r0 u M) (hM : 1 ≤ M) (i : ι)
    (hn : LargeBand h M u (a.band i)) {p : Slow} (hp : p ∈ D.carrier i) :
    1 / (4 * M ^ 2) ≤ |a.F i p| := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hb := a.base i
  have hpU := a.inside i hp
  have hS2 : 2 ≤ ChartScales.S (a.band i) := hn.two_le_scale
  have hS0 : 0 < ChartScales.S (a.band i) := by linarith
  -- the carrier lies within `3 / S³` of the representative point `q₀`
  have hdist : ‖p - a.q0 i‖ ≤ 3 / ChartScales.S (a.band i) ^ 3 := by
    have h1 := a.distance i p hp
    rwa [a.scale_eq i] at h1
  -- mean value inequality: the frozen frequency moves by at most `M` times that distance
  have hmv : ‖a.F0 i p - a.F0 i (a.q0 i)‖ ≤ M * ‖p - a.q0 i‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x hx ↦ hb.referenceF x hx)
      (fun x hx ↦ hb.firstF_bound x hx) hb.convex (a.representative_inside i) hpU
  rw [Real.norm_eq_abs] at hmv
  -- the frequency differs from the frozen one by at most `M ε²`; the floor at `q₀`
  have herr := hb.valueF_error p hpU
  have hfro := frozen_frequency_ge a hM i
  -- the slow scale dominates `16 M³`
  have hscale := FirstBand.scale_lower hn hM
  have hfreq : M ≤ frequencyBound M := by
    unfold frequencyBound
    nlinarith [pow_nonneg hM0.le 4, mul_nonneg hM0.le (add_nonneg hM0.le (pow_nonneg hM0.le 4)),
      sq_nonneg M]
  have hsqrt : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM
  have hpc : 512 * M ^ 3 ≤ phaseConstant M := by
    rw [FirstBand.phaseConstant_eq]
    have h3 : M ^ 3 ≤ frequencyBound M ^ 3 := pow_le_pow_left₀ hM0.le hfreq 3
    have h4 : 0 ≤ frequencyBound M ^ 4 := pow_nonneg (hM0.le.trans hfreq) 4
    linarith
  have h16 : 16 * M ^ 3 ≤ ChartScales.S (a.band i) := by
    have h5 : 4 * 1 * (512 * M ^ 3) ≤ 4 * Real.sqrt M * phaseConstant M :=
      mul_le_mul (by linarith) hpc (by positivity) (by positivity)
    have h6 : 0 ≤ M ^ 3 := pow_nonneg hM0.le 3
    linarith
  -- the two errors are at most `4 M / S`
  have hE1 : ChartScales.epsilon h (a.band i) ^ 2 ≤ 1 / ChartScales.S (a.band i) := by
    rw [le_div_iff₀ hS0]
    nlinarith [hn.epsilon_square, sq_nonneg (ChartScales.epsilon h (a.band i)),
      mul_nonneg (mul_nonneg hS0.le (by linarith : (0 : ℝ) ≤ ChartScales.S (a.band i) - 1))
        (sq_nonneg (ChartScales.epsilon h (a.band i)))]
  have hE2 : 3 / ChartScales.S (a.band i) ^ 3 ≤ 3 / ChartScales.S (a.band i) :=
    div_le_div_of_nonneg_left (by norm_num) hS0
      (by nlinarith [sq_nonneg (ChartScales.S (a.band i))])
  have hE : |a.F i p - a.F0 i p| + |a.F0 i p - a.F0 i (a.q0 i)| ≤
      4 * M / ChartScales.S (a.band i) := by
    have h7 : M * ChartScales.epsilon h (a.band i) ^ 2 ≤ M * (1 / ChartScales.S (a.band i)) :=
      mul_le_mul_of_nonneg_left hE1 hM0.le
    have h8 : M * ‖p - a.q0 i‖ ≤ M * (3 / ChartScales.S (a.band i)) :=
      mul_le_mul_of_nonneg_left (hdist.trans hE2) hM0.le
    have e : 4 * M / ChartScales.S (a.band i) =
        M * (1 / ChartScales.S (a.band i)) + M * (3 / ChartScales.S (a.band i)) := by ring
    rw [e]
    linarith
  -- `4 M / S ≤ 1 / (4 M²)`, because `S ≥ 16 M³`
  have h4 : 4 * M / ChartScales.S (a.band i) ≤ 1 / (4 * M ^ 2) := by
    rw [div_le_div_iff₀ hS0 (by positivity)]
    nlinarith
  -- triangle inequality: `|F₀(q₀)| - |F p|` is at most the sum of the two errors
  have htri : |a.F0 i (a.q0 i)| - |a.F i p| ≤
      |a.F i p - a.F0 i p| + |a.F0 i p - a.F0 i (a.q0 i)| := by
    have h9 := abs_sub_abs_le_abs_sub (a.F0 i (a.q0 i)) (a.F i p)
    have h10 := abs_sub_le (a.F0 i (a.q0 i)) (a.F0 i p) (a.F i p)
    rw [abs_sub_comm (a.F0 i (a.q0 i)) (a.F0 i p), abs_sub_comm (a.F0 i p) (a.F i p)] at h10
    linarith
  have e2 : 1 / (2 * M ^ 2) = 1 / (4 * M ^ 2) + 1 / (4 * M ^ 2) := by
    field_simp
    ring
  linarith

/-- **The swirl of the base flow on a carrier.** For every phase family with `M ≥ 1` and every
member whose band satisfies `LargeBand h M u`, `1 / (4 M³) ≤ |p.1 · F p|` at every point `p` of
the carrier of the member. Here `p.1` is the normalized radius and `p.1 · F p` the normalized
azimuthal velocity component of the base flow.

Why it matters: the swirl is a velocity component, the quantity next to which a wave is stored;
the frequency alone is not. Proof idea: `abs_frequency_ge` times the bound `1 / M ≤ |p.1|` for
the radius on the carrier. -/
theorem abs_radius_mul_frequency_ge (a : FamilyData D h r0 u M) (hM : 1 ≤ M) (i : ι)
    (hn : LargeBand h M u (a.band i)) {p : Slow} (hp : p ∈ D.carrier i) :
    1 / (4 * M ^ 3) ≤ |p.1 * a.F i p| := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have h1 := (a.radius i p hp).1
  have h2 := abs_frequency_ge a hM i hn hp
  have e : 1 / (4 * M ^ 3) = 1 / M * (1 / (4 * M ^ 2)) := by
    field_simp
  rw [abs_mul, e]
  exact mul_le_mul h1 h2 (by positivity) (abs_nonneg _)

/-! ### The prepared geometry -/

section Prepared

open PrimaryGeometryAssembly

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  {H : NominalConeAssembly.Certificate W}
  {ld : ModulatedProfileAssembly.LoopData W} {v : ModulatedProfileAssembly.Witness ld}
  {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}

/-- **The angular frequency of the base flow on the carrier of a label.** For every prepared
geometry `a` with constant `M`, every label `L` of band `n` and every point `p` of the carrier of
`L`, the normalized angular frequency of the base flow in the chart of band `n` satisfies
`1 / (4 M²) ≤ |F p|`.

Why it matters: it states the floor for the labels of the pulses, with the one constant `M` of
the prepared geometry. Proof idea: the instance of `abs_frequency_ge` at the phase family of sign
`0`; the band of every label is a large band. -/
theorem prepared_abs_frequency_ge (a : Prepared H v upper B r0 N0) (L : Index W a.N) {p : Slow}
    (hp : p ∈ (domain W a.N).carrier L) :
    1 / (4 * a.M ^ 2) ≤ |frequency H v upper B (BaseChartJets.cellBand L) p| :=
  abs_frequency_ge (family H v a 0) a.one_le_M L (a.large _ L.property) hp

/-- **The swirl of the base flow on the carrier of a label.** For every prepared geometry `a`
with constant `M`, every label `L` of band `n` and every point `p` of the carrier of `L`, the
normalized azimuthal velocity component `p.1 · F p` of the base flow satisfies
`1 / (4 M³) ≤ |p.1 · F p|`.

Why it matters: this is the floor by which the module `WaveSize` divides. Proof idea: it is the
instance of `abs_radius_mul_frequency_ge` at the phase family of sign `0` of the prepared
geometry; the band of every label is a large band. -/
@[answers precision : family]
theorem prepared_abs_swirl_ge (a : Prepared H v upper B r0 N0) (L : Index W a.N) {p : Slow}
    (hp : p ∈ (domain W a.N).carrier L) :
    1 / (4 * a.M ^ 3) ≤ |p.1 * frequency H v upper B (BaseChartJets.cellBand L) p| :=
  abs_radius_mul_frequency_ge (family H v a 0) a.one_le_M L (a.large _ L.property) hp

end Prepared

end NavierStokes.Precision.BaseFloor
