/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Matching.PositiveRepresentatives
import NavierStokes.Base.Slow.Base.Borel

/-!
# Similarity coordinates across the endpoint time

At `t = 1` we have `τ = 0`, and for `z ≠ 0` the equation `q - z²q^a = 0` of Section 3.1 has the
explicit positive root `q = (z²)^{1/(1-a)}`, where the slope `1 - az²q^{a-1}` equals `1 - a > 0`.
So `(0, z)` lies in the open target of the stable branch of `(q, z) ↦ (q - z²q^a, z)`, and the
smooth inverse of that branch extends `q`, `X = s/q` and `η = z q^{-D}` of (4.1) (with `a = 2h`)
smoothly across `t = 1` away from the axis `z = 0`. The extension agrees with the physical chart
for `t < 1`, and near each endpoint `(1, s, z)` it stays above half the endpoint root. The last
section transports these facts to Cartesian space-time points.

## Main definitions

* `endpointRoot`: the value `q = (z²)^{1/(1-a)}` at `t = 1`.
* `domain`: the extension domain.
* `qExtension`, `chartExtension`: the extended `q` and chart.
* `cartesianDomain`, `cartesianExtension`: the Cartesian forms.

## Main results

* `domain_open`, `endpoint_mem_domain`, `past_mem_domain`: the domain is open and contains the
  endpoint and the past.
* `chartExtension_smoothAt`, `chartExtension_eq_physical`: the extension is smooth and agrees
  with the physical chart for `t < 1`.
* `endpoint_neighborhood`, `cartesian_endpoint_neighborhood`: neighborhoods of the endpoint.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 3.1: the endpoints `η = ±1` with `q > 0`, which describe `t = 1` away from the singular
  point.
-/

open NavierStokes.SimilarityProfile (PhysicalPoint)
open NavierStokes.SlowBorelBase (Chart)

noncomputable section

namespace NavierStokes.EndpointCoordinates

open Set Filter Function
open scoped Topology ContDiff
open SimilarityCoordinates

/-- The positive root `q = (z²)^{1/(1-a)}` of `q - z²q^a = 0`, the value of `q` at `t = 1`. -/
noncomputable def endpointRoot (a z : ℝ) : ℝ := (z ^ 2) ^ (1 - a)⁻¹

/-- The endpoint root is positive for `z ≠ 0`. -/
theorem endpointRoot_pos (a : ℝ) {z : ℝ} (hz : z ≠ 0) : 0 < endpointRoot a z :=
  Real.rpow_pos_of_pos (sq_pos_of_ne_zero hz) _

/-- The endpoint root solves `q - z²q^a = 0`. -/
private theorem endpointRoot_equation {a z : ℝ} (ha1 : a < 1) (hz : z ≠ 0) :
    forwardScalar a z (endpointRoot a z) = 0 := by
  rw [forwardScalar_factor (endpointRoot_pos a hz), endpointRoot,
    Real.rpow_inv_rpow (sq_nonneg z) (sub_pos.mpr ha1).ne']
  ring

/-- `(endpointRoot a z, z)` lies in the stable branch, which maps it to `(τ, z) = (0, z)`. -/
private theorem endpointRoot_mem_stableSource {a z : ℝ} (ha1 : a < 1) (hz : z ≠ 0) :
    (endpointRoot a z, z) ∈ PositiveRepresentatives.stableSource a := by
  have hp := endpointRoot_pos a hz
  have he := endpointRoot_equation ha1 hz
  have hprod : z ^ 2 * endpointRoot a z ^ a = endpointRoot a z := by
    dsimp only [forwardScalar] at he
    linarith
  refine ⟨hp, (sub_pos.mpr ha1).trans_eq ?_⟩
  rw [scalarSlope, Real.rpow_sub_one hp.ne']
  rw [show z ^ 2 * a * (endpointRoot a z ^ a / endpointRoot a z) =
      a * (z ^ 2 * endpointRoot a z ^ a) / endpointRoot a z by ring,
    hprod, mul_div_cancel_right₀ _ hp.ne']

/-- The map `(t, (s, z)) ↦ (τ, z) = (1 - t, z)`. -/
noncomputable def timeAxial (p : PhysicalPoint) : ℝ × ℝ := (1 - p.1, p.2.2)

/-- Physical points whose `(τ, z)` lies in the stable target, for `a = 2h`. -/
noncomputable def domain (h : ℝ) : Set PhysicalPoint :=
  timeAxial ⁻¹' PositiveRepresentatives.stableTarget (2 * h)

/-- The smooth extension of `q`, through the stable inverse. -/
noncomputable def qExtension (h : ℝ) (p : PhysicalPoint) : ℝ :=
  (PositiveRepresentatives.stableInverse (2 * h) (timeAxial p)).1

/-- The extension of `η = z q^{-(1-2h)/2}`. -/
noncomputable def etaExtension (h : ℝ) (p : PhysicalPoint) : ℝ :=
  p.2.2 / qExtension h p ^ ((1 - 2 * h) / 2)

/-- The extension of `X = s/q`. -/
noncomputable def XExtension (h : ℝ) (p : PhysicalPoint) : ℝ := p.2.1 / qExtension h p

/-- The extended inner coordinates `(X, η)`. -/
noncomputable def innerExtension (h : ℝ) (p : PhysicalPoint) : ℝ × ℝ :=
  (XExtension h p, etaExtension h p)

/-- The extended chart `(q, (X, η))`. -/
noncomputable def chartExtension (h : ℝ) (p : PhysicalPoint) : Chart :=
  (qExtension h p, innerExtension h p)

/-- `timeAxial` is smooth. -/
private theorem timeAxial_smooth : ContDiff ℝ ∞ timeAxial :=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd.snd

/-- The extension domain is open. -/
theorem domain_open (h : ℝ) : IsOpen (domain h) :=
  (PositiveRepresentatives.stableTarget_open (2 * h)).preimage timeAxial_smooth.continuous

/-- Endpoint points `(1, (s, z))` with `z ≠ 0` lie in the domain. -/
private theorem endpoint_mem_domain {h : ℝ} (hh1 : h < 1 / 2)
    (s : ℝ) {z : ℝ} (hz : z ≠ 0) : (1, (s, z)) ∈ domain h :=
  ⟨_, endpointRoot_mem_stableSource (by linarith) hz,
    Prod.ext ((endpointRoot_equation (by linarith) hz).trans (sub_self 1).symm) rfl⟩

/-- Every point with `t < 1` lies in the domain. -/
theorem past_mem_domain {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) : p ∈ domain h :=
  PositiveRepresentatives.positiveTime_mem_stableTarget (by linarith) (by linarith) (sub_pos.mpr hp)

/-- The extended `q` is positive on the domain. -/
theorem qExtension_pos {h : ℝ} {p : PhysicalPoint} (hp : p ∈ domain h) : 0 < qExtension h p :=
  (PositiveRepresentatives.stableInverse_spec hp).1.1

/-- The extended `q` is smooth on the domain. -/
private theorem qExtension_smoothAt {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p ∈ domain h) : ContDiffAt ℝ ∞ (qExtension h) p :=
  ((PositiveRepresentatives.stableInverse_smoothAt (by linarith) (by linarith) hp).comp p
    timeAxial_smooth.contDiffAt).fst

/-- The extended chart is smooth on the domain. -/
theorem chartExtension_smoothAt {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p ∈ domain h) : ContDiffAt ℝ ∞ (chartExtension h) p := by
  have hq := qExtension_smoothAt hh hh1 hp
  have hpos := qExtension_pos hp
  exact hq.prodMk ((contDiffAt_snd.fst.div hq hpos.ne').prodMk
    (contDiffAt_snd.snd.div (hq.rpow_const_of_ne hpos.ne') (Real.rpow_pos_of_pos hpos _).ne'))

/-- At `t = 1` the extended `q` is the endpoint root. -/
private theorem qExtension_endpoint {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (s : ℝ) {z : ℝ} (hz : z ≠ 0) : qExtension h (1, (s, z)) = endpointRoot (2 * h) z := by
  have he := PositiveRepresentatives.stableInverse_forwardMap (by linarith) (by linarith)
    (endpointRoot_mem_stableSource (by linarith : 2 * h < 1) hz)
  have hf : forwardMap (2 * h) (endpointRoot (2 * h) z, z) = timeAxial (1, (s, z)) :=
    Prod.ext ((endpointRoot_equation (by linarith) hz).trans (sub_self 1).symm) rfl
  rw [hf] at he
  exact congrArg Prod.fst he

/-- For `t < 1` the extended `q` is the physical `q`. -/
private theorem qExtension_eq_physical {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) : qExtension h p = SimilarityProfile.q h p := by
  simpa only [qExtension, timeAxial, SimilarityProfile.q, inverseMap] using
    congrArg (fun x : ℝ × ℝ ↦ x.1)
      (PositiveRepresentatives.stableInverse_eq_inverseMap
        (by linarith : 0 < 2 * h) (by linarith : 2 * h < 1) (sub_pos.mpr hp))

/-- For `t < 1` the extended chart is the physical chart. -/
theorem chartExtension_eq_physical {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) : chartExtension h p = SlowBorelBase.physicalChart h p := by
  change (qExtension h p, (p.2.1 / qExtension h p, p.2.2 / qExtension h p ^ ((1 - 2 * h) / 2))) =
    (SimilarityProfile.q h p,
      (p.2.1 / SimilarityProfile.q h p, p.2.2 / SimilarityProfile.q h p ^ ((1 - 2 * h) / 2)))
  rw [qExtension_eq_physical hh hh1 hp]

/-- Each endpoint `(1, s, z)` with `z ≠ 0` has an open neighborhood on which the extended chart
is smooth and `q` exceeds half the endpoint root, both for the extension and, where `t < 1`,
for the physical `q`. -/
private theorem endpoint_neighborhood {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (s : ℝ) {z : ℝ} (hz : z ≠ 0) :
    ∃ U : Set PhysicalPoint, IsOpen U ∧ (1, (s, z)) ∈ U ∧ U ⊆ domain h ∧
      ContDiffOn ℝ ∞ (chartExtension h) U ∧
      0 < endpointRoot (2 * h) z / 2 ∧
      ∀ p ∈ U, endpointRoot (2 * h) z / 2 < qExtension h p ∧
        (p.1 < 1 → endpointRoot (2 * h) z / 2 < SimilarityProfile.q h p) := by
  have hq := endpointRoot_pos (2 * h) hz
  have hU : IsOpen (domain h ∩ qExtension h ⁻¹' Ioi (endpointRoot (2 * h) z / 2)) :=
    ContinuousOn.isOpen_inter_preimage
      (fun _ hp ↦ (qExtension_smoothAt hh hh1 hp).continuousAt.continuousWithinAt)
      (domain_open h) isOpen_Ioi
  refine ⟨_, hU, ⟨endpoint_mem_domain hh1 s hz, ?_⟩, inter_subset_left,
    fun _ hp ↦ (chartExtension_smoothAt hh hh1 hp.1).contDiffWithinAt, half_pos hq,
    fun p hp ↦ ⟨hp.2, fun ht ↦ qExtension_eq_physical hh hh1 ht ▸ hp.2⟩⟩
  change endpointRoot (2 * h) z / 2 < qExtension h (1, (s, z))
  rw [qExtension_endpoint hh hh1 s hz]
  linarith

/-! ## The Cartesian chart of the slow base -/

/-- Cartesian space-time points whose profile point lies in the domain. -/
noncomputable def cartesianDomain (h : ℝ) : Set ProblemStatement.SpaceTime :=
  (fun z ↦ AxisymmetricFields.profilePoint z.1 z.2) ⁻¹' domain h

/-- The extended chart composed with the profile point map. -/
noncomputable def cartesianExtension (h : ℝ) (z : ProblemStatement.SpaceTime) : Chart :=
  chartExtension h (AxisymmetricFields.profilePoint z.1 z.2)

/-- The Cartesian domain is open. -/
theorem cartesianDomain_open (h : ℝ) : IsOpen (cartesianDomain h) :=
  (domain_open h).preimage (AxisymmetricFields.contDiff_profilePoint (n := ∞)).continuous

/-- Endpoint points `(1, x)` with `x₂ ≠ 0` lie in the Cartesian domain. -/
theorem cartesian_endpoint_mem {h : ℝ} (hh1 : h < 1 / 2)
    {x : ℝ^3} (hx : x 2 ≠ 0) : (1, x) ∈ cartesianDomain h :=
  endpoint_mem_domain hh1 (AxisymmetricFields.radialEnergy x) hx

/-- The Cartesian extension is smooth on its domain. -/
theorem cartesianExtension_smoothAt {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {z : ProblemStatement.SpaceTime} (hz : z ∈ cartesianDomain h) :
    ContDiffAt ℝ ∞ (cartesianExtension h) z :=
  (chartExtension_smoothAt hh hh1 hz).comp z AxisymmetricFields.contDiff_profilePoint.contDiffAt

/-- The Cartesian extension is smooth on its domain, as a `ContDiffOn` statement. -/
theorem cartesianExtension_smoothOn {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) :
    ContDiffOn ℝ ∞ (cartesianExtension h) (cartesianDomain h) :=
  fun _ hz ↦ (cartesianExtension_smoothAt hh hh1 hz).contDiffWithinAt

/-- The Cartesian extension at `(1, x)` in closed form. -/
theorem cartesianExtension_endpoint {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {x : ℝ^3} (hx : x 2 ≠ 0) :
    cartesianExtension h (1, x) =
      (endpointRoot (2 * h) (x 2),
        (AxisymmetricFields.radialEnergy x / endpointRoot (2 * h) (x 2),
          x 2 / endpointRoot (2 * h) (x 2) ^ ((1 - 2 * h) / 2))) := by
  simp only [cartesianExtension, chartExtension, innerExtension, XExtension, etaExtension,
    AxisymmetricFields.profilePoint, qExtension_endpoint hh hh1 _ hx]

/-- For `t < 1` the Cartesian extension is the Cartesian chart. -/
theorem cartesianExtension_eq_physical {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {z : ProblemStatement.SpaceTime} (hz : z.1 < 1) :
    cartesianExtension h z = SlowBorelBase.cartesianChart h z :=
  chartExtension_eq_physical hh hh1 hz

/-- The Cartesian form of `endpoint_neighborhood`. -/
theorem cartesian_endpoint_neighborhood {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {x : ℝ^3} (hx : x 2 ≠ 0) :
    ∃ U : Set ProblemStatement.SpaceTime, IsOpen U ∧ (1, x) ∈ U ∧ U ⊆ cartesianDomain h ∧
      ContDiffOn ℝ ∞ (cartesianExtension h) U ∧
      0 < endpointRoot (2 * h) (x 2) / 2 ∧
      ∀ z ∈ U, endpointRoot (2 * h) (x 2) / 2 < (cartesianExtension h z).1 ∧
        (z.1 < 1 → endpointRoot (2 * h) (x 2) / 2 < (SlowBorelBase.cartesianChart h z).1) := by
  obtain ⟨V, hV, hxV, hVD, _, hq, hb⟩ :=
    endpoint_neighborhood hh hh1 (AxisymmetricFields.radialEnergy x) hx
  let P := fun z : ProblemStatement.SpaceTime ↦ AxisymmetricFields.profilePoint z.1 z.2
  refine ⟨P ⁻¹' V, hV.preimage (AxisymmetricFields.contDiff_profilePoint (n := ∞)).continuous,
    hxV, fun z hz ↦ hVD hz, (cartesianExtension_smoothOn hh hh1).mono (fun z hz ↦ hVD hz), hq,
    fun z hz ↦ ⟨(hb (P z) hz).1,
      fun ht ↦ cartesianExtension_eq_physical hh hh1 ht ▸ (hb (P z) hz).1⟩⟩

end NavierStokes.EndpointCoordinates
