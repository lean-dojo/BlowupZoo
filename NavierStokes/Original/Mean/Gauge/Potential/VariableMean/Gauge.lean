/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Waves.Signed.Request

/-!
# The similarity-dependent mean gauge

The mean pressure and the stream potential of (8.12) and (8.14) are compact radial primitives on a
window whose endpoints are multiplied by the gauge length `sqrt(q)` of each slow fiber. The cutoff,
the normalized density `ρ`, the compact primitive and the resulting mean pressure, stream potential
and alias are defined on each slow fiber. They are packaged as `GaugeData`, from which the
reconstructed, temporal and rank stage states are built. The construction commutes with chart
changes, and the jets of the fiber integrals are bounded.

## Main definitions

* `SupportedGauge`: support in the moving window `[ell a, ell b]` on every fiber.
* `compactPrimitive`, `pressureSource`, `meanPressure`, `streamPotential`, `compactAlias`: the
  fiberwise radial constructions.
* `qLength`: the gauge length `sqrt(q)`.
* `GaugeData`, `similarityGauge`: the radial reconstruction data with a gauge length per stage.
* `reconstructState`, `temporalStageState`, `rankStageState`: the stage states.

## Main results

* `compactPrimitive_reference`: the compact primitive as past integral minus cutoff times total.
* `compactPrimitive_contDiffOn`: smoothness of the compact primitive on the slow domain.
* `meanPressure_coverPull`, `streamPotential_coverPull`: naturality under cover pullbacks.
* `physicalIntegrals_finiteJets_local`: local jet bounds for the fiber integrals.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 8.3: the bump `ρ` and the reconstructions (8.12) and (8.14) of the mean pressure and the
  azimuthal vector potential.
-/

noncomputable section

namespace NavierStokes.VariableGaugeMean

open Set Function Filter MeasureTheory
open scoped ContDiff Topology Interval BigOperators

section Scale

/-- The positive radius is homogeneous of degree one. -/
private theorem positiveRadius_scale {l : ℝ} (hl : l ≠ 0) (a r : ℝ) :
    RadialPullback.positiveRadius (l * a) (l * r) = l * RadialPullback.positiveRadius a r := by
  unfold RadialPullback.positiveRadius
  rw [show l * r - l * a = l * (r - a) by ring, mul_div_mul_left _ _ hl]
  ring

/-- A positive factor comes out of a real power whatever the sign of the other factor. -/
theorem mul_rpow_of_pos {l : ℝ} (hl : 0 < l) (y d : ℝ) : (l * y) ^ d = l ^ d * y ^ d := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg hl hy), Real.rpow_def_of_neg hy,
      Real.rpow_def_of_pos hl, Real.log_mul hl.ne' hy.ne, add_mul, Real.exp_add]
    ring
  · rcases eq_or_ne d 0 with rfl | hd
    · simp
    · simp [Real.zero_rpow hd]
  · exact Real.mul_rpow hl.le hy.le

/-- The power chart is homogeneous of degree `d`. -/
private theorem powerChart_scale {l : ℝ} (hl : 0 < l) (a d r : ℝ) :
    RadialPullback.powerChart d (l * a) (l * r) = l ^ d * RadialPullback.powerChart d a r := by
  unfold RadialPullback.powerChart
  rw [show l * a / 4 = l * (a / 4) by ring, positiveRadius_scale hl.ne', mul_rpow_of_pos hl]

/-- The physical cutoff is invariant under a common positive scaling. -/
theorem physicalCutoff_scale {l : ℝ} (hl : 0 < l) (a b d r : ℝ) :
    RadialPullback.physicalCutoff d (l * a) (l * b) (l * r) =
      RadialPullback.physicalCutoff d a b r := by
  unfold RadialPullback.physicalCutoff
  rw [powerChart_scale hl, mul_rpow_of_pos hl, mul_rpow_of_pos hl]
  exact MeanChartCompatibility.interiorCutoff_scale (Real.rpow_pos_of_pos hl d).ne' _ _ _

end Scale

section Gauge

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The radial variable divided by the gauge length of the fiber. -/
noncomputable def radialRatio (ell : S → ℝ) (z : PressureStream.Lift S) : ℝ := z.1 / ell z.2.1

/-- The gauge cutoff: the physical cutoff in the radial ratio. -/
noncomputable def cutoff (d a b : ℝ) (ell : S → ℝ) (z : PressureStream.Lift S) : ℝ :=
  RadialPullback.physicalCutoff d a b (radialRatio ell z)

/-- The normalized density `ρ` in the radial ratio, divided by the gauge length. -/
noncomputable def density (a b : ℝ) (hab : a < b) (ell : S → ℝ)
    (z : PressureStream.Lift S) : ℝ :=
  (ell z.2.1)⁻¹ * PressureStream.rho a b hab (radialRatio ell z)

/-- The function vanishes outside the window `[ell a, ell b]` on every fiber over `U`. -/
noncomputable def SupportedGauge (a b : ℝ) (ell : S → ℝ) (U : Set S)
    (f : PressureStream.Lift S → ℝ) : Prop :=
  ∀ z, z.2.1 ∈ U → f z ≠ 0 → z.1 ∈ Icc (ell z.2.1 * a) (ell z.2.1 * b)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- Support in the moving windows `[ell s * a, ell s * b]` over `U` gives support in every fixed
window `[c, e]` that contains them. -/
theorem SupportedGauge.supportedOn {a b c e : ℝ} {ell : S → ℝ} {U : Set S}
    {f : PressureStream.Lift S → ℝ} (hf : SupportedGauge a b ell U f)
    (hleft : ∀ s ∈ U, c ≤ ell s * a) (hright : ∀ s ∈ U, ell s * b ≤ e) :
    PhysicalMeanDomain.SupportedOn c e U f := fun z hz hn ↦
  ⟨(hleft _ hz).trans (hf z hz hn).1, (hf z hz hn).2.trans (hright _ hz)⟩

/-- The compact radial primitive of `f` on the window `[ell s * a, ell s * b]` of the slow fiber
through the point. -/
noncomputable def compactPrimitive (d a b M : ℝ) (ell : S → ℝ) (v : Plane)
    (f : PressureStream.Lift S → ℝ) (z : PressureStream.Lift S) : ℝ :=
  RadialPullback.physicalCompact d (ell z.2.1 * a) (ell z.2.1 * b) M ((0 : S), v) f z

/-- The pressure source `g_r - ρ P` of (8.12): the function minus the density times its
pressure mass. -/
noncomputable def pressureSource (a b : ℝ) (hab : a < b) (ell : S → ℝ)
    (f : PressureStream.Lift S → ℝ) (z : PressureStream.Lift S) : ℝ :=
  f z - density a b hab ell z * PressureStream.pressureMass f z.2.1

/-- The mean pressure `p_m` of (8.12): the compact primitive of the pressure source. -/
noncomputable def meanPressure (d a b M : ℝ) (hab : a < b) (ell : S → ℝ)
    (v : Plane) (f : PressureStream.Lift S → ℝ) : PressureStream.Lift S → ℝ :=
  compactPrimitive d a b M ell v (pressureSource a b hab ell f)

/-- The stream potential of (8.14): the compact primitive of the weighted source divided
by the radius. -/
noncomputable def streamPotential (d a b M : ℝ) (ell : S → ℝ) (v : Plane)
    (f : PressureStream.Lift S → ℝ) : PressureStream.Lift S → ℝ :=
  PressureStream.divideRadius (compactPrimitive d a b M ell v (PressureStream.weightedSource f))

/-- The alias of the compact primitive, from the physical alias on the scaled window. -/
noncomputable def compactAlias (d a b M : ℝ) (ell : S → ℝ) (v : Plane)
    (f : PressureStream.Lift S → ℝ) (z : PressureStream.Lift S) : ℝ :=
  RadialPullback.physicalAlias d (ell z.2.1 * a) (ell z.2.1 * b) M ((0 : S), v) f z

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The gauge cutoff is the physical cutoff on the scaled window. -/
private theorem cutoff_eq_scaled {a b : ℝ} (d : ℝ)
    (ell : S → ℝ) (z : PressureStream.Lift S) (hl : 0 < ell z.2.1) :
    cutoff d a b ell z =
      RadialPullback.physicalCutoff d (ell z.2.1 * a) (ell z.2.1 * b) z.1 := by
  have h := physicalCutoff_scale hl a b d (z.1 / ell z.2.1)
  rw [mul_div_cancel₀ _ hl.ne'] at h
  exact h.symm

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The gauge density is `ρ` on the scaled window. -/
private theorem density_eq_scaled {a b : ℝ} (hab : a < b) (ell : S → ℝ)
    (z : PressureStream.Lift S) (hl : 0 < ell z.2.1) :
    density a b hab ell z = PressureStream.rho (ell z.2.1 * a) (ell z.2.1 * b)
      (mul_lt_mul_of_pos_left hab hl) z.1 := by
  have h := MeanChartCompatibility.rho_scale hl hab (z.1 / ell z.2.1)
  rw [mul_div_cancel₀ _ hl.ne'] at h
  exact h.symm

/-- The radial ratio is smooth where the gauge length is smooth and positive. -/
theorem radialRatio_contDiffOn {ell : S → ℝ} {U : Set S}
    (hl : ContDiffOn ℝ ∞ ell U) (hp : ∀ s ∈ U, 0 < ell s) :
    ContDiffOn ℝ ∞ (radialRatio ell) (PhysicalMeanDomain.slowDomain U) :=
  contDiffOn_fst.div (hl.comp contDiffOn_snd.fst (fun _ hs ↦ hs)) (fun _ hs ↦ (hp _ hs).ne')

/-- The gauge density is smooth where the gauge length is smooth and positive. -/
theorem density_contDiffOn {a b : ℝ} (hab : a < b) {ell : S → ℝ} {U : Set S}
    (hl : ContDiffOn ℝ ∞ ell U) (hp : ∀ s ∈ U, 0 < ell s) :
    ContDiffOn ℝ ∞ (density a b hab ell) (PhysicalMeanDomain.slowDomain U) :=
  ((hl.comp contDiffOn_snd.fst (fun _ hs ↦ hs)).inv (fun _ hs ↦ (hp _ hs).ne')).mul
    ((PressureStream.rho_contDiff a b hab).comp_contDiffOn (radialRatio_contDiffOn hl hp))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The pressure source of a gauge-supported function is gauge supported. -/
theorem pressureSource_supported {a b : ℝ} (hab : a < b) {ell : S → ℝ} {U : Set S}
    (hl : ∀ s ∈ U, 0 < ell s) {f : PressureStream.Lift S → ℝ}
    (hf : SupportedGauge a b ell U f) : SupportedGauge a b ell U
        (pressureSource a b hab ell f) := by
  intro z hz hn
  by_contra hnot
  have hf0 : f z = 0 := by by_contra he; exact hnot (hf z hz he)
  have hd0 : density a b hab ell z = 0 := by
    by_contra he
    rw [density_eq_scaled hab ell z (hl _ hz)] at he
    exact hnot (PressureStream.rho_support _ _ _ he)
  exact hn (by simp [pressureSource, hf0, hd0])

end Gauge

section Q

open TorusInverse

/-- The gauge length `sqrt(q)` at a slow point. Slow variables are ordered `(T, Z)`, as
in the rank and domain constructions. -/
noncomputable def qLength (coord : ℝ) (s : Plane) : ℝ :=
  Real.sqrt (SimilarityCoordinates.coordinateQ coord s)

/-- The `q`-length is positive for positive time. -/
theorem qLength_pos {coord : ℝ} (hc : 0 < coord) (hc1 : coord < 1)
    {s : Plane} (hs : 0 < s.1) : 0 < qLength coord s :=
  Real.sqrt_pos.mpr (SimilarityCoordinates.coordinateQ_spec hc hc1 hs).1

/-- The `q`-length is smooth for positive time. -/
theorem qLength_contDiffOn {coord : ℝ} (hc : 0 < coord) (hc1 : coord < 1) :
    ContDiffOn ℝ ∞ (qLength coord) {s : Plane | 0 < s.1} := by
  intro s hs
  exact ((SimilarityCoordinates.coordinateQ_smooth hc hc1 hs).sqrt
    (SimilarityCoordinates.coordinateQ_spec hc hc1 hs).1.ne').contDiffWithinAt

end Q

section AnchorReference

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The past transport integral of the normalized source in the power chart. -/
noncomputable def physicalPast (d c M : ℝ) (v : E) (f : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  TransportPrimitive.pastIntegral M v (RadialPullback.normalizeSource d c f)
    (RadialPullback.liftChart (RadialPullback.powerChart d c) z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A source supported in `[a, b]` has the same normalization from any anchor
`c ≤ a`. -/
theorem normalizeSource_anchor_eq {c a b d : ℝ} (hc : 0 < c) (hca : c ≤ a)
    (hab : a < b) (hd : 0 < d) {f : ℝ × E → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialPullback.normalizeSource d c f = RadialPullback.normalizeSource d a f := by
  have ha : 0 < a := hc.trans_le hca
  have hcb : c < b := hca.trans_lt hab
  have hcs : RadialAlias.RadiallySupported c b f := fun z hz ↦
    ⟨hca.trans (hs hz).1, (hs hz).2⟩
  funext z
  by_cases hz : 0 < z.1
  · rw [RadialPullback.normalizeSource_eq_formula hc hcb hd hz hcs,
      RadialPullback.normalizeSource_eq_formula ha hab hd hz hs]
  · rw [TransportPrimitive.radial_zero_of_lt
        (RadialPullback.normalizeSource_supported hc hcb hd hcs)
      ((le_of_not_gt hz).trans_lt (Real.rpow_pos_of_pos hc d)),
      TransportPrimitive.radial_zero_of_lt (RadialPullback.normalizeSource_supported ha hab hd hs)
        ((le_of_not_gt hz).trans_lt (Real.rpow_pos_of_pos ha d))]

/-- Changing the auxiliary regularization radius leaves the primitive
unchanged; only the compactification cutoff remains. -/
private theorem physicalCompact_reference {c a b d M : ℝ} (hc : 0 < c) (hca : c ≤ a)
    (hab : a < b) (hd : 0 < d) (v : E) {f : ℝ × E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    RadialPullback.physicalCompact d a b M v f z = physicalPast d c M v f z -
      RadialPullback.physicalCutoff d a b z.1 * PressureStream.physicalTotal d c M v f z := by
  have ha : 0 < a := hc.trans_le hca
  have he := normalizeSource_anchor_eq hc hca hab hd hs
  by_cases hz : a ≤ z.1
  · unfold RadialPullback.physicalCompact RadialPullback.pullback TransportPrimitive.compactIntegral
      physicalPast PressureStream.physicalTotal RadialPullback.physicalCutoff
          RadialPullback.liftChart
    simp only [Function.comp_apply, smul_eq_mul]
    rw [RadialPullback.powerChart_eq ha (by linarith) d,
      RadialPullback.powerChart_eq hc (by linarith) d, he]
  · have hlt : z.1 < a := lt_of_not_ge hz
    rw [TransportPrimitive.radial_zero_of_lt
      (RadialPullback.physicalCompact_supported ha hab hd hf hs M v) hlt,
      RadialPullback.physicalCutoff_zero_left ha hab hlt, zero_mul, sub_zero]
    unfold physicalPast
    rw [he]
    exact (TransportPrimitive.pastIntegral_eq_zero_of_le
      (RadialPullback.normalizeSource_contDiff (a := a) d hf).continuous
      (RadialPullback.normalizeSource_supported ha hab hd hs) _
      (Real.rpow_lt_rpow (RadialPullback.positiveRadius_pos (by positivity) _).le
        (RadialPullback.positiveRadius_lt (by positivity) (by linarith) hlt) hd).le).symm

end AnchorReference

section LocalGauge

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The compact primitive acts fiber by fiber. -/
theorem compactPrimitive_fiberLocal (d a b M : ℝ) (ell : S → ℝ) (v : Plane) :
    PhysicalMeanDomain.FiberLocal (compactPrimitive d a b M ell v) := by
  intro f g s he r Y
  exact PhysicalMeanDomain.physicalCompact_fiberLocal d (ell s * a) (ell s * b) M v f g s he r Y

/-- The past integral acts fiber by fiber. -/
private theorem physicalPast_fiberLocal (d c M : ℝ) (v : Plane) :
    PhysicalMeanDomain.FiberLocal (physicalPast d c M ((0 : S), v)) := by
  intro f g s he r Y
  simp [physicalPast, TransportPrimitive.pastIntegral, TransportPrimitive.shift,
    RadialPullback.normalizeSource, RadialPullback.liftChart, he]

/-- The total integral acts fiber by fiber. -/
theorem physicalTotal_fiberLocal (d c M : ℝ) (v : Plane) :
    PhysicalMeanDomain.FiberLocal (PressureStream.physicalTotal d c M ((0 : S), v)) := by
  intro f g s he r Y
  simp [PressureStream.physicalTotal, TransportPrimitive.totalIntegral, TransportPrimitive.shift,
    RadialPullback.normalizeSource, RadialPullback.liftChart, he]

/-- Freezing the slow variable of a function smooth on the slow domain gives a smooth
function. -/
theorem freezeSlow_contDiff {U : Set S} (hU : IsOpen U) {s : S} (hs : s ∈ U)
    {f : PressureStream.Lift S → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U)) :
    ContDiff ℝ ∞ (PhysicalMeanDomain.freezeSlow s f) := by
  have hm : ContDiff ℝ ∞ (fun z : PressureStream.Lift S ↦ (z.1, (s, z.2.2))) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd.snd)
  rw [contDiff_iff_contDiffAt]
  intro z
  exact (hf.contDiffAt ((PhysicalMeanDomain.slowDomain_open hU).mem_nhds hs)).comp z hm.contDiffAt

/-- The compact primitive is the past integral minus the cutoff times the total integral,
from any anchor `c` below the window. -/
theorem compactPrimitive_reference {c a b d M : ℝ} (hc : 0 < c)
    (hab : a < b) (hd : 0 < d) (ell : S → ℝ) (v : Plane)
    {U : Set S} (hU : IsOpen U) (hl : ∀ s ∈ U, 0 < ell s)
    (hleft : ∀ s ∈ U, c ≤ ell s * a) {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U)) (hs : SupportedGauge a b ell U f)
    (z : PressureStream.Lift S) (hz : z.2.1 ∈ U) :
    compactPrimitive d a b M ell v f z = physicalPast d c M ((0 : S), v) f z -
      cutoff d a b ell z * PressureStream.physicalTotal d c M ((0 : S), v) f z := by
  let g := PhysicalMeanDomain.freezeSlow z.2.1 f
  have hg : ContDiff ℝ ∞ g := freezeSlow_contDiff hU hz hf
  have hgs : RadialAlias.RadiallySupported (ell z.2.1 * a) (ell z.2.1 * b) g := by
    intro p hp
    exact hs (p.1, (z.2.1, p.2.2)) hz hp
  have he (r : ℝ) (Y : Plane) : g (r, (z.2.1, Y)) = f (r, (z.2.1, Y)) := rfl
  have hp := physicalCompact_reference (M := M) hc (hleft _ hz)
      (mul_lt_mul_of_pos_left hab (hl _ hz))
    hd ((0 : S), v) hg hgs z
  rw [PhysicalMeanDomain.physicalCompact_fiberLocal d _ _ M v g f z.2.1 he z.1 z.2.2,
    physicalPast_fiberLocal d c M v g f z.2.1 he z.1 z.2.2,
    physicalTotal_fiberLocal d c M v g f z.2.1 he z.1 z.2.2,
    ← cutoff_eq_scaled d ell z (hl _ hz)] at hp
  exact hp

variable [FiniteDimensional ℝ S]

/-- The past integral is smooth on the slow domain. -/
private theorem physicalPast_contDiffOn {c e d M : ℝ} (hc : 0 < c) (hce : c < e) (hd : 0 < d)
    (v : Plane) {U : Set S} (hU : IsOpen U) {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hs : PhysicalMeanDomain.SupportedOn c e U f) :
    ContDiffOn ℝ ∞ (physicalPast d c M ((0 : S), v) f) (PhysicalMeanDomain.slowDomain U) :=
  (physicalPast_fiberLocal d c M v).contDiffOn_of_supported
    (fun _ hf hs ↦ RadialPullback.pullback_contDiff (a := c) d
      (TransportPrimitive.pastIntegral_contDiff
        (RadialPullback.normalizeSource_contDiff (a := c) d hf)
        (RadialPullback.normalizeSource_supported hc hce hd hs))) hU hf hs

/-- The total integral is smooth on the slow domain. -/
theorem physicalTotal_contDiffOn {c e d M : ℝ} (hc : 0 < c) (hce : c < e) (hd : 0 < d)
    (v : Plane) {U : Set S} (hU : IsOpen U) {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hs : PhysicalMeanDomain.SupportedOn c e U f) :
    ContDiffOn ℝ ∞ (PressureStream.physicalTotal d c M ((0 : S), v) f)
      (PhysicalMeanDomain.slowDomain U) :=
  (physicalTotal_fiberLocal d c M v).contDiffOn_of_supported
    (fun _ hf hs ↦ RadialPullback.pullback_contDiff (a := c) d
      (TransportPrimitive.totalIntegral_contDiff
        (RadialPullback.normalizeSource_contDiff (a := c) d hf)
        (RadialPullback.normalizeSource_supported hc hce hd hs))) hU hf hs

/-- The compact primitive of a smooth gauge-supported function is smooth on the slow
domain. -/
theorem compactPrimitive_contDiffOn {c e a b d M : ℝ} (hc : 0 < c) (hce : c < e)
    (hab : a < b) (hd : 0 < d) (v : Plane)
    {ell : S → ℝ} {U : Set S} (hU : IsOpen U) (hell : ContDiffOn ℝ ∞ ell U)
    (hl : ∀ s ∈ U, 0 < ell s) (hleft : ∀ s ∈ U, c ≤ ell s * a)
    (hright : ∀ s ∈ U, ell s * b ≤ e) {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U)) (hs : SupportedGauge a b ell U f) :
    ContDiffOn ℝ ∞ (compactPrimitive d a b M ell v f) (PhysicalMeanDomain.slowDomain U) := by
  have hsup := hs.supportedOn hleft hright
  have hg := (physicalPast_contDiffOn (M := M) hc hce hd v hU hf hsup).sub
    (((RadialPullback.physicalCutoff_contDiff (a := a) d b).comp_contDiffOn
      (radialRatio_contDiffOn hell hl)).mul
          (physicalTotal_contDiffOn (M := M) hc hce hd v hU hf hsup))
  apply hg.congr
  intro z hz
  exact compactPrimitive_reference hc hab hd ell v hU hl hleft hf hs z hz

end LocalGauge

section IntegralJets

open WeightedRadialPrimitive

/-- The logarithmic weight with zero exponents is 1 inside the window. -/
private theorem logWeight_zero_zero {a b R : ℝ} (ha : 0 < a) (hR : R ∈ Ioo a b) :
    logWeight 0 0 a b 0 R = 1 := by
  have hx := logPosition_mem ha hR
  simp [logWeight, weight, zeta, FlatCutoff.edge_of_pos _ hx.1,
    FlatCutoff.edge_of_pos _ (sub_pos.mpr hx.2)]

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Jets of the normalized source on a fiber are bounded by `K A` when the jets of the
source are bounded by `A`. -/
theorem normalizeSource_unweighted_fiber {c e d : ℝ} (hc : 0 < c) (hce : c < e)
    (hd : 0 < d) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : PressureStream.Lift S → ℝ), ContDiff ℝ ∞ f →
      RadialAlias.RadiallySupported c e f → ∀ A : ℝ, 0 ≤ A → ∀ s : S,
      (∀ j ≤ m, ∀ R ∈ Ioo c e, ∀ Y : Plane,
        ‖iteratedFDeriv ℝ j f (R, (s, Y))‖ ≤ A) →
      ∀ z : PressureStream.Lift S, z.2.1 = s → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (RadialPullback.normalizeSource d c f) z‖ ≤ K * A := by
  obtain ⟨K, hK, hb⟩ := PhysicalMeanDomain.normalizeSource_finiteJets_fiber
    (S := S) (V := ℝ) hc hce hd 0 0 0 m
  refine ⟨K, hK, ?_⟩
  intro f hf hs A hA s hin z hz j hj
  by_cases hR : z.1 ∈ Ioo (c ^ d) (e ^ d)
  · have h := hb f hf A hA s (fun j hj R hR Y ↦ by
        simpa only [logWeight_zero_zero hc hR, mul_one] using hin j hj R hR Y) z hR hz j hj
    simpa only [mul_zero, logWeight_zero_zero (Real.rpow_pos_of_pos hc d) hR, mul_one] using h
  · rw [MeanMomentBounds.supported_zero_outside_open
      (TransportPrimitive.iteratedFDeriv_contDiff
          (RadialPullback.normalizeSource_contDiff (a := c) d hf) j).continuous
      (TransportPrimitive.iteratedFDeriv_supported
          (RadialPullback.normalizeSource_supported hc hce hd hs) j) hR,
      norm_zero]
    exact mul_nonneg hK hA

/-- Jets of the past and total transport integrals are bounded by `A (e - c)`. -/
theorem transportIntegrals_jet_bound_fiber {c e M A : ℝ} (hce : c ≤ e)
    (v : Plane) {f : PressureStream.Lift S → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported c e f) (s : S) (j : ℕ)
    (hin : ∀ R ∈ Icc c e, ∀ Y : Plane,
      ‖iteratedFDeriv ℝ j f (R, (s, Y))‖ ≤ A)
    (z : PressureStream.Lift S) (hz : z.2.1 = s) :
    ‖iteratedFDeriv ℝ j (TransportPrimitive.pastIntegral M ((0 : S), v) f) z‖ ≤ A * (e - c) ∧
      ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), v) f) z‖ ≤ A * (e - c) := by
  let g := iteratedFDeriv ℝ j f
  have hg : Continuous g := (TransportPrimitive.iteratedFDeriv_contDiff hf j).continuous
  have hgs := TransportPrimitive.iteratedFDeriv_supported hs j
  have hgc := PhysicalMeanDomain.freezeSlow_continuous hg z.2.1
  have hss := PhysicalMeanDomain.freezeSlow_supported hgs z.2.1
  have hb : ∀ R ∈ Icc c e, ∀ Y : S × Plane,
      ‖PhysicalMeanDomain.freezeSlow z.2.1 g (R, Y)‖ ≤ A := by
    intro R hR Y
    change ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y.2))‖ ≤ A
    rw [hz]
    exact hin R hR Y.2
  constructor
  · rw [TransportPrimitive.iteratedFDeriv_pastIntegral hf hs,
      ← PhysicalMeanDomain.pastIntegral_freeze M v g z]
    exact TransportPrimitive.pastIntegral_norm_le hce hgc hss hb z
  · rw [TransportPrimitive.iteratedFDeriv_totalIntegral hf hs,
      ← PhysicalMeanDomain.totalIntegral_freeze M v g z]
    exact TransportPrimitive.totalIntegral_norm_le hce hgc hss hb z

/-- The integration and physical radial pullback cost is uniform in the
transport frequency. Every input and output derivative is a joint jet. -/
private theorem physicalIntegrals_finiteJets_fiber {c e d : ℝ} (hc : 0 < c) (hce : c < e)
    (hd : 0 < d) (rlo rhi : ℝ) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℝ) (v : Plane) (f : PressureStream.Lift S → ℝ),
      ContDiff ℝ ∞ f → RadialAlias.RadiallySupported c e f → ∀ A : ℝ, 0 ≤ A → ∀ s : S,
      (∀ j ≤ m, ∀ R ∈ Ioo c e, ∀ Y : Plane,
        ‖iteratedFDeriv ℝ j f (R, (s, Y))‖ ≤ A) →
      ∀ z : PressureStream.Lift S, z.1 ∈ Icc rlo rhi → z.2.1 = s → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (physicalPast d c M ((0 : S), v) f) z‖ ≤ K * A ∧
        ‖iteratedFDeriv ℝ j (PressureStream.physicalTotal d c M ((0 : S), v) f) z‖ ≤ K * A := by
  obtain ⟨KN, hKN, hbN⟩ := normalizeSource_unweighted_fiber (S := S) hc hce hd m
  obtain ⟨KP, hKP, hbP⟩ := RadialPullback.radial_comp_finiteJets_uniform
    (E := S × Plane) (V := ℝ) rlo rhi (RadialPullback.powerChart_contDiff (a := c) d) m
  have hlen : 0 ≤ e ^ d - c ^ d := sub_nonneg.mpr (Real.rpow_le_rpow hc.le hce.le hd.le)
  refine ⟨KP * KN * (e ^ d - c ^ d), mul_nonneg (mul_nonneg hKP hKN) hlen, ?_⟩
  intro M v f hf hs A hA s hin z hR hz j hj
  have hN := RadialPullback.normalizeSource_contDiff (a := c) d hf
  have hsN := RadialPullback.normalizeSource_supported hc hce hd hs
  have hB : 0 ≤ KN * A * (e ^ d - c ^ d) := mul_nonneg (mul_nonneg hKN hA) hlen
  have hI (w : PressureStream.Lift S) (hw : w.2.1 = s) (j : ℕ) (hj : j ≤ m) :=
    transportIntegrals_jet_bound_fiber (M := M) (Real.rpow_le_rpow hc.le hce.le hd.le)
      v hN hsN s j (fun R _ Y ↦ hbN f hf hs A hA s hin (R, (s, Y)) rfl j hj) w hw
  have hp := hbP (TransportPrimitive.pastIntegral M ((0 : S), v)
      (RadialPullback.normalizeSource d c f))
    (TransportPrimitive.pastIntegral_contDiff hN hsN) z hR _ hB
    (fun j hj ↦ (hI (RadialPullback.liftChart (RadialPullback.powerChart d c) z) hz j hj).1) j hj
  have ht := hbP (TransportPrimitive.totalIntegral M ((0 : S), v)
      (RadialPullback.normalizeSource d c f))
    (TransportPrimitive.totalIntegral_contDiff hN hsN) z hR _ hB
    (fun j hj ↦ (hI (RadialPullback.liftChart (RadialPullback.powerChart d c) z) hz j hj).2) j hj
  constructor
  · convert! hp using 1
    ring
  · convert! ht using 1
    ring

end IntegralJets

section StateConstructors

/-- The radial reconstruction data and the gauge length of every stage. -/
structure GaugeData (S : Type) where
  /-- The radial reconstruction data: profile endpoints, exponent, frequencies and direction. -/
  radial : CorrectionState.ReconstructionData
  /-- The gauge length at stage `n` and slow point `s`, which scales the profile window. -/
  length : ℕ → S → ℝ

/-- The similarity gauge in every normalized chart. -/
noncomputable def similarityGauge (h d a b M : ℝ) (hab : a < b) (index : ℕ → ℕ) :
    GaugeData Plane where
  radial :=
    { exponent := d, inner := a, outer := b, inner_lt_outer := hab,
      frequency := fun n ↦ MeanChartCompatibility.radialFrequency h n (index n) d M,
      radialDirection := TorusInverse.vector .radial }
  length := fun _ ↦ qLength (2 * h)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Reconstruct the pressure as the mean pressure of `g_r`, as in (8.12). -/
noncomputable def reconstructState (g : GaugeData S)
    (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) : CorrectionState.State
        (PressureStream.Lift S) :=
  { u with
    pressure := fun n ↦
      meanPressure g.radial.exponent g.radial.inner g.radial.outer (g.radial.frequency n)
        g.radial.inner_lt_outer (g.length n) g.radial.radialDirection (u.gr c n) }

/-- The radial pressure alias: minus the alias of the compact primitive of the pressure
source, in the radial component. -/
noncomputable def pressureAliasState (g : GaugeData S)
    (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) : CorrectionState.Oscillation
        (PressureStream.Lift S) :=
  fun n p ↦ ![-compactAlias g.radial.exponent g.radial.inner g.radial.outer
    (g.radial.frequency n) (g.length n) g.radial.radialDirection
    (pressureSource g.radial.inner g.radial.outer g.radial.inner_lt_outer (g.length n)
        (u.gr c n)) p.1, 0, 0]

/-- The stream potential of the temporal stage, built from the temporal inverse of the
axial mean residual. -/
noncomputable def temporalPotential (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ)
    (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) (n : ℕ) : PressureStream.Lift S → ℝ :=
  streamPotential g.radial.exponent g.radial.inner g.radial.outer (g.radial.frequency n)
    (g.length n) g.radial.radialDirection
        (MeanChartCompatibility.temporalAtIndex h n (index n) (u.axialResidual c n))

/-- The temporal mean increment: `Δβ` and `Δγ` of (8.14) from the temporal potential, and
the temporal inverse of the angular residual. -/
noncomputable def temporalIncrementState (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ)
    (axial : S × Plane) (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) : MeanIncrementBounds.Triple
        (PressureStream.Lift S) where
  radial := fun n ↦ PressureStream.streamBeta (c.operators.epsilon n • axial)
      (temporalPotential g h index c u n)
  angular := fun n ↦ MeanChartCompatibility.temporalAtIndex h n (index n) (u.thetaResidual c n)
  axial := fun n ↦ PressureStream.streamGamma
    (PressureStream.physicalSpeed g.radial.exponent (g.radial.frequency n))
        ((0 : S), g.radial.radialDirection)
    (temporalPotential g h index c u n)

/-- The part of the temporal inverse of the axial residual that the stream potential
does not realize. -/
noncomputable def temporalAxialDifference (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ)
    (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) (n : ℕ) (z : PressureStream.Lift S) : ℝ :=
  MeanChartCompatibility.temporalAtIndex h n (index n) (u.axialResidual c n) z -
    PressureStream.streamGamma
        (PressureStream.physicalSpeed g.radial.exponent (g.radial.frequency n))
      ((0 : S), g.radial.radialDirection) (temporalPotential g h index c u n) z

/-- The temporal alias: minus the fast time derivative of the axial difference, in the
axial component. -/
noncomputable def temporalAliasState (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ)
    (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) : CorrectionState.Oscillation
        (PressureStream.Lift S) :=
  fun n p ↦ ![0, 0, -c.operators.fastTime (temporalAxialDifference g h index c u) n p.1]

/-- The state after the temporal mean stage, with the pressure reconstructed. -/
noncomputable def temporalStageState (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ)
    (axial : S × Plane) (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) : CorrectionState.State
        (PressureStream.Lift S) :=
  reconstructState g c (u.addIncrement (temporalIncrementState g h index axial c u) 0 0 0
    ⟨0, 0, temporalAliasState g h index c u⟩)

/-- The stream potential of the rank stage, built from the desired axial rank correction. -/
noncomputable def rankPotential (g : GaugeData S) (r : CorrectionState.RankData S)
    (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) (n : ℕ) : PressureStream.Lift S → ℝ :=
  streamPotential g.radial.exponent g.radial.inner g.radial.outer (g.radial.frequency n)
    (g.length n) g.radial.radialDirection
        (MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial r c u n))

/-- The rank mean increment: `Δβ` and `Δγ` of (8.14) from the rank potential, and the
angular rank correction. -/
noncomputable def rankIncrementState (g : GaugeData S) (r : CorrectionState.RankData S)
    (axial : S × Plane) (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) : MeanIncrementBounds.Triple
        (PressureStream.Lift S) where
  radial := fun n ↦ PressureStream.streamBeta (c.operators.epsilon n • axial)
      (rankPotential g r c u n)
  angular := fun n ↦ MeanRankUpdate.slowLift (CorrectionState.rankAngular r c u n)
  axial := fun n ↦ PressureStream.streamGamma
    (PressureStream.physicalSpeed g.radial.exponent (g.radial.frequency n))
        ((0 : S), g.radial.radialDirection)
    (rankPotential g r c u n)

/-- The state after the rank stage, with the pressure reconstructed. -/
noncomputable def rankStageState (g : GaugeData S) (r : CorrectionState.RankData S)
    (axial : S × Plane) (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) : CorrectionState.State
        (PressureStream.Lift S) :=
  reconstructState g c
      (u.addIncrement (rankIncrementState g r axial c u) 0 0 0 CorrectionState.ExcludedErrors.zero)

end StateConstructors

section GaugeNaturality

open MeanChartCompatibility

variable {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The pressure source is the fixed-window pressure source on the scaled window. -/
theorem pressureSource_eq_fixed {a b : ℝ} (hab : a < b) (ell : S → ℝ)
    (f : PressureStream.Lift S → ℝ) (z : PressureStream.Lift S) (hl : 0 < ell z.2.1) :
    pressureSource a b hab ell f z = PressureStream.pressureSource (ell z.2.1 * a) (ell z.2.1 * b)
      (mul_lt_mul_of_pos_left hab hl) f z := by
  unfold pressureSource PressureStream.pressureSource
  rw [density_eq_scaled hab ell z hl]

/-- The mean pressure is the fixed-window mean pressure on the scaled window. -/
theorem meanPressure_eq_fixed {a b : ℝ} (hab : a < b) (d M : ℝ) (ell : S → ℝ)
    (v : Plane) (f : PressureStream.Lift S → ℝ) (z : PressureStream.Lift S)
    (hl : 0 < ell z.2.1) :
    meanPressure d a b M hab ell v f z = PressureStream.meanPressure d
      (ell z.2.1 * a) (ell z.2.1 * b) M (mul_lt_mul_of_pos_left hab hl) v f z := by
  unfold meanPressure compactPrimitive PressureStream.meanPressure
  exact PhysicalMeanDomain.physicalCompact_fiberLocal d (ell z.2.1 * a) (ell z.2.1 * b) M v
    _ _ z.2.1 (fun r Y ↦ pressureSource_eq_fixed hab ell f (r, (z.2.1, Y)) hl) z.1 z.2.2

/-- The stream potential is the fixed-window stream potential on the scaled window. -/
theorem streamPotential_eq_fixed (d a b M : ℝ) (ell : S → ℝ)
    (v : Plane) (f : PressureStream.Lift S → ℝ) (z : PressureStream.Lift S) :
    streamPotential d a b M ell v f z = PressureStream.streamPotential d
      (ell z.2.1 * a) (ell z.2.1 * b) M ((0 : S), v) f z := by
  -- Unfolded first, so that the kernel need not compare the two primitives as functions.
  unfold streamPotential PressureStream.streamPotential PressureStream.divideRadius
  rfl

/-- The fixed-window mean pressure depends only on the window endpoints. -/
private theorem meanPressure_congr_endpoints {a b a' b' : ℝ} {hab : a < b} {hab' : a' < b'}
    (ha : a = a') (hb : b = b') (d M : ℝ) (v : Plane)
    (f : PressureStream.Lift S → ℝ) (z : PressureStream.Lift S) :
    PressureStream.meanPressure d a b M hab v f z =
      PressureStream.meanPressure d a' b' M hab' v f z := by grind

/-- Naturality on a single slow fiber.  The source is only required
to be smooth and periodic on its open physical slow domain. -/
theorem meanPressure_coverPull {l a b d : ℝ} (hl : 0 < l) (ha : 0 < a)
    (hab : a < b) (hd : 0 < d) (P : S →L[ℝ] T) (k : ℕ) (M N u : ℝ)
    (v w : Plane) (hshift : M • TemporalMeanUpdate.coverMap k v = (N * l ^ d) • w)
    (ell : S → ℝ) (ell' : T → ℝ) {U : Set T} (hU : IsOpen U)
    {f : PressureStream.Lift T → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U f) (hs : SupportedGauge a b ell' U f)
    (z : PressureStream.Lift S) (hz : P z.2.1 ∈ U) (hzl : 0 < ell z.2.1)
    (hell : ell' (P z.2.1) = l * ell z.2.1) :
    meanPressure d a b M hab ell v (coverPull l P k u f) z =
      (u / l) * meanPressure d a b N hab ell' w f
        (chartLinear l (P.prodMap (TemporalMeanUpdate.coverMap k)) z) := by
  let g := PhysicalMeanDomain.freezeSlow (P z.2.1) f
  have hg : ContDiff ℝ ∞ g := freezeSlow_contDiff hU hz hf
  have hgp : PressureStream.TorusPeriodicLift g := by
    intro r _ Y j
    exact hp r (P z.2.1) hz Y j
  have hgs : RadialAlias.RadiallySupported (l * (ell z.2.1 * a)) (l * (ell z.2.1 * b)) g := by
    intro p hne
    have h := hs (p.1, (P z.2.1, p.2.2)) hz hne
    rw [hell] at h
    simp only [mul_assoc] at h
    exact h
  have he (r : ℝ) (Y : Plane) : g (r, (P z.2.1, Y)) = f (r, (P z.2.1, Y)) := rfl
  have hscaleA : l * (ell z.2.1 * a) = ell' (P z.2.1) * a := by rw [hell]; ring
  have hscaleB : l * (ell z.2.1 * b) = ell' (P z.2.1) * b := by rw [hell]; ring
  have ht := MeanChartCompatibility.meanPressure_coverPull hl (mul_pos hzl ha)
    (mul_lt_mul_of_pos_left hab hzl) hd P k M N u v w hshift hg hgp hgs z
  have hleft : PressureStream.meanPressure d (ell z.2.1 * a) (ell z.2.1 * b) M
      (mul_lt_mul_of_pos_left hab hzl) v (coverPull l P k u g) z =
    PressureStream.meanPressure d (ell z.2.1 * a) (ell z.2.1 * b) M
      (mul_lt_mul_of_pos_left hab hzl) v (coverPull l P k u f) z :=
    PhysicalMeanDomain.meanPressure_fiberLocal d _ _ M _ v
      (coverPull l P k u g) (coverPull l P k u f) z.2.1 (fun _ _ ↦ rfl) z.1 z.2.2
  have hzl' : 0 < ell' (P z.2.1) := by rw [hell]; exact mul_pos hl hzl
  rw [meanPressure_eq_fixed hab d M ell v _ z hzl,
    meanPressure_eq_fixed hab d N ell' w f _ hzl']
  change _ = (u / l) * PressureStream.meanPressure d (l * (ell z.2.1 * a))
    (l * (ell z.2.1 * b)) N _ w g
        (chartLinear l (P.prodMap (TemporalMeanUpdate.coverMap k)) z) at ht
  rw [hleft] at ht
  rw [meanPressure_congr_endpoints (hab' := mul_lt_mul_of_pos_left hab hzl') hscaleA hscaleB] at ht
  exact ht.trans (congrArg (fun t : ℝ ↦ (u / l) * t)
    (PhysicalMeanDomain.meanPressure_fiberLocal d (ell' (P z.2.1) * a)
      (ell' (P z.2.1) * b) N (mul_lt_mul_of_pos_left hab hzl') w g f (P z.2.1) he
      (l * z.1) (TemporalMeanUpdate.coverMap k z.2.2)))

/-- The stream potential commutes with a cover pullback, up to the factor `u / l`. -/
theorem streamPotential_coverPull {l a b d : ℝ} (hl : 0 < l) (ha : 0 < a)
    (hab : a < b) (hd : 0 < d) (P : S →L[ℝ] T) (k : ℕ) (M N u : ℝ)
    (v w : Plane) (hshift : M • TemporalMeanUpdate.coverMap k v = (N * l ^ d) • w)
    (ell : S → ℝ) (ell' : T → ℝ) {U : Set T} (hU : IsOpen U)
    {f : PressureStream.Lift T → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hs : SupportedGauge a b ell' U f)
    (z : PressureStream.Lift S) (hz : P z.2.1 ∈ U) (hzl : 0 < ell z.2.1)
    (hell : ell' (P z.2.1) = l * ell z.2.1) :
    streamPotential d a b M ell v (coverPull l P k u f) z =
      (u / l) * streamPotential d a b N ell' w f
        (chartLinear l (P.prodMap (TemporalMeanUpdate.coverMap k)) z) := by
  let C := P.prodMap (TemporalMeanUpdate.coverMap k)
  let g := PhysicalMeanDomain.freezeSlow (P z.2.1) f
  have hg : ContDiff ℝ ∞ g := freezeSlow_contDiff hU hz hf
  have hgs : RadialAlias.RadiallySupported (l * (ell z.2.1 * a)) (l * (ell z.2.1 * b)) g := by
    intro p hne
    have h := hs (p.1, (P z.2.1, p.2.2)) hz hne
    rw [hell] at h
    simp only [mul_assoc] at h
    exact h
  have he (r : ℝ) (Y : Plane) : g (r, (P z.2.1, Y)) = f (r, (P z.2.1, Y)) := rfl
  have hscaleA : l * (ell z.2.1 * a) = ell' (P z.2.1) * a := by rw [hell]; ring
  have hscaleB : l * (ell z.2.1 * b) = ell' (P z.2.1) * b := by rw [hell]; ring
  have hvector : M • C ((0 : S), v) = (N * l ^ d) • ((0 : T), w) := by
    apply Prod.ext
    · simp [C]
    · exact hshift
  have ht := congrFun (MeanChartCompatibility.streamPotential_pull hl (mul_pos hzl ha)
    (mul_lt_mul_of_pos_left hab hzl) hd C M N u ((0 : S), v) ((0 : T), w) hvector hg hgs) z
  rw [hscaleA, hscaleB] at ht
  have hleft : PressureStream.streamPotential d (ell z.2.1 * a) (ell z.2.1 * b) M
      ((0 : S), v) (coverPull l P k u g) z =
    PressureStream.streamPotential d (ell z.2.1 * a) (ell z.2.1 * b) M
      ((0 : S), v) (coverPull l P k u f) z :=
    PhysicalMeanDomain.streamPotential_fiberLocal d _ _ M v
      (coverPull l P k u g) (coverPull l P k u f) z.2.1 (fun _ _ ↦ rfl) z.1 z.2.2
  rw [streamPotential_eq_fixed, streamPotential_eq_fixed]
  change PressureStream.streamPotential d (ell z.2.1 * a) (ell z.2.1 * b) M
    ((0 : S), v) (coverPull l P k u g) z = (u / l) *
      PressureStream.streamPotential d (ell' (P z.2.1) * a) (ell' (P z.2.1) * b) N
        ((0 : T), w) g (chartLinear l C z) at ht
  rw [hleft] at ht
  exact ht.trans (congrArg (fun t : ℝ ↦ (u / l) * t)
    (PhysicalMeanDomain.streamPotential_fiberLocal d (ell' (P z.2.1) * a)
      (ell' (P z.2.1) * b) N w g f (P z.2.1) he
      (l * z.1) (TemporalMeanUpdate.coverMap k z.2.2)))

end GaugeNaturality

section LocalQuantitative

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- Local bounds on the jets of the past and total integrals by `K A`. -/
theorem physicalIntegrals_finiteJets_local {c e d : ℝ} (hc : 0 < c) (hce : c < e)
    (hd : 0 < d) (rlo rhi : ℝ) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : Set S), IsOpen U → ∀ (M : ℝ) (v : Plane)
      (f : PressureStream.Lift S → ℝ), ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U) →
      PhysicalMeanDomain.SupportedOn c e U f → ∀ A : ℝ, 0 ≤ A →
      ∀ z : PressureStream.Lift S, z.2.1 ∈ U → z.1 ∈ Icc rlo rhi →
      (∀ j ≤ m, ∀ R ∈ Ioo c e, ∀ Y : Plane,
        ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y))‖ ≤ A) → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (physicalPast d c M ((0 : S), v) f) z‖ ≤ K * A ∧
        ‖iteratedFDeriv ℝ j (PressureStream.physicalTotal d c M ((0 : S), v) f) z‖ ≤ K * A := by
  obtain ⟨K, hK, hb⟩ := physicalIntegrals_finiteJets_fiber (S := S) hc hce hd rlo rhi m
  refine ⟨K, hK, ?_⟩
  intro U hU M v f hf hs A hA z hz hR hin j hj
  obtain ⟨χ, _, hχs, hχf, he⟩ := PhysicalMeanDomain.exists_fiber_localization hU hz hf
  have hχsup := PhysicalMeanDomain.localize_supported hχs hs
  have hbound := hb M v (PhysicalMeanDomain.localize χ f) hχf hχsup A hA z.2.1
    (fun k hk R hR Y ↦ by rw [he.jet_eq k R Y]; exact hin k hk R hR Y) z hR rfl j hj
  rw [((physicalPast_fiberLocal d c M v).germ he).jet_eq j z.1 z.2.2,
    ((physicalTotal_fiberLocal d c M v).germ he).jet_eq j z.1 z.2.2] at hbound
  exact hbound

omit [FiniteDimensional ℝ S] in
/-- The compact primitive of a smooth gauge-supported function is gauge supported. -/
theorem compactPrimitive_supportedGauge {a b d M : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) (ell : S → ℝ) (v : Plane) {U : Set S} (hU : IsOpen U)
    (hl : ∀ s ∈ U, 0 < ell s) {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U)) (hs : SupportedGauge a b ell U f) :
    SupportedGauge a b ell U (compactPrimitive d a b M ell v f) := by
  intro z hz hn
  let g := PhysicalMeanDomain.freezeSlow z.2.1 f
  have hg : ContDiff ℝ ∞ g := freezeSlow_contDiff hU hz hf
  have hgs : RadialAlias.RadiallySupported (ell z.2.1 * a) (ell z.2.1 * b) g :=
    fun p hp ↦ hs (p.1, (z.2.1, p.2.2)) hz hp
  have he := PhysicalMeanDomain.physicalCompact_fiberLocal d (ell z.2.1 * a) (ell z.2.1 * b)
    M v g f z.2.1 (fun _ _ ↦ rfl) z.1 z.2.2
  apply RadialPullback.physicalCompact_supported (mul_pos (hl _ hz) ha)
    (mul_lt_mul_of_pos_left hab (hl _ hz)) hd hg hgs M ((0 : S), v)
  change RadialPullback.physicalCompact d (ell z.2.1 * a) (ell z.2.1 * b) M
    ((0 : S), v) g z ≠ 0
  change RadialPullback.physicalCompact d (ell z.2.1 * a) (ell z.2.1 * b) M
    ((0 : S), v) f z ≠ 0 at hn
  exact fun hzero ↦ hn (he.symm.trans hzero)

end LocalQuantitative

section Chart

open TorusInverse MeanChartCompatibility

/-- The linear change from physical to chart slow coordinates at stage `n`, scaling `T` by
`Q_n⁻¹` and `Z` by `Q_n^(-D)`, in the order `(T, Z)` of the rank and domain constructions. -/
noncomputable def slowToChartTZ (h : ℝ) (n : ℕ) : Plane →L[ℝ] Plane :=
  (ChartScales.Q n ^ (-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ChartScales.Q n ^ (-CoordinateAlgebra.D h) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The linear map from physical to chart coordinates at stage `n` and index `i`. -/
noncomputable def physicalToChartTZ (h : ℝ) (n i : ℕ) :
    PressureStream.Lift Plane →L[ℝ] PressureStream.Lift Plane :=
  chartLinear (chartScale n) ((slowToChartTZ h n).prodMap (TemporalMeanUpdate.coverMap i))

end Chart

end NavierStokes.VariableGaugeMean
