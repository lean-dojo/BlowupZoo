/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.ResidualOscillation

/-!
# The switch-on coefficient at good points

## Motivation

Questions `force` and `truncation` (Hou's second and fourth questions; thought experiments
`no-force` and `truncate-cycles`): is the curl of the force that is left after finitely many
correction cycles different from zero near the singular point? The lower bound that answers it,
`NavierStokes.ForceCurl.exists_goodPoint_curl_oscillation_ge`, comes from the part of the force
that switches on one pulse. This module proves the three facts about the coefficient of that
part which the lower bound needs. It is a module of lemmas for `NavierStokes.ForceCurl.Chart`.

## The idea

A pulse is switched on by a cutoff in time. The cutoff leaves an error in the equation of the
pulse, and the state of stage zero stores this error for every label. On the lifted chart of a
band the error is a slowly varying coefficient times the fast wave of the pulse. The
coefficient is the derivative of the cutoff along the fast direction times the amplitude of the
pulse. Three facts are read off this form. The amplitude is tangent to the level sets of the
phase, so the coefficient is orthogonal to the phase normal, at every point of positive time.
Near a chart point whose copy lies in the core of the clock window, the coefficient is a copy
of one function of the native coordinates at the scale of the band, so it and its first
derivative are bounded by majorants of order `1/2` that carry the envelope of the label. At the
good points the phase normal is bounded below by one positive constant of the geometry.

In Lean the coefficient is `SelectedInitialExcluded.chartGaussian`, here `switchOn`.

## Main results

* **definition** `NavierStokes.ForceCurl.switchOn`: `switchOn l n` is the switch-on coefficient
  of label `l` in band `n` on the lifted chart.
* **construction** `NavierStokes.ForceCurl.exists_norm_switchOn_le`,
  `NavierStokes.ForceCurl.exists_fderiv_switchOn_le`: there are `C ≥ 0` and `k` such that, in
  every band `n`, for every label that is active in band `n`, every chart point `p` of the
  strip whose copy lies in the core of the clock window and every angle, the coefficient and
  its first derivative have norm at most `C εₙ^(1/2) growthₙ(p)ᵏ √(ζ p)` times the envelope of
  the label: a majorant of order `1/2`.
* **construction** `NavierStokes.ForceCurl.normalDot_switchOn_of_pos`,
  `NavierStokes.ForceCurl.normalDot_switchOn`: the coefficient is orthogonal to the phase
  normal at every point of positive time, and in particular at good points.
* **construction** `NavierStokes.ForceCurl.exists_fullNormal_ge`: at the good points of
  `NavierStokes.ResidualOscillation` (with any constant `M > 0`), at every angle, the norm of
  the phase normal is at least the positive constant `SelectedPrimaryBounds.normalFloor B N0`.

## Relations

* Used here: the good points and the Gaussian coefficient of
  `NavierStokes.ResidualOscillation` (`NavierStokes.ResidualOscillation.GoodPoint`;
  `NavierStokes.ResidualOscillation.gaussianCoefficient` is `switchOn` at angle zero), and the
  bounds for the primary pieces of the construction
  (`NavierStokes.SelectedPrimaryBounds.copied_uniformLocalJets`,
  `NavierStokes.SelectedPrimaryBounds.chart_normal_range`).
* `normalDot_switchOn` is the case of `normalDot_switchOn_of_pos` at a good point.
  `exists_norm_switchOn_le` and `exists_fderiv_switchOn_le` are the two halves of one private
  statement, so they hold with the same constants.
* Used later, in `NavierStokes.ForceCurl.Chart`: `NavierStokes.ForceCurl.exists_slowCurl_le`
  uses the two bounds, `NavierStokes.ForceCurl.exists_mainCoefficient_ge` the orthogonality,
  and `NavierStokes.ForceCurl.exists_goodPoint_curl_oscillation_ge` the lower bound for the
  phase normal. No theorem of this module carries the tag `answers`; the theorems that use it
  do.

## What stays open

The constants of the majorants and the constant of the phase normal exist and are not
computed. The two bounds hold where the copy of the chart point lies in the core of the clock
window; outside it nothing is proved here. The module has no lower bound for the coefficient:
that is `NavierStokes.ResidualOscillation.norm_gaussianCoefficient_ge`, which
`NavierStokes.ForceCurl.Chart` uses.

## Implementation notes

Supporting lemmas: `switchOn_zero` (at angle zero the coefficient is
`ResidualOscillation.gaussianCoefficient`), `switchOn_angle` (it does not depend on the angle)
and `switchOn_contDiffAt` (it is smooth at the points of the strip).
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.ForceCurl

open Set Filter CorrectionState CorrectionStep CorrectionInitialization
open ResidualOscillation (GoodPoint gaussianCoefficient nativeCopy)
open scoped Topology ContDiff

open NavierStokes.SelectedPrimaryCoherence (piece_tangent)
open NavierStokes.SelectedInitialExcluded (chartGaussian_germ)

variable {B N0 : ℕ}

/-- The switch-on coefficient of label `l` in band `n` on the lifted chart: the excluded slot
error `(D_fast ψ) a` of the cutoff `ψ` and the uncut amplitude `a` of the primary piece of the
label, with zero source. The stage-zero Gaussian error of the label is the real part of the
vector mode of this coefficient (`SelectedInitialization.gaussianBlock_represents`). -/
abbrev switchOn (l : Index B N0) (n : ℕ) : Point × ℝ → HarmonicCalculus.ComplexVector :=
  SelectedInitialExcluded.chartGaussian (l.2, l.1) n

/-- At angle zero the switch-on coefficient is the Gaussian coefficient of
`ResidualOscillation`. -/
theorem switchOn_zero (l : Index B N0) (n : ℕ) (p : Point) :
    switchOn l n (p, 0) = gaussianCoefficient l n p :=
  rfl

/-- The switch-on coefficient does not depend on the angle. -/
theorem switchOn_angle (l : Index B N0) (n : ℕ) (p : Point) (θ : ℝ) :
    switchOn l n (p, θ) = switchOn l n (p, 0) := by
  have hψ (x : Point × ℝ) : SelectedPrimary.chartCutoff l.2 l.1 n (x + (0, θ)) =
      SelectedPrimary.chartCutoff l.2 l.1 n x := by
    simp only [SelectedPrimary.chartCutoff, Prod.fst_add, add_zero]
  have hD := SelectedPrimaryCoherence.along_translate ((0 : Point), θ) hψ
    (V := (PrimaryResidualClass.directions (SelectedPrimary.commonContext B)).fastField n)
    (fun _ ↦ rfl) (p, 0)
  rw [Prod.mk_add_mk, add_zero, zero_add] at hD
  simp only [switchOn, SelectedInitialExcluded.chartGaussian, LinearWaveBounds.excludedSlotError,
    Pi.zero_apply, smul_zero, add_zero]
  exact congrArg (fun c : ℝ ↦ c • (SelectedPrimary.chartCoefficients l.2 l.1).amplitude n (p, 0)) hD

/-- The switch-on coefficient is smooth at every point of the lifted strip. -/
theorem switchOn_contDiffAt (l : Index B N0) (n : ℕ) {p : Point}
    (hp : p ∈ SelectedInitialization.geometry.strip.domain) (θ : ℝ) :
    ContDiffAt ℝ ∞ (switchOn l n) (p, θ) := by
  have hm : MapsTo (SelectedPrimaryCoherence.absoluteChart n)
      SelectedPrimaryCoherence.positiveChart SelectedPrimaryCoherence.positiveAbsolute :=
    fun _ hx ↦ mul_pos (ChartScales.Q_pos n) hx
  have hs : ContDiffOn ℝ ∞ (switchOn l n) SelectedPrimaryCoherence.positiveChart :=
    (((SelectedPrimaryCoherence.absoluteGaussianCoefficient_smooth l.2 l.1).comp
      (SelectedPrimaryCoherence.absoluteChart n).contDiff.contDiffOn hm).const_smul
      (ChartScales.Q n ^ (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2))).congr
      (fun x _ ↦ SelectedPrimaryCoherence.gaussianCoefficient_representation
        SelectedPrimary.standardRegion l.2 l.1 n x)
  exact hs.contDiffAt (SelectedPrimaryCoherence.isOpen_positiveChart.mem_nhds
    (SelectedInitialization.strip_time p hp))

/-- A label that is active in band `n` is near band `n`: `n ≥ 1`, and the band of the label lies
in the common window of `n`. -/
private theorem near_of_active {n : ℕ} {l : Index B N0}
    (hl : l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n) :
    SelectedPrimaryBounds.Near (l.2, l.1) n := by
  have hm := ResidualOscillation.active_levels hl
  have h4 := SeedLowerBound.selected_four_le B N0 l.1
  refine ⟨?_, hm⟩
  rcases Finset.mem_insert.mp hm with h | h
  · omega
  · have h2 := (Finset.mem_Icc.mp h).2
    omega

/-- For a label `l` that is active in band `n`, the copy `κ` of a chart point `p` in the native
coordinates of `l` is the copy map of the signed label at the native point of `p`. -/
private theorem nativeCopy_eq {n : ℕ} {l : Index B N0}
    (hl : l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n)
    (κ : TorusInverse.Frequency) (p : Point) :
    nativeCopy l n κ p =
      SelectedPrimaryBounds.copyPoint (l.2, l.1) n κ (SelectedSignedGeometry.meanEquiv.symm p) :=
  SelectedPrimary.chart_nativePoint l.2 l.1 n
    (CommonWindow.index_le (ResidualOscillation.active_levels hl)) κ p

/-- Near a point `(p, θ)` of the lifted chart, for a label `l` that is active in band `n` and a
lattice copy `κ` for which the torus coordinates of the copy of `p` lie in the core of the clock
window, the switch-on coefficient is the native Gaussian error of the signed label, copied to
band `n` with the coefficient scale of order `2A + 1/2`, at the native point. -/
private theorem switchOn_germ {n : ℕ} {l : Index B N0}
    (hl : l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n)
    (κ : TorusInverse.Frequency) {p : Point}
    (hcore : (nativeCopy l n κ p).2 ∈ (SelectedPrimary.clockWindow l.1).core) (θ : ℝ) :
    switchOn l n =ᶠ[𝓝 (p, θ)] fun y ↦
      SelectedPrimaryBounds.copied (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2)
        SelectedInitialExcluded.nativeGaussian (l.2, l.1) n κ
        (SelectedPrimaryBounds.nativeOfFull y) := by
  filter_upwards [chartGaussian_germ (l.2, l.1) n κ (x := (p, θ)) hcore] with y hy
  refine hy.trans ?_
  have h1 : SelectedPrimaryDynamics.copyPoint l.2 l.1 n κ y =
      SelectedPrimaryBounds.copyPoint (l.2, l.1) n κ (SelectedPrimaryBounds.nativeOfFull y) :=
    nativeCopy_eq hl κ y.1
  rw [h1]
  exact (ite_eq_left (near_of_active hl)).symm

/-- If `f` agrees near `x` with `g ∘ L` for a continuous linear map `L` of norm at most one, and
`g` is differentiable at `L x`, then `‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ g (L x)‖`. -/
private theorem norm_fderiv_le_of_germ {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {g : F → G} {L : E →L[ℝ] F} {x : E} (hf : f =ᶠ[𝓝 x] fun y ↦ g (L y))
    (hg : DifferentiableAt ℝ g (L x)) (hL : ‖L‖ ≤ 1) :
    ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ g (L x)‖ := by
  have hcomp : fderiv ℝ (fun y ↦ g (L y)) x = (fderiv ℝ g (L x)).comp L :=
    (hg.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  rw [hf.fderiv_eq, hcomp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hL)

/-- **The switch-on coefficient and its first derivative carry the envelope, with the same
constants.** There are `C ≥ 0` and `k` such that, for every band `n`, every label `l` that is
active in band `n`, every chart point `p` of the strip and every lattice copy `κ` for which the
torus coordinates of the copy of `p` lie in the core of the clock window, and every angle `θ`,
the norm of the switch-on coefficient at `(p, θ)` and the norm of its Fréchet derivative at
`(p, θ)` are both at most `C εₙ^(1/2) growthₙ(p)ᵏ √(ζ p) P_l n p`, with `P_l` the envelope of
the label. -/
private theorem exists_jet_switchOn_le (B N0 : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (n : ℕ) (l : Index B N0),
      l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n →
      ∀ (p : Point) (κ : TorusInverse.Frequency),
      p ∈ SelectedInitialization.geometry.strip.domain →
      (nativeCopy l n κ p).2 ∈ (SelectedPrimary.clockWindow l.1).core → ∀ θ : ℝ,
      ‖switchOn l n (p, θ)‖ ≤
          WeightedClasses.majorant SelectedInitialization.geometry.strip
            (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
              SelectedInitialization.envelope l n p) (1 / 2) C k n p ∧
        ‖fderiv ℝ (switchOn l n) (p, θ)‖ ≤
          WeightedClasses.majorant SelectedInitialization.geometry.strip
            (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
              SelectedInitialization.envelope l n p) (1 / 2) C k n p := by
  have hj : PeriodizedWaveBounds.UniformLocalJets SelectedPrimaryBounds.nativeStrip
      (fun (l : SelectedPrimaryBounds.SignedLabel B N0) n x ↦
        Real.sqrt (SelectedPrimaryBounds.nativeStrip.zeta x) *
          SelectedPrimaryBounds.envelope l n x) (1 / 2)
      (fun l ↦ (SelectedPrimaryBounds.copyCells l).carrier)
      (SelectedPrimaryBounds.copied (2 * CoordinateAlgebra.A SelectedPrimary.h + 1 / 2)
        SelectedInitialExcluded.nativeGaussian) :=
    SelectedPrimaryBounds.copied_uniformLocalJets
      (SelectedPrimaryBounds.complex_velocity_native_jets.polynomial_smul
        (SelectedPrimaryBounds.gaussian_polynomial.directional (0, (0, 1))))
  obtain ⟨C, hC, k, hb⟩ := hj.bounds 1
  refine ⟨C, hC, k, fun n l hl p κ hp hcore θ ↦ ?_⟩
  have hcell : SelectedSignedGeometry.meanEquiv.symm p ∈
      (SelectedPrimaryBounds.copyCells (l.2, l.1)).carrier n κ := by
    have h := hcore
    rw [nativeCopy_eq hl κ p] at h
    exact h
  have hx : SelectedSignedGeometry.meanEquiv.symm p ∈
      SelectedPrimaryBounds.nativeStrip.domain := hp
  have hgerm := switchOn_germ hl κ hcore θ
  constructor
  · have h0 := hb (l.2, l.1) n κ _ hx hcell 0 zero_le_one
    rw [norm_iteratedFDeriv_zero] at h0
    exact (congrArg norm hgerm.self_of_nhds).le.trans h0
  · refine (norm_fderiv_le_of_germ hgerm
      ((hj.smooth (l.2, l.1) n κ _ hx hcell).differentiableAt (by simp))
      SelectedPrimaryBounds.nativeOfFull_norm).trans ?_
    rw [← norm_iteratedFDeriv_one]
    exact hb (l.2, l.1) n κ _ hx hcell 1 le_rfl

/-- **The switch-on coefficient carries the envelope.** There are `C ≥ 0` and `k` such that, for
every band `n`, every label `l` that is active in band `n`, every chart point `p` of the strip
and every lattice copy `κ` for which the torus coordinates of the copy of `p` lie in the core of
the clock window, and every angle `θ`, the switch-on coefficient at `(p, θ)` has norm at most
`C εₙ^(1/2) growthₙ(p)ᵏ √(ζ p) P_l n p`, with `P_l` the envelope of the label. These are the
hypotheses of `exists_fderiv_switchOn_le`.

Why it matters: with the bound for the derivative it controls the slow part of the curl of the
switch-on error, which the main term of the curl must absorb (`exists_slowCurl_le`).
Proof idea: near such a point the coefficient is the native Gaussian error of the label, copied
to the band (`chartGaussian_germ`), and these copies have uniform local jets with the
envelope. -/
theorem exists_norm_switchOn_le (B N0 : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (n : ℕ) (l : Index B N0),
      l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n →
      ∀ (p : Point) (κ : TorusInverse.Frequency),
      p ∈ SelectedInitialization.geometry.strip.domain →
      (nativeCopy l n κ p).2 ∈ (SelectedPrimary.clockWindow l.1).core → ∀ θ : ℝ,
      ‖switchOn l n (p, θ)‖ ≤
        WeightedClasses.majorant SelectedInitialization.geometry.strip
          (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
            SelectedInitialization.envelope l n p) (1 / 2) C k n p := by
  obtain ⟨C, hC, k, h⟩ := exists_jet_switchOn_le B N0
  exact ⟨C, hC, k, fun n l hl p κ hp hcore θ ↦ (h n l hl p κ hp hcore θ).1⟩

/-- **The first derivative of the switch-on coefficient carries the envelope.** There are
`C ≥ 0` and `k` such that, for every band `n`, every label `l` that is active in band `n`, every
chart point `p` of the strip and every lattice copy `κ` for which the torus coordinates of the
copy of `p` lie in the core of the clock window, and every angle `θ`, the Fréchet derivative of
the switch-on coefficient at `(p, θ)` has norm at most
`C εₙ^(1/2) growthₙ(p)ᵏ √(ζ p) P_l n p`, with `P_l` the envelope of the label.

Why it matters: the slow curl of the coefficient is made of its first derivatives along the
graph directions, so this bound makes it small beside the main term (`exists_slowCurl_le`).
Proof idea: the coefficient agrees near the point with a native function composed with a
linear map of norm at most one, and the first jets of that function carry the envelope. -/
theorem exists_fderiv_switchOn_le (B N0 : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (n : ℕ) (l : Index B N0),
      l ∈ (SelectedInitialization.initialCycleState B N0).coefficients.labels n →
      ∀ (p : Point) (κ : TorusInverse.Frequency),
      p ∈ SelectedInitialization.geometry.strip.domain →
      (nativeCopy l n κ p).2 ∈ (SelectedPrimary.clockWindow l.1).core → ∀ θ : ℝ,
      ‖fderiv ℝ (switchOn l n) (p, θ)‖ ≤
        WeightedClasses.majorant SelectedInitialization.geometry.strip
          (fun n p ↦ Real.sqrt (SelectedInitialization.geometry.strip.zeta p) *
            SelectedInitialization.envelope l n p) (1 / 2) C k n p := by
  obtain ⟨C, hC, k, h⟩ := exists_jet_switchOn_le B N0
  exact ⟨C, hC, k, fun n l hl p κ hp hcore θ ↦ (h n l hl p κ hp hcore θ).2⟩

/-- **The switch-on coefficient is orthogonal to the phase normal.** At every point `x` of the
lifted chart with positive time, the switch-on coefficient of a label is orthogonal to the normal
`SelectedInitialization.fullNormal l n x` of the phase of the label.

Why it matters: for a vector `E` orthogonal to the normal `nΦ`, one component of `nΦ × E` has
modulus at least `‖nΦ‖ ‖E 0‖ / 2` (`norm_mul_norm_le_normalCross`). This gives the main term of
the curl of the switch-on error.
Proof idea: the coefficient is a real multiple of the amplitude of the pulse. Where it is not
zero the cutoff is not zero, and there the amplitude is orthogonal to the phase normal
(`piece_tangent`). -/
theorem normalDot_switchOn_of_pos (l : Index B N0) (n : ℕ) {x : Point × ℝ}
    (hx : x ∈ SelectedPrimaryCoherence.positiveChart) :
    HarmonicCalculus.normalDot (SelectedInitialization.fullNormal l n x) (switchOn l n x) = 0 := by
  by_cases hz : switchOn l n x = 0
  · rw [hz]
    simp [HarmonicCalculus.normalDot]
  · have hcut : SelectedPrimary.chartCutoff l.2 l.1 n x •
        (SelectedPrimary.chartCoefficients l.2 l.1).amplitude n x ≠ 0 :=
      SelectedInitialExcluded.chartGaussian_cut_support (l.2, l.1) n hz
    have hψ : SelectedPrimary.chartCutoff l.2 l.1 n x ≠ 0 := fun h0 ↦ hcut (by rw [h0, zero_smul])
    have ht : HarmonicCalculus.normalDot (SelectedInitialization.fullNormal l n x)
        (SelectedPrimary.chartCutoff l.2 l.1 n x •
          (SelectedPrimary.chartCoefficients l.2 l.1).amplitude n x) = 0 :=
      piece_tangent SelectedPrimary.standardRegion l.2 l.1 n hx
    rw [LocalizedCurlRealization.normalDot_real_smul] at ht
    have ha := (mul_eq_zero.mp ht).resolve_left (Complex.ofReal_ne_zero.mpr hψ)
    have hs : switchOn l n x =
        (PrimaryResidualClass.directions (SelectedPrimary.commonContext B)).fastDerivative
            (SelectedPrimary.chartCutoff l.2 l.1) n x •
          (SelectedPrimary.chartCoefficients l.2 l.1).amplitude n x := by
      simp [switchOn, SelectedInitialExcluded.chartGaussian, LinearWaveBounds.excludedSlotError]
    rw [hs, LocalizedCurlRealization.normalDot_real_smul, ha, mul_zero]

/-- **The switch-on coefficient is orthogonal to the phase normal at good points.** At a good point
`p` and at every angle `θ`, the switch-on coefficient of the label is orthogonal to the normal
`SelectedInitialization.fullNormal l n (p, θ)` of the phase of the label. Of the good point only
its membership in the strip is used, and the positivity of the constant `M` is not used
(`normalDot_switchOn_of_pos`).

Why it matters: this is the form that `exists_mainCoefficient_ge` uses at a good point.
Proof idea: a chart point of the strip has positive time; then `normalDot_switchOn_of_pos`. -/
theorem normalDot_switchOn {M : ℝ} (_hM : 0 < M) {n : ℕ} {l : Index B N0} {p : Point}
    {κ : TorusInverse.Frequency} (hg : GoodPoint B N0 M n l p κ) (θ : ℝ) :
    HarmonicCalculus.normalDot (SelectedInitialization.fullNormal l n (p, θ))
      (switchOn l n (p, θ)) = 0 :=
  normalDot_switchOn_of_pos l n (SelectedInitialization.strip_time p hg.strip)

/-- **The phase normal is bounded below at good points.** There is `c > 0`, namely
`SelectedPrimaryBounds.normalFloor B N0`, such that at every good point `p` (with any constant
`M > 0`, in any band `n`, for any label `l` and lattice copy `κ`) and at every angle `θ`,
`c ≤ ‖SelectedInitialization.fullNormal l n (p, θ)‖`. Of the good point the proof uses that the
label is active, that `p` lies in the strip, and that the copy lies in the clock core and in the
chart carrier of the label.

Why it matters: the main term of the curl has the factor `|K| ‖nΦ‖`, with `K` the frequency of
the pulse. With this bound and `|K| εₙ^(1/2) ≥ 1` the factor is at least `c εₙ^(-1/2)`
(`exists_goodPoint_curl_oscillation_ge`).
Proof idea: a good point lies in a padded cell of its lattice copy, and on the padded cells
the norm of the chart normal lies in a fixed range
(`SelectedPrimaryBounds.chart_normal_range`). -/
theorem exists_fullNormal_ge (B N0 : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M : ℝ), 0 < M → ∀ (n : ℕ) (l : Index B N0) (p : Point)
      (κ : TorusInverse.Frequency), GoodPoint B N0 M n l p κ → ∀ θ : ℝ,
      c ≤ ‖SelectedInitialization.fullNormal l n (p, θ)‖ := by
  refine ⟨SelectedPrimaryBounds.normalFloor B N0, SelectedPrimaryBounds.normalFloor_pos B N0,
    fun M _ n l p κ hg θ ↦ ?_⟩
  have hpoint := nativeCopy_eq hg.active κ p
  have hc : ((p, θ) : Point × ℝ) ∈ SelectedPrimaryBounds.paddedCell n
      (((l.2, l.1), κ) : SelectedPrimaryBounds.CopyIndex B N0) := by
    refine ⟨near_of_active hg.active, ?_, ?_⟩
    · have h := hg.cell
      rw [hpoint] at h
      exact h
    · have h := hg.core
      rw [hpoint] at h
      exact h
  exact (SelectedPrimaryBounds.chart_normal_range
    (i := (((l.2, l.1), κ) : SelectedPrimaryBounds.CopyIndex B N0)) (x := (p, θ)) hg.strip hc).1

end NavierStokes.ForceCurl
