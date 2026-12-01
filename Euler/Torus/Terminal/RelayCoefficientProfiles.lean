/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalRelayCoefficientProfiles.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.CoefficientTimeNorms
public import Euler.Torus.Terminal.HierarchyRelayAssembly
public import Euler.Torus.Terminal.WaveRelayTimeCoefficients
public import Euler.Torus.Terminal.WaveRelayTimeGeometry

/-!
# The coefficients of the divergence correction and of the relay term as profiles

The divergence correction and relay term have seven coefficient families in `G = (DₐX)⁻¹`,
`M = (∇U)∘X` and `κ`.
`TorusEuler.HierarchyTwistedProfile.WaveRelayTimeCoefficients.exists_of_parentMixedJetBounds`: the
seven exist as profiles with budget `Kinner n * A^6 + Kouter n * (‖ell⁻¹‖ * A^2)` if `G`, `M`,
`κ/freq`, `1/|κ/freq|²` satisfy `TerminalMixedJetBound 0 T q 16 D A C` and `ell * D^16 ≤ 1`. It asks
that `G`, `M`, `κ` have no phase, `κ/freq` no zero, `T ≤ 1` and `D, A ≥ 1`.
`Euler.Torus.Terminal.ScheduledRelayCoefficients` applies it to a scheduled step.

## Motivation

Lemma 5.5 of the paper bounds the divergence correction `C[V]` of an oscillatory profile and
the relay term `(∂ₜ + M) C[V] + 𝐝𝗉`, by (5.31) and (5.32). Section 2 of the auxiliary note on
terminal smoothness differentiates these expressions in time and uses that they contain only
coefficient multipliers, one label derivative, phase primitives and the fields. The library
writes them with seven families of coefficients, which are algebraic in the inverse Jacobian
`G = (DₐX)⁻¹` of the flow, the matrix `M = (∇U)∘X` and the normalized wave vector `κ/λ`. Do
these coefficients exist as profiles of the hierarchy, and how large are they in the norms with
time derivatives when `G`, `M`, `κ/λ` and `λ²/|κ|²` are bounded? This module answers both. It
serves the auxiliary theorem on terminal smoothness.

## The idea

A profile of the hierarchy that does not depend on the phase is, at phase zero, a field of
time and label that is periodic in the label. The seven coefficients are functions of the
values of `G`, `M` and `κ/λ`, so they are smooth fields of time and label, periodic in the
label, and each of them defines a profile without phase. For the size, the four coefficients
that act before the phase primitive are products of at most six factors among `M`, `κ/λ` and
`λ²/|κ|²`, and the three rows that act after the label derivative are products of at most two
factors among `G` and `M` and of the inverse of the label length `ℓ`. The product rule for
bounds with a fixed cost per label derivative therefore gives the sizes `A⁶` and `ℓ⁻¹ A²`, when
the inputs have the size `A`. If `ℓ` times the cost of one label derivative is at most one,
such pointwise bounds give the same sizes, up to constants, in the norms with time derivatives
at every order.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.WaveRelayTimeCoefficients.ofLabelRegularity`:
  the seven coefficient profiles made from `G`, `M` and `κ` when these do not depend on the
  phase and the seven coefficient fields are smooth on `[0, T] × ℝ³`.
* **definition** `TorusEuler.HierarchyTwistedProfile.WaveRelayTimeCoefficients.LabelRegularity`
  and `TorusEuler.HierarchyTwistedProfile.WaveRelayTimeCoefficients.LabelMixedJetBounds`: the
  seven coefficient fields are smooth on the slab; and they satisfy
  `TorusEuler.TerminalMixedJetBound` at the time order `q`, the four inner ones with the size
  `Ainner`, the three rows with the size `Aouter`.
* **family**
  `TorusEuler.HierarchyTwistedProfile.WaveRelayTimeCoefficients.budget_of_labelMixedJetBounds`:
  for coefficient profiles on `[0, T]`, `0 < T ≤ 1`, whose fields satisfy `LabelMixedJetBounds`
  with `ell * D ^ p ≤ 1`: the norms `timeJetSeminorm hT q` of the four inner coefficients at the
  order `n + 1` and of the three rows at the order `n` are at most a constant times `Ainner`
  plus a constant times `Aouter`.
* **family**
  `TorusEuler.HierarchyTwistedProfile.WaveRelayTimeCoefficients.exists_of_parentMixedJetBounds`:
  for constants `C` and a time order `q` there are constants `Kinner n`, `Kouter n` such that for
  all profiles `G`, `M`, `κ` without phase on `[0, T]`, `T ≤ 1`, with `κ/freq` without zeros, and
  all `D ≥ 1`, `A ≥ 1`, `ell ≥ 0` with `ell * D ^ 16 ≤ 1`: if `G`, `M`, `κ/freq` and
  `1 / |κ/freq|²` satisfy `TerminalMixedJetBound 0 T q 16 D A C`, then the coefficient profiles
  exist and their norms are at most `Kinner n * A ^ 6 + Kouter n * (‖ell⁻¹‖ * A ^ 2)`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.spatiallyPeriodic_phaseZero_of_phaseIndependent`:
  a profile that does not depend on the phase is periodic in the label at phase zero, at every
  time of `[0, T]`.

## Relations

The structure of the seven coefficients and the budget are
`TorusEuler.HierarchyTwistedProfile.WaveRelayTimeCoefficients` and
`TorusEuler.HierarchyTwistedProfile.WaveRelayTimeCoefficientBudget`
(`Euler.Torus.Terminal.HierarchyRelayAssembly`). The pointwise bounds are
`TorusEuler.exists_terminalWaveRelayPotentialJetBounds` for the four inner coefficients and
`TorusEuler.exists_terminalWaveRelayGeometricJetBounds` for the rows, and the passage to the
norms is
`TorusEuler.HierarchyTwistedProfile.unweighted_timeJetSeminorm_le_of_labelMixedJetBound`
(`Euler.Torus.Terminal.CoefficientTimeNorms`). A field of time and label becomes a profile by
`TorusEuler.HierarchyTwistedProfile.ofLabelField` (`Euler.Torus.Hierarchy.ParentGeometry`).
Later use: `TorusEuler.ScheduledEulerConstruction.exists_scheduledWaveRelayTimeCoefficients` is
`exists_of_parentMixedJetBounds` for the parent of a scheduled step, with `A` a power of the
parent frequency.

## What stays open

The bounds for `G`, `M`, `κ/λ` and `λ²/|κ|²` are hypotheses; for a scheduled step they are
`TorusEuler.ScheduledEulerConstruction.ScheduledParentCoefficientTimeBounds`. That the
expressions built from these coefficients are the divergence correction and the relay term of
the paper, and their bounds, are proved in `Euler.Torus.Terminal.HierarchyRelayReadout`. The
constants `Kinner` and `Kouter` exist and are not computed.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)
local notation "slab" => Set.prod (Icc (0 : ℝ) T) (univ : Set Vec3)

section LabelSlices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Phase independence and lattice twisting imply ordinary periodicity of
the phase-zero coefficient on each slab time: if a profile `f` of the hierarchy does not depend
on the phase, then for every time `t ∈ [0, T]` the field `a ↦ f(t, a, 0)` is periodic in the
label. `WaveRelayTimeCoefficients.ofLabelRegularity` needs this to turn functions of `G`, `M` and
`κ` into profiles. The proof combines the invariance of a profile under a lattice translation of
the label together with the matching shift of the phase, and the independence of the phase. -/
theorem spatiallyPeriodic_phaseZero_of_phaseIndependent
    (f : HierarchyTwistedProfile T k E) (hf : HierarchyPeriodicProfile.PhaseIndependent f.val.val)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    SpatiallyPeriodic (fun a => f.val.val.val (t,a,0)) := by
  intro n a
  have h₁ := hf (t, a + latticeVector n, (0 : ℝ)) ⟨ht, mem_univ _⟩
    ((0 : ℝ) + @inner ℝ Vec3 _ k (latticeVector n))
  exact h₁.symm.trans (twistedSlice f t a 0 n)

/-- A twisted label coefficient with no phase dependence is smooth on the
closed slab of times and labels. -/
private theorem contDiffOn_phaseZero (f : HierarchyTwistedProfile T k E) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => f.val.val.val (z.1,z.2,0))
      (Icc 0 T ×ˢ (univ : Set Vec3)) :=
  (HierarchySmoothProfile.smooth f.val.val).comp
    (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
    (fun _ hz => ⟨hz.1, mem_univ _⟩)

end LabelSlices

namespace WaveRelayTimeCoefficients

/-- Evaluate a twisted coefficient at independent phase zero. -/
abbrev labelSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : HierarchyTwistedProfile T k E) : ℝ → Vec3 → E :=
  fun t a => f.val.val.val (t,a,0)

/-- The coefficient of the potential `Q[V]` as a field of time and label: the formula
`hierarchyRelayPotentialCoefficient` at the normalized wave vector `κ / freq` at phase zero. -/
abbrev potentialLabel (κ : VP) (freq : ℝ) : ℝ → Vec3 → Vec3 →L[ℝ] Vec3 :=
  fun t a => hierarchyRelayPotentialCoefficient (freq⁻¹ • labelSlice κ t a)

/-- The coefficient of the profile in the time derivative of the potential, equation (5.33) of
the paper, as a field of time and label: the formula `hierarchyRelayTimeAmplitudeCoefficient` at
`M` and at `κ / freq`, at phase zero. -/
abbrev potentialTimeLabel (M : MP) (κ : VP) (freq : ℝ) : ℝ → Vec3 → Vec3 →L[ℝ] Vec3 :=
  fun t a => hierarchyRelayTimeAmplitudeCoefficient (labelSlice M t a) (freq⁻¹ • labelSlice κ t a)

/-- The coefficient of the profile in the phase derivative of the pressure, equation (5.16) of
the paper, as a field of time and label: the formula
`hierarchyRelayPressureAmplitudeCoefficient` at `M` and at `κ / freq`, at phase zero. -/
abbrev pressureAmplitudeLabel (M : MP) (κ : VP) (freq : ℝ) : ℝ → Vec3 → Vec3 →L[ℝ] ℝ :=
  fun t a => hierarchyRelayPressureAmplitudeCoefficient (labelSlice M t a) (freq⁻¹ • labelSlice κ t a)

/-- The coefficient of the source in the phase derivative of the pressure, equation (5.16) of
the paper, as a field of time and label: the formula `hierarchyRelayPressureSourceCoefficient`
at `κ / freq`, at phase zero. -/
abbrev pressureSourceLabel (κ : VP) (freq : ℝ) : ℝ → Vec3 → Vec3 →L[ℝ] ℝ :=
  fun t a => hierarchyRelayPressureSourceCoefficient (freq⁻¹ • labelSlice κ t a)

/-- The row of the curl in the coordinates of the flow, for the label coordinate `i`, as a field
of time and label: the formula `hierarchyRelayCurlRow` with the label length `ell`, at `G` at
phase zero. -/
abbrev curlLabel (G : MP) (ell : ℝ) (i : Fin 3) : ℝ → Vec3 → Vec3 →L[ℝ] Vec3 :=
  fun t a => hierarchyRelayCurlRow ell (labelSlice G t a) i

/-- The row of the two terms of the relay term that contain `M`, for the label coordinate `i`,
as a field of time and label: the formula `hierarchyRelayMaterialRow` with the label length
`ell`, at `G` and `M` at phase zero. -/
abbrev materialLabel (G M : MP) (ell : ℝ) (i : Fin 3) : ℝ → Vec3 → Vec3 →L[ℝ] Vec3 :=
  fun t a => hierarchyRelayMaterialRow ell (labelSlice G t a) (labelSlice M t a) i

/-- The row of the gradient of the pressure, for the label coordinate `i`, as a field of time
and label: the formula `hierarchyRelayPressureRow` with the label length `ell`, at `G` at phase
zero. -/
abbrev gradientLabel (G : MP) (ell : ℝ) (i : Fin 3) : ℝ → Vec3 → ℝ →L[ℝ] Vec3 :=
  fun t a => hierarchyRelayPressureRow ell (labelSlice G t a) i

/-- Joint time and label smoothness of the same coefficient formulas used
in the normalized primitive and relay: each of the seven coefficient fields `potentialLabel`,
`potentialTimeLabel`, `pressureAmplitudeLabel`, `pressureSourceLabel`, `curlLabel`,
`materialLabel` and `gradientLabel` is smooth on `[0, T] × ℝ³`. It is the hypothesis under which
`ofLabelRegularity` makes profiles of them. -/
structure LabelRegularity (G M : MP) (κ : VP) (ell freq : ℝ) : Prop where
  potential : ContDiffOn ℝ ∞ (Function.uncurry (potentialLabel κ freq)) slab
  potentialTime : ContDiffOn ℝ ∞ (Function.uncurry (potentialTimeLabel M κ freq)) slab
  pressureAmplitude : ContDiffOn ℝ ∞ (Function.uncurry (pressureAmplitudeLabel M κ freq)) slab
  pressureSource : ContDiffOn ℝ ∞ (Function.uncurry (pressureSourceLabel κ freq)) slab
  curl : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (curlLabel G ell i)) slab
  material : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (materialLabel G M ell i)) slab
  gradient : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (gradientLabel G ell i)) slab

/-- Separate amplitudes for coefficients inside and outside the phase
primitive. The outer amplitudes include the inverse label radius. In detail: on `[0, T]` and
through the time order `q`, the four coefficient fields that act before the phase primitive
satisfy `TerminalMixedJetBound` with the scale `D`, the slope `p`, the size `Ainner` and the
constants `Cinner`, and the three rows that act after the label derivative satisfy it with the
size `Aouter` and the constants `Couter`. `budget_of_labelMixedJetBounds` turns these pointwise
bounds into bounds for the norms of the coefficient profiles. -/
structure LabelMixedJetBounds (G M : MP) (κ : VP) (ell freq D Ainner Aouter : ℝ)
    (q p : ℕ) (Cinner Couter : ℕ → ℝ) : Prop where
  potential : TerminalMixedJetBound 0 T q p D Ainner Cinner (potentialLabel κ freq)
  potentialTime : TerminalMixedJetBound 0 T q p D Ainner Cinner (potentialTimeLabel M κ freq)
  pressureAmplitude : TerminalMixedJetBound 0 T q p D Ainner Cinner (pressureAmplitudeLabel M κ freq)
  pressureSource : TerminalMixedJetBound 0 T q p D Ainner Cinner (pressureSourceLabel κ freq)
  curl : ∀ i, TerminalMixedJetBound 0 T q p D Aouter Couter (curlLabel G ell i)
  material : ∀ i, TerminalMixedJetBound 0 T q p D Aouter Couter (materialLabel G M ell i)
  gradient : ∀ i, TerminalMixedJetBound 0 T q p D Aouter Couter (gradientLabel G ell i)

/-- Bundle the smooth periodic coefficient formulas into the twisted profile
space, retaining their exact values on the slab. In detail: if the profiles `G`, `M` and `κ` do
not depend on the phase and the seven coefficient fields are smooth on `[0, T] × ℝ³`
(`LabelRegularity`), this is the term of `WaveRelayTimeCoefficients G M κ ell freq` whose seven
profiles have the values of these fields at every time of `[0, T]`, every label and every
phase. The time estimates for the divergence correction and for the relay term are stated for
such a term. The fields are periodic in the label by
`spatiallyPeriodic_phaseZero_of_phaseIndependent`, so `ofLabelField` applies to each. -/
def ofLabelRegularity {G M : MP} {κ : VP} {ell freq : ℝ}
    (hG : HierarchyPeriodicProfile.PhaseIndependent G.val.val)
    (hM : HierarchyPeriodicProfile.PhaseIndependent M.val.val)
    (hκ : HierarchyPeriodicProfile.PhaseIndependent κ.val.val)
    (hr : LabelRegularity G M κ ell freq) : WaveRelayTimeCoefficients G M κ ell freq := by
  have hGp (t : ℝ) (ht : t ∈ Icc 0 T) := spatiallyPeriodic_phaseZero_of_phaseIndependent G hG ht
  have hMp (t : ℝ) (ht : t ∈ Icc 0 T) := spatiallyPeriodic_phaseZero_of_phaseIndependent M hM ht
  have hκp (t : ℝ) (ht : t ∈ Icc 0 T) := spatiallyPeriodic_phaseZero_of_phaseIndependent κ hκ ht
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : SpatiallyPeriodic (potentialLabel κ freq t) := by
    intro n a
    exact congrArg (fun v => hierarchyRelayPotentialCoefficient (freq⁻¹ • v)) (hκp t ht n a)
  have ht' (t : ℝ) (ht : t ∈ Icc 0 T) : SpatiallyPeriodic (potentialTimeLabel M κ freq t) := by
    intro n a
    exact congrArg₂ (fun m v => hierarchyRelayTimeAmplitudeCoefficient m (freq⁻¹ • v))
      (hMp t ht n a) (hκp t ht n a)
  have hpa (t : ℝ) (ht : t ∈ Icc 0 T) : SpatiallyPeriodic (pressureAmplitudeLabel M κ freq t) := by
    intro n a
    exact congrArg₂ (fun m v => hierarchyRelayPressureAmplitudeCoefficient m (freq⁻¹ • v))
      (hMp t ht n a) (hκp t ht n a)
  have hps (t : ℝ) (ht : t ∈ Icc 0 T) : SpatiallyPeriodic (pressureSourceLabel κ freq t) := by
    intro n a
    exact congrArg (fun v => hierarchyRelayPressureSourceCoefficient (freq⁻¹ • v)) (hκp t ht n a)
  have hc (i : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 T) : SpatiallyPeriodic (curlLabel G ell i t) := by
    intro n a
    exact congrArg (fun g => hierarchyRelayCurlRow ell g i) (hGp t ht n a)
  have hm (i : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 T) : SpatiallyPeriodic (materialLabel G M ell i t) := by
    intro n a
    exact congrArg₂ (fun g m => hierarchyRelayMaterialRow ell g m i) (hGp t ht n a) (hMp t ht n a)
  have hg (i : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 T) : SpatiallyPeriodic (gradientLabel G ell i t) := by
    intro n a
    exact congrArg (fun g => hierarchyRelayPressureRow ell g i) (hGp t ht n a)
  exact
    { potential := ofLabelField k _ hr.potential hp
      potentialTime := ofLabelField k _ hr.potentialTime ht'
      pressureAmplitude := ofLabelField k _ hr.pressureAmplitude hpa
      pressureSource := ofLabelField k _ hr.pressureSource hps
      curl := fun i => ofLabelField k _ (hr.curl i) (hc i)
      material := fun i => ofLabelField k _ (hr.material i) (hm i)
      gradient := fun i => ofLabelField k _ (hr.gradient i) (hg i)
      potential_eq := fun _ ht _ _ => ofLabelField_eval k _ _ _ ⟨ht, mem_univ _⟩
      potentialTime_eq := fun _ ht _ _ => ofLabelField_eval k _ _ _ ⟨ht, mem_univ _⟩
      pressureAmplitude_eq := fun _ ht _ _ => ofLabelField_eval k _ _ _ ⟨ht, mem_univ _⟩
      pressureSource_eq := fun _ ht _ _ => ofLabelField_eval k _ _ _ ⟨ht, mem_univ _⟩
      curl_eq := fun _ _ ht _ _ => ofLabelField_eval k _ _ _ ⟨ht, mem_univ _⟩
      material_eq := fun _ _ ht _ _ => ofLabelField_eval k _ _ _ ⟨ht, mem_univ _⟩
      gradient_eq := fun _ _ ht _ _ => ofLabelField_eval k _ _ _ ⟨ht, mem_univ _⟩ }

/-- Turn the raw mixed jet bounds into the coefficient budget used by
the factorial completion and relay estimates. In detail: let `R` be the seven coefficient
profiles over `G`, `M`, `κ` on `[0, T]` with `0 < T ≤ 1`, let `ell ≥ 0`, `D ≥ 0` and
`ell * D ^ p ≤ 1`, and let the coefficient fields satisfy `LabelMixedJetBounds` through the time
order `q` with nonnegative sizes `Ainner`, `Aouter` and constants `Cinner`, `Couter`. Then for
every `n` the budget `WaveRelayTimeCoefficientBudget R hT h q n` holds with the constant
`terminalLabelTimeSeminormCost Cinner q (n + 1) * Ainner` plus
`terminalLabelTimeSeminormCost Couter q n * Aouter`: this number bounds the unweighted norm
`timeJetSeminorm hT q` of the four inner coefficients at the order `n + 1` and of the three rows
at the order `n`. `exists_of_parentMixedJetBounds` uses it. The proof applies
`unweighted_timeJetSeminorm_le_of_labelMixedJetBound` to each of the seven profiles. -/
theorem budget_of_labelMixedJetBounds {G M : MP} {κ : VP} {ell freq h D Ainner Aouter : ℝ}
    {q p : ℕ} {Cinner Couter : ℕ → ℝ}
    (R : WaveRelayTimeCoefficients G M κ ell freq)
    (hT : 0 < T) (hT₁ : T ≤ 1) (hEll : 0 ≤ ell) (hD : 0 ≤ D)
    (hInner : 0 ≤ Ainner) (hOuter : 0 ≤ Aouter) (hScale : ell * D ^ p ≤ 1)
    (hCinner : ∀ j, 0 ≤ Cinner j) (hCouter : ∀ j, 0 ≤ Couter j)
    (hb : LabelMixedJetBounds G M κ ell freq D Ainner Aouter q p Cinner Couter) (n : ℕ) :
    WaveRelayTimeCoefficientBudget R hT h q n
      (terminalLabelTimeSeminormCost Cinner q (n + 1) * Ainner +
        terminalLabelTimeSeminormCost Couter q n * Aouter) := by
  have hi : 0 ≤ terminalLabelTimeSeminormCost Cinner q (n + 1) * Ainner :=
    mul_nonneg (terminalLabelTimeSeminormCost_nonneg hCinner q _) hInner
  have ho : 0 ≤ terminalLabelTimeSeminormCost Couter q n * Aouter :=
    mul_nonneg (terminalLabelTimeSeminormCost_nonneg hCouter q _) hOuter
  have inner {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : HierarchyTwistedProfile T k E) (c : ℝ → Vec3 → E)
      (hv : ∀ t ∈ Icc 0 T, ∀ a s, f.val.val.val (t,a,s) = c t a)
      (hcb : TerminalMixedJetBound 0 T q p D Ainner Cinner c) :=
    (unweighted_timeJetSeminorm_le_of_labelMixedJetBound (h := h) hT hT₁ hEll hD hInner hScale
      f (fun x hx => hv x.1 hx.1 x.2.1 x.2.2) hcb hCinner (n + 1)).trans
      (le_add_of_nonneg_right ho)
  have outer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : HierarchyTwistedProfile T k E) (c : ℝ → Vec3 → E)
      (hv : ∀ t ∈ Icc 0 T, ∀ a s, f.val.val.val (t,a,s) = c t a)
      (hcb : TerminalMixedJetBound 0 T q p D Aouter Couter c) :=
    (unweighted_timeJetSeminorm_le_of_labelMixedJetBound (h := h) hT hT₁ hEll hD hOuter hScale
      f (fun x hx => hv x.1 hx.1 x.2.1 x.2.2) hcb hCouter n).trans
      (le_add_of_nonneg_left hi)
  exact ⟨inner _ _ R.potential_eq hb.potential,
    inner _ _ R.potentialTime_eq hb.potentialTime,
    inner _ _ R.pressureAmplitude_eq hb.pressureAmplitude,
    inner _ _ R.pressureSource_eq hb.pressureSource,
    fun i => outer _ _ (R.curl_eq i) (hb.curl i),
    fun i => outer _ _ (R.material_eq i) (hb.material i),
    fun i => outer _ _ (R.gradient_eq i) (hb.gradient i)⟩

set_option maxHeartbeats 900000 in
/-- The parent strain, coframe, normalized covector and reciprocal determine
the seven normalized relay profiles and their factorial jet budgets. The
constant arrays are chosen before the parent data. In detail: for nonnegative constants `C` and
a time order `q` there are nonnegative constants `Kinner n` and `Kouter n` such that the
following holds for all profiles `G`, `M`, `κ` on `[0, T]`, `0 < T ≤ 1`, that do not depend on
the phase, and all `D ≥ 1`, `A ≥ 1`, `ell ≥ 0` with `ell * D ^ 16 ≤ 1`. Assume that `κ / freq` has
no zero at phase zero, and that the fields at phase zero of `G`, of `M`, of `κ / freq` and of
`1 / |κ / freq|²` satisfy `TerminalMixedJetBound 0 T q 16 D A C`. Then there is a term `R` of
`WaveRelayTimeCoefficients G M κ ell freq` such that for every `n` the budget
`WaveRelayTimeCoefficientBudget R hT h q n` holds with the constant
`Kinner n * A ^ 6 + Kouter n * (‖ell⁻¹‖ * A ^ 2)`.

So the coefficients of the divergence correction and of the relay term of Lemma 5.5 of the
paper exist as profiles and are bounded in the norms with time derivatives by a polynomial in
the size `A` of the coefficients of the parent.
`ScheduledEulerConstruction.exists_scheduledWaveRelayTimeCoefficients` applies this to a
scheduled step. The proof takes the pointwise bounds from
`exists_terminalWaveRelayPotentialJetBounds` and `exists_terminalWaveRelayGeometricJetBounds`,
makes the profiles with `ofLabelRegularity`, and concludes with
`budget_of_labelMixedJetBounds`. -/
theorem exists_of_parentMixedJetBounds (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j) (q : ℕ) :
    ∃ Kinner Kouter : ℕ → ℝ, (∀ n, 0 ≤ Kinner n) ∧ (∀ n, 0 ≤ Kouter n) ∧
      ∀ {T : ℝ} {k : Vec3} {G M : HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)}
        {κ : HierarchyTwistedProfile T k Vec3} {ell h freq D A : ℝ},
      ∀ hT : 0 < T, T ≤ 1 → 1 ≤ D → 1 ≤ A → 0 ≤ ell → ell * D ^ (16 : ℕ) ≤ 1 →
      HierarchyPeriodicProfile.PhaseIndependent G.val.val →
      HierarchyPeriodicProfile.PhaseIndependent M.val.val →
      HierarchyPeriodicProfile.PhaseIndependent κ.val.val →
      (∀ t ∈ Icc 0 T, ∀ a, freq⁻¹ • labelSlice κ t a ≠ 0) →
      TerminalMixedJetBound 0 T q 16 D A C (labelSlice G) →
      TerminalMixedJetBound 0 T q 16 D A C (labelSlice M) →
      TerminalMixedJetBound 0 T q 16 D A C (fun t a => freq⁻¹ • labelSlice κ t a) →
      TerminalMixedJetBound 0 T q 16 D A C (fun t a => (‖freq⁻¹ • labelSlice κ t a‖ ^ 2)⁻¹) →
      ∃ R : WaveRelayTimeCoefficients G M κ ell freq, ∀ n,
        WaveRelayTimeCoefficientBudget R hT h q n (Kinner n * A ^ 6 + Kouter n * (‖ell⁻¹‖ * A ^ 2)) := by
  obtain ⟨Ki, hKi, hInner⟩ := exists_terminalWaveRelayPotentialJetBounds C hC q
  obtain ⟨Ko, hKo, hOuter⟩ := exists_terminalWaveRelayGeometricJetBounds C hC q
  let Kinner (n : ℕ) := terminalLabelTimeSeminormCost Ki q (n + 1)
  let Kouter (n : ℕ) := terminalLabelTimeSeminormCost Ko q n
  refine ⟨Kinner, Kouter, fun n => terminalLabelTimeSeminormCost_nonneg hKi q (n + 1),
    fun n => terminalLabelTimeSeminormCost_nonneg hKo q n, ?_⟩
  intro T k G M κ ell h freq D A hT hT₁ hD hA hEll hScale hG hM hκ hκnz hGb hMb hκb hInv
  have hGreg : ContDiffOn ℝ ∞ (Function.uncurry (labelSlice G)) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    contDiffOn_phaseZero G
  have hMreg : ContDiffOn ℝ ∞ (Function.uncurry (labelSlice M)) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    contDiffOn_phaseZero M
  have hκreg : ContDiffOn ℝ ∞ (Function.uncurry (fun t a => freq⁻¹ • labelSlice κ t a))
      (Icc 0 T ×ˢ (univ : Set Vec3)) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => freq⁻¹ • κ.val.val.val (z.1,z.2,0)) _
    exact (contDiffOn_phaseZero κ).const_smul freq⁻¹
  obtain ⟨⟨hps, hpb⟩, ⟨hts, htb⟩, ⟨hpas, hpab⟩, ⟨hpss, hpsb⟩⟩ :=
    hInner hT hD hA hMreg hκreg hκnz hMb hκb hInv
  obtain ⟨hcs, hms, hgs⟩ := terminal_waveRelayGeometry_contDiffOn (ell := ell) hGreg hMreg
  obtain ⟨hcb, hmb, hgb⟩ := hOuter (ell := ell) hT hD hA hGreg hMreg hGb hMb
  let hr : LabelRegularity G M κ ell freq := ⟨hps, hts, hpas, hpss, hcs, hms, hgs⟩
  let hb : LabelMixedJetBounds G M κ ell freq D (A ^ 6) (‖ell⁻¹‖ * A ^ 2) q 16 Ki Ko :=
    ⟨hpb, htb, hpab, hpsb, hcb, hmb, hgb⟩
  let R := ofLabelRegularity hG hM hκ hr
  exact ⟨R, fun n => budget_of_labelMixedJetBounds R hT hT₁ hEll (zero_le_one.trans hD)
    (pow_nonneg (zero_le_one.trans hA) _) (mul_nonneg (norm_nonneg _) (sq_nonneg _))
    hScale hKi hKo hb n⟩

end WaveRelayTimeCoefficients

end

end TorusEuler.HierarchyTwistedProfile
