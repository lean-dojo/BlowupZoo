/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/WaveDivergence.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.WaveCurl
public import Euler.Torus.Flow.TransportedPhase
public import Euler.Torus.Phase.WaveCompletion
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# A localized wave on the torus: periodic extension from the label cell, and `div curl = 0`

Periodic extension from the label cell `[-1/2, 1/2)³` keeps a function as smooth as it was, if the
function vanishes near the boundary of the cell. The extension is `TorusEuler.periodizeCentered`,
and by `TorusEuler.contDiff_periodizeCentered` it is of class `C^m` if `f` is and `f` vanishes at
every point with a coordinate `|x_i| > 1/2 - δ`, for some `0 < δ ≤ 1/2`. So a wave with a wave
vector outside `ℤ³` can be read on the torus, as `TorusEuler.localizedTransportedProfile`. The
module also proves `TorusEuler.divergence_curl`, which `Euler.Torus.Hierarchy.ConcreteCompletion`
uses.

## Motivation

How can a wave whose wave vector `k_*` is not in `ℤ³` live on the torus, and why is the
corrected wave divergence-free? Subsection 3.1 of the paper answers both questions. The phase
`k_* · a` modulo one is periodic in the label only when `k_* ∈ ℤ³`. So the oscillatory profiles
are evaluated on the label cell `[-1/2, 1/2]³`, where they vanish near the boundary, and are
extended periodically, and the extension is smooth. And the wave with its divergence correction
is the curl of a potential, (3.5) and (3.6), hence divergence-free, and the potential vanishes
where the wave does, so the corrected wave stays in the transported support of the envelope.
This module proves the facts of calculus behind the two answers. The first wave of the
construction, the reading of oscillatory profiles in Lemma 5.7 and the envelope of every wave
use this extension.

## The idea

Every point of `ℝ³` has exactly one translate by a lattice vector in the half-open cell
`[-1/2, 1/2)³`. Composing a function with this map makes it periodic. Away from the faces of
the cells the map is locally a translation, so the extension is as smooth as the function. Near
a face, the translate lies in the collar of the boundary where the function vanishes, on both
sides of the face, so the extension vanishes near the face. Hence it is smooth everywhere. The
reading of a profile in positions is this extension, of the label function `a ↦ f(t, a, k · a)`,
composed with the map from positions to labels, which commutes with lattice translations. Near
a point whose label lies in the open cell it agrees with the plain reading of
`Euler.Torus.Flow.TransportedPhase`, so the chain rules (3.1) apply to it. The divergence of a
curl vanishes because second derivatives are symmetric. The potential of (3.5) is linear in the
profile and vanishes with it.

## Main results

* **definition** `TorusEuler.centeredLabel` and `TorusEuler.periodizeCentered`: the translate of
  a point in `[-1/2, 1/2)³`, and the periodic extension `f ∘ centeredLabel` of a function from
  that cell.
* **lemma** `TorusEuler.contDiff_periodizeCentered`: if `f` is of class `C^m` on `ℝ³` and
  vanishes at every point with a coordinate `|x_i| > 1/2 - δ`, for some `0 < δ ≤ 1/2`, then its
  periodic extension is of class `C^m`.
* **lemma** `TorusEuler.periodizeCentered_eq_on_centeredCell`: under the same vanishing, with
  `δ > 0`, the periodic extension agrees with `f` on the closed cell.
* **definition** `TorusEuler.localizedTransportedProfile`: the periodic reading of a profile,
  `(t, x) ↦` the periodic extension of `a ↦ f(t, a, k · a)` at the label `A(t, x)`.
* **lemma** `TorusEuler.localizedTransportedProfile_eventuallyEq`: if `A(t, ·)` is continuous at
  `x`, the label `A(t, x)` lies in the open cell and the profile vanishes in the collar, then
  near `x` the periodic reading equals `TorusEuler.transportedProfile`.
* **lemma** `TorusEuler.contDiff_localizedTransportedProfile`: the periodic reading at a time
  `t` is of class `C^m` when `A(t, ·)` and the label function are, and the label function
  vanishes in the collar.
* **lemma** `TorusEuler.divergence_curl`: the divergence of the curl of a field vanishes at
  every point where the field is of class `C²`.

## Relations

The plain reading is `TorusEuler.transportedProfile` (`Euler.Torus.Flow.TransportedPhase`), and
the potential is `TorusEuler.wavePotential` (`Euler.Torus.Phase.WaveCompletion`). The curl and
the divergence are those of `Euler.Torus.Statement`.

The periodic reading is the form of the first wave over the stationary shear in
`Euler.Torus.Launch.FirstWaveHierarchyInput`, `Euler.Torus.Launch.FirstPhysicalLeadingInput` and
`Euler.Torus.Induction.FirstWaveSelection`, and of the oscillatory part of a profile in
`TorusEuler.periodicHierarchyProfile` (`Euler.Torus.Hierarchy.PhysicalHierarchyProfileBounds`),
the reading of Lemma 5.7. Its agreement with the plain reading gives the gradient of the
leading wave at the origin in `Euler.Torus.Induction.ChildEstimates`. The periodic extension
also defines the periodic envelope of a wave (`Euler.Torus.Flow.PhysicalWaveEnvelopeSupport`,
`Euler.Torus.Launch.LaterWaveHierarchyInput`) and the seed of
`Euler.Torus.Amplification.LocalizedSeedRegularity`. `divergence_curl` and
`hasFDerivAt_profile_partials` are used for the divergence correction in
`Euler.Torus.Hierarchy.ConcreteCompletion`. `wavePotential_zero_of_profile_zero` gives the
support of the correction in `Euler.Torus.Hierarchy.SupportPropagation`, and
`wavePotential_const_smul` lets a time cutoff pass through the correction, as in (3.7), in
`Euler.Torus.Launch.LaterWaveHierarchyInput`.

## What stays open

The module does not build the divergence correction of a profile: the potential at one label is
in `Euler.Torus.Phase.WaveCompletion`, and its curl in labels and phase is assembled in
`Euler.Torus.Hierarchy.ConcreteCompletion`. The map `A` from positions to labels, its
smoothness and its compatibility with lattice translations are hypotheses, which the flow of a
parent supplies. That a profile vanishes near the boundary of the label cell is a hypothesis,
which the envelope of small radius supplies. In the main proof the profiles of the expansion
of Section 5 are not extended from the cell: they are invariant under the lattice acting on
label and phase together (`Euler.Torus.Hierarchy.TwistedProfiles`).
-/

@[expose] public section

open ContinuousLinearMap Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of a joint label-phase profile is the sum of its partial differentials. -/
theorem hasFDerivAt_profile_partials {f : Vec3 × ℝ → E} {a : Vec3} {s : ℝ}
    (hf : DifferentiableAt ℝ f (a, s)) :
    HasFDerivAt f
      ((fderiv ℝ (fun b => f (b, s)) a).coprod
        (toSpanSingleton ℝ (deriv (fun r => f (a, r)) s))) (a, s) := by
  have ha := (hf.hasFDerivAt.comp a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a s)).fderiv
  have hs := (hf.hasFDerivAt.comp s (hasFDerivAt_prodMk_right (𝕜 := ℝ) a s)).hasDerivAt
  change fderiv ℝ (fun b => f (b, s)) a = _ at ha
  change HasDerivAt (fun r => f (a, r)) _ s at hs
  refine hf.hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  rw [coprod_apply, ha, hs.deriv]
  simp only [comp_apply, inl_apply, toSpanSingleton_apply, inr_apply]
  rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, ← map_add]
  simp

/-- The curl read off from a derivative is additive: `curlOfDerivative (F + G)` is the sum of
`curlOfDerivative F` and `curlOfDerivative G`. With `curlOfDerivative_smul` this makes the curl
a linear function of the derivative. -/
theorem curlOfDerivative_add (F G : Vec3 →L[ℝ] Vec3) :
    curlOfDerivative (F + G) = curlOfDerivative F + curlOfDerivative G := by
  ext i
  fin_cases i <;> simp [curlOfDerivative] <;> abel

private noncomputable def curlDerivativeLinear : (Vec3 →L[ℝ] Vec3) →ₗ[ℝ] Vec3 where
  toFun := curlOfDerivative
  map_add' := curlOfDerivative_add
  map_smul' := curlOfDerivative_smul

/-- Spatial divergence of the curl of a twice differentiable potential vanishes. Precisely, if
`Q` is of class `C²` at the point `x`, then the divergence of `curl Q` at `x` is zero. This is
why the wave with its divergence correction, which is the curl of a potential by (3.6) of the
paper, is divergence-free, and `Euler.Torus.Hierarchy.ConcreteCompletion` uses it for that. The
six second derivatives in the divergence of the curl cancel in pairs by the symmetry of the
second derivative. -/
theorem divergence_curl {Q : Vec3 → Vec3} {x : Vec3} (hQ : ContDiffAt ℝ 2 Q x) :
    divergence (curl Q) x = 0 := by
  let L := curlDerivativeLinear.toContinuousLinearMap
  let H := fderiv ℝ (fderiv ℝ Q) x
  have hH : HasFDerivAt (fderiv ℝ Q) H x :=
    (hQ.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hcurl : fderiv ℝ (curl Q) x = L.comp H := (L.hasFDerivAt.comp x hH).fderiv
  let e (i : Fin 3) := EuclideanSpace.single i (1 : ℝ)
  have hs (i j k : Fin 3) : (H (e i) (e j)) k = (H (e j) (e i)) k :=
    congrArg (fun v : Vec3 => v k) ((hQ.isSymmSndFDerivAt (by simp)).eq (e i) (e j))
  rw [divergence, hcurl, Fin.sum_univ_three]
  change (H (e 0) (e 1) 2 - H (e 0) (e 2) 1) +
      (H (e 1) (e 2) 0 - H (e 1) (e 0) 2) +
      (H (e 2) (e 0) 1 - H (e 2) (e 1) 0) = 0
  rw [hs 0 1 2, hs 1 2 0, hs 2 0 1]
  abel

/-- The representative with each coordinate in the half-open centered label cell:
`centeredLabel x` has the coordinates `fract (x i + 1/2) - 1/2`, which lie in `[-1/2, 1/2)` and
differ from `x i` by an integer. A function on the label cell is extended periodically by
composing it with this map (`periodizeCentered`). -/
noncomputable def centeredLabel (x : Vec3) : Vec3 :=
  WithLp.toLp 2 (fun i => Int.fract (x i + 1 / 2) - 1 / 2)

/-- The representative in the centered cell does not change when a lattice vector is added to
the point. -/
theorem spatiallyPeriodic_centeredLabel : SpatiallyPeriodic centeredLabel := by
  intro n x
  apply PiLp.ext
  intro i
  change Int.fract (x i + (n i : ℝ) + 1 / 2) - 1 / 2 = Int.fract (x i + 1 / 2) - 1 / 2
  rw [add_right_comm, Int.fract_add_intCast]

/-- Extend a label profile periodically using its values on the centered cell:
`periodizeCentered f x = f (centeredLabel x)`, the value of `f` at the translate of `x` in
`[-1/2, 1/2)³`. This is the periodic extension of Subsection 3.1 of the paper, by which a wave
with a wave vector outside `ℤ³` becomes a field on the torus. The envelope of a wave and the
first wave of the construction are made periodic in this way. -/
noncomputable def periodizeCentered {F : Type*} (f : Vec3 → F) : Vec3 → F :=
  f ∘ centeredLabel

/-- The periodic extension of any function from the centered cell is periodic. -/
theorem spatiallyPeriodic_periodizeCentered {F : Type*} (f : Vec3 → F) :
    SpatiallyPeriodic (periodizeCentered f) := by
  intro n x
  exact congrArg f (spatiallyPeriodic_centeredLabel n x)

private theorem centeredLabel_eq_of_mem {x : Vec3}
    (hx : ∀ i : Fin 3, -(1 / 2 : ℝ) ≤ x i ∧ x i < 1 / 2) :
    centeredLabel x = x := by
  apply PiLp.ext
  intro i
  have hz : ⌊x i + 1 / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [(hx i).1],
    by linarith [(hx i).2]⟩
  change Int.fract (x i + 1 / 2) - 1 / 2 = x i
  rw [Int.fract, hz, Int.cast_zero, sub_zero, add_sub_cancel_right]

/-- The periodic extension agrees on the whole closed cell when the profile vanishes near
its boundary. Precisely, if `δ > 0` and `f x = 0` whenever some coordinate satisfies
`|x i| > 1/2 - δ`, then `periodizeCentered f = f` on `centeredCell`. So the extension changes
nothing in the cell, also on the faces `x i = 1/2`, which are not in the half-open cell.
`localizedTransportedProfile_eventuallyEq` and the seed of a wave use it. On such a face both
`f` and its extension vanish. -/
theorem periodizeCentered_eq_on_centeredCell {F : Type*} [Zero F] {f : Vec3 → F} {δ : ℝ}
    (hδ : 0 < δ)
    (hf : ∀ x, (∃ i : Fin 3, 1 / 2 - δ < |x i|) → f x = 0) :
    EqOn (periodizeCentered f) f centeredCell := by
  intro x hx
  change f (centeredLabel x) = f x
  by_cases h : ∀ i : Fin 3, x i < 1 / 2
  · rw [centeredLabel_eq_of_mem (fun i => ⟨(hx i).1, h i⟩)]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hxi : x i = 1 / 2 := le_antisymm (hx i).2 hi
    have hyi : centeredLabel x i = -(1 / 2 : ℝ) := by
      change Int.fract (x i + 1 / 2) - 1 / 2 = _
      norm_num [hxi]
    rw [hf _ ⟨i, by rw [hyi, abs_neg, abs_of_nonneg (by norm_num)]; linarith⟩,
      hf _ ⟨i, by rw [hxi, abs_of_nonneg (by norm_num)]; linarith⟩]

private theorem centeredLabel_eventuallyEq_translate {x : Vec3}
    (hx : ∀ i : Fin 3, 0 < Int.fract (x i + 1 / 2)) :
    centeredLabel =ᶠ[𝓝 x] fun y => y - latticeVector (fun i => ⌊x i + 1 / 2⌋) := by
  have hcoord (i : Fin 3) :
      ∀ᶠ y in 𝓝 x, ⌊y i + (1 / 2 : ℝ)⌋ = ⌊x i + 1 / 2⌋ := by
    let n : ℤ := ⌊x i + (1 / 2 : ℝ)⌋
    have hlt₁ : (n : ℝ) < x i + 1 / 2 := sub_pos.mp (hx i)
    have hlt₂ : x i + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hcont : Continuous (fun y : Vec3 => y i + (1 / 2 : ℝ)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).add continuous_const
    filter_upwards [hcont.continuousAt.eventually (Ioo_mem_nhds hlt₁ hlt₂)] with y hy
    exact Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
  filter_upwards [eventually_all.mpr hcoord] with y hy
  apply PiLp.ext
  intro i
  change Int.fract (y i + 1 / 2) - 1 / 2 = y i - (⌊x i + 1 / 2⌋ : ℤ)
  rw [Int.fract, hy i]
  ring

private theorem centeredLabel_eventually_in_collar {x : Vec3} {i : Fin 3} {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hx : Int.fract (x i + 1 / 2) = 0) :
    ∀ᶠ y in 𝓝 x, 1 / 2 - δ < |centeredLabel y i| := by
  let n : ℤ := ⌊x i + (1 / 2 : ℝ)⌋
  have hcenter : x i + 1 / 2 - (n : ℝ) = 0 := hx
  have hcont : Continuous (fun y : Vec3 => y i + 1 / 2 - (n : ℝ)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).add continuous_const).sub continuous_const
  have hnear : -(δ : ℝ) < x i + 1 / 2 - (n : ℝ) ∧ x i + 1 / 2 - (n : ℝ) < δ := by
    rw [hcenter]
    exact ⟨neg_lt_zero.mpr hδ, hδ⟩
  filter_upwards [hcont.continuousAt.eventually (Ioo_mem_nhds hnear.1 hnear.2)] with y hy
  let u := y i + (1 / 2 : ℝ) - (n : ℝ)
  change -(δ : ℝ) < u ∧ u < δ at hy
  change 1 / 2 - δ < |Int.fract (y i + 1 / 2) - 1 / 2|
  have hfract : Int.fract (y i + 1 / 2) = Int.fract u := by
    rw [← Int.fract_add_intCast u n]
    congr 1
    exact (sub_add_cancel _ _).symm
  rw [hfract]
  by_cases hu : 0 ≤ u
  · have hfloor : ⌊u⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hu, by linarith [hy.2]⟩
    rw [Int.fract, hfloor, Int.cast_zero, sub_zero, abs_of_nonpos (by linarith [hy.2])]
    linarith [hy.2]
  · have hfloor : ⌊u⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hy.1],
      by norm_num; exact lt_of_not_ge hu⟩
    rw [Int.fract, hfloor, Int.cast_neg, Int.cast_one, abs_of_nonneg (by linarith [hy.1])]
    linarith [hy.1]

/-- A smooth label profile that vanishes in a collar of the cell boundary extends smoothly
and periodically, even if its phase is defined using a nonlattice wave vector. Precisely, let
`0 < δ ≤ 1/2`, let `f` be of class `C^m` on `ℝ³`, and let `f x = 0` whenever some coordinate
satisfies `|x i| > 1/2 - δ`. Then `periodizeCentered f` is of class `C^m`. This is the assertion
of Subsection 3.1 of the paper that the extension is smooth, and
`contDiff_localizedTransportedProfile` rests on it. Near a point that lies on no face of a cell
the extension is a translate of `f`. Near a point on a face it vanishes, because the
representative of every nearby point is in the collar. -/
theorem contDiff_periodizeCentered {f : Vec3 → E} {m : WithTop ℕ∞} {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hreg : ContDiff ℝ m f)
    (hf : ∀ x, (∃ i : Fin 3, 1 / 2 - δ < |x i|) → f x = 0) :
    ContDiff ℝ m (periodizeCentered f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ∀ i : Fin 3, 0 < Int.fract (x i + 1 / 2)
  · have htranslate : ContDiff ℝ m (fun y => f (y - latticeVector (fun i => ⌊x i + 1 / 2⌋))) :=
      hreg.comp (contDiff_id.sub contDiff_const)
    exact htranslate.contDiffAt.congr_of_eventuallyEq
      ((centeredLabel_eventuallyEq_translate hx).mono fun y hy => congrArg f hy)
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    have hboundary : Int.fract (x i + 1 / 2) = 0 := le_antisymm hi (Int.fract_nonneg _)
    apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [centeredLabel_eventually_in_collar hδ hδ' hboundary] with y hy
    exact hf _ ⟨i, hy⟩

/-- The label-cell evaluation and its extension, composed with the inverse flow:
`localizedTransportedProfile A k f t` is the periodic extension of the label function
`a ↦ f t a ⟪k, a⟫`, evaluated at the label `A t x` of the point `x`. It is the reading on the
torus of a profile whose phase `k · a` is not periodic in the label. Near points whose label is
inside the cell it equals `transportedProfile A k f t`. The first wave of the construction and
the oscillatory part of a profile in Lemma 5.7 of the paper are read in this way. -/
noncomputable def localizedTransportedProfile {F : Type*} (A : Velocity) (k : Vec3)
    (f : ℝ → Vec3 → ℝ → F) (t : ℝ) : Vec3 → F :=
  (periodizeCentered (fun a => f t a ⟪k, a⟫_ℝ)) ∘ A t

/-- If the label map `A t` commutes with the lattice translations,
`A t (x + latticeVector n) = A t x + latticeVector n`, then the periodic reading of every
profile is periodic in `x`. The inverse label map of the flow of a periodic velocity has this
property. -/
theorem spatiallyPeriodic_localizedTransportedProfile {F : Type*} {A : Velocity} {t : ℝ}
    (hA : ∀ (n : Fin 3 → ℤ) (x : Vec3), A t (x + latticeVector n) = A t x + latticeVector n)
    (k : Vec3) (f : ℝ → Vec3 → ℝ → F) :
    SpatiallyPeriodic (localizedTransportedProfile A k f t) := by
  intro n x
  let f₀ := fun a => f t a ⟪k, a⟫_ℝ
  change periodizeCentered f₀ (A t (x + latticeVector n)) = periodizeCentered f₀ (A t x)
  rw [hA]
  exact spatiallyPeriodic_periodizeCentered _ n (A t x)

/-- The periodic reading of a profile is as smooth as its ingredients. Let `0 < δ ≤ 1/2`, let
the label map `A t` and the label function `a ↦ f t a ⟪k, a⟫` be of class `C^m`, and let the
label function vanish at every label with a coordinate `|a i| > 1/2 - δ`. Then
`localizedTransportedProfile A k f t` is of class `C^m`. So a localized wave is a smooth field
on the torus although its phase is not periodic in the label, which the reading of Lemma 5.7
of the paper needs. It is the composition of `A t` with the extension of
`contDiff_periodizeCentered`. -/
theorem contDiff_localizedTransportedProfile {A : Velocity} {k : Vec3} {t : ℝ}
    {f : ℝ → Vec3 → ℝ → E} {m : WithTop ℕ∞} {δ : ℝ}
    (hA : ContDiff ℝ m (A t)) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hreg : ContDiff ℝ m (fun a => f t a ⟪k, a⟫_ℝ))
    (hf : ∀ a : Vec3, (∃ i : Fin 3, 1 / 2 - δ < |a i|) → f t a ⟪k, a⟫_ℝ = 0) :
    ContDiff ℝ m (localizedTransportedProfile A k f t) :=
  (contDiff_periodizeCentered hδ hδ' hreg hf).comp hA

/-- Near a point whose label is inside the cell, the periodic reading is the plain reading. Let
`A t` be continuous at `x`, let the label `A t x` lie in the interior of `centeredCell`, let
`δ > 0`, and let the label function `a ↦ f t a ⟪k, a⟫` vanish at every label with a coordinate
`|a i| > 1/2 - δ`. Then `localizedTransportedProfile A k f t` and `transportedProfile A k f t`
agree in a neighborhood of `x`. So the chain rules (3.1) of the paper, proved for the plain
reading, give the derivatives of the periodic one, for example the gradient of the leading wave
at the origin. The labels of nearby points stay in the cell, where
`periodizeCentered_eq_on_centeredCell` applies. -/
theorem localizedTransportedProfile_eventuallyEq {F : Type*} [Zero F]
    {A : Velocity} {k x : Vec3} {t δ : ℝ} {f : ℝ → Vec3 → ℝ → F}
    (hA : ContinuousAt (A t) x) (hx : A t x ∈ interior centeredCell) (hδ : 0 < δ)
    (hf : ∀ a : Vec3, (∃ i : Fin 3, 1 / 2 - δ < |a i|) → f t a ⟪k, a⟫_ℝ = 0) :
    localizedTransportedProfile A k f t =ᶠ[𝓝 x] transportedProfile A k f t := by
  filter_upwards [hA.eventually (interior_mem_nhds.mp (isOpen_interior.mem_nhds hx))] with y hy
  exact periodizeCentered_eq_on_centeredCell hδ hf hy

/-- The potential of the zero profile is zero: if `V s = 0` for all phases `s`, then
`wavePotential κ V s = 0`. So the potential, and with it the divergence correction, vanishes at
every label and time at which the oscillation does. This keeps the corrected wave in the
support of the envelope. -/
theorem wavePotential_zero_of_profile_zero {κ : Vec3} {V : ℝ → Vec3}
    (hV : ∀ s, V s = 0) (s : ℝ) : wavePotential κ V s = 0 := by
  have hcross : cross3 κ 0 = 0 := by simp [cross3]
  simp [wavePotential, phasePrimitive, phaseOscillation, phaseMean, hV, hcross]

/-- The wave potential is homogeneous in a constant real factor of the profile. -/
theorem wavePotential_const_smul (K : Vec3) (c : ℝ) (V : ℝ → Vec3) (s : ℝ) :
    wavePotential K (fun q => c • V q) s = c • wavePotential K V s := by
  have he : (fun q => (-(‖K‖ ^ 2)⁻¹) • cross3 K (c • V q)) =
      fun q => c • ((-(‖K‖ ^ 2)⁻¹) • cross3 K (V q)) := by
    funext q
    change (-(‖K‖ ^ 2)⁻¹) • cross3Left K (c • V q) =
      c • ((-(‖K‖ ^ 2)⁻¹) • cross3Left K (V q))
    rw [map_smul]
    exact smul_comm _ _ _
  unfold wavePotential
  rw [he]
  simp only [phasePrimitive, phaseOscillation, intervalIntegral.integral_smul,
    phaseMean_const_smul, smul_sub]

end TorusEuler
