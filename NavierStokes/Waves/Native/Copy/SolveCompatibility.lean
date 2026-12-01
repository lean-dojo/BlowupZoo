/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.CommonCover.Class

/-!
# Compatibility of the copy-path solve with a change of common cover

The transport solve of Proposition 7.2 in the paper is run on native copies of the common
torus of §6.3 and then summed. The periodized solve does not depend on the chart choices made
along the way. The native slot is held fixed while the common cover is refined, and sources are
pulled back along the covering map. Equality is proved first for the coefficient and forcing
paths and then for the constructed Volterra inverse, so no native periodicity of an
inhomogeneous solution is assumed. The same argument handles scaling of the source, an affine
change of the native clock, and inputs that agree only pointwise before integration.

## Main definitions

* `refineGeometry`, `transformData`: refinement of the common cover and the transported data.
* `scaleSource`, `timeGeometry`, `timeData`: source scaling and an affine clock change.
* `transportData`, `transportGeometry`: all four changes at once.
* `SameInputsAt`: pointwise agreement of the inputs before integration.

## Main results

* `native_copy_sum_refine`: copy sums do not see the refinement.
* `copySolve_transform`: the copy solve is unchanged by the refinement.
* `copySolve_scaleSource`: scaling the source scales the copy solve.
* `anchoredSolve_eq_of_sameInputs`: equal inputs give equal anchored solves.
-/

noncomputable section

namespace NavierStokes.CopySolveCompatibility

open Set Function Filter
open scoped ContDiff Topology BigOperators
open TorusInverse CommonCoverSolve

/-- Covering maps compose additively in the exponent. -/
theorem coverPower_add (d k : ℕ) (Y : Plane) :
    coverPower (d + k) Y = coverPower d (coverPower k Y) := by
  simp only [coverPower_apply, pow_add, _root_.mul_apply_eq_comp]

/-- The geometry with its common cover refined by `k` further doublings. -/
noncomputable def refineGeometry (g : Geometry) (k : ℕ) : Geometry :=
  { g with gap := g.gap + k }

/-- Native coordinates of the refined cover factor through the covering map. -/
theorem coordinates_refine (g : Geometry) (k : ℕ) (j : Frequency) (Y : Plane) :
    (refineGeometry g k).coordinates j Y = g.coordinates j (coverPower k Y) := by
  simp only [Geometry.coordinates, refineGeometry, coverPower_add]

/-- The covering map sends a refined native point to the original native point. -/
private theorem point_refine (g : Geometry) (k : ℕ) (j : Frequency) (z : Plane) :
    coverPower k ((refineGeometry g k).point j z) = g.point j z := by
  apply (coverPower g.gap).injective
  change coverPower g.gap (coverPower k ((coverPower (g.gap + k)).symm _)) =
    coverPower g.gap ((coverPower g.gap).symm _)
  rw [← coverPower_add, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The covering map sends a refined native path to the original native path. -/
private theorem path_refine (g : Geometry) (k : ℕ) (j : Frequency) (Y : Plane) (s : ℝ) :
    coverPower k ((refineGeometry g k).path j Y s) = g.path j (coverPower k Y) s := by
  simp only [Geometry.path, coordinates_refine, point_refine]

/-- This includes cutoff indicators and copy envelopes, with no regularity
assumption on the native function. -/
theorem native_copy_sum_refine {E : Type} [NormedAddCommGroup E] (g : Geometry) (k : ℕ)
    (f : Plane → E) (Y : Plane) :
    (∑' j : Frequency, f ((refineGeometry g k).coordinates j Y)) =
      ∑' j : Frequency, f (g.coordinates j (coverPower k Y)) := by
  apply tsum_congr
  intro j
  rw [coordinates_refine]

section Paths

variable {P Q V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Input data transported through a slow-parameter map and a refinement of
the common cover. All native coefficients retain their native arguments. -/
noncomputable def transformData (d : LinearData P V E) (φ : Q → P) (k : ℕ) :
    LinearData Q V E where
  coefficient z := d.coefficient (φ z.1, z.2)
  forcingMap z := d.forcingMap (φ z.1, z.2)
  source z := d.source (φ z.1, coverPower k z.2)

/-- The transported coefficient along a refined path is the original coefficient. -/
private theorem coefficientAlong_transform (d : LinearData P V E) (φ : Q → P)
    (g : Geometry) (k : ℕ) (j : Frequency) (q : Q) (Y : Plane) (s : ℝ) :
    (transformData d φ k).coefficientAlong (refineGeometry g k) j ((q, Y), s) =
      d.coefficientAlong g j ((φ q, coverPower k Y), s) := by
  simp only [LinearData.coefficientAlong, transformData, coordinates_refine]

/-- The transported forcing along a refined path is the original forcing. -/
private theorem forcingAlong_transform (d : LinearData P V E) (φ : Q → P)
    (g : Geometry) (k : ℕ) (j : Frequency) (q : Q) (Y : Plane) (s : ℝ) :
    (transformData d φ k).forcingAlong (refineGeometry g k) j ((q, Y), s) =
      d.forcingAlong g j ((φ q, coverPower k Y), s) := by
  simp only [LinearData.forcingAlong, transformData, coordinates_refine, path_refine]

/-- The transported coefficient path equals the original one. -/
private theorem coefficientPath_transform {a b : ℝ} (d : LinearData P V E) (φ : Q → P)
    (g : Geometry) (k : ℕ) (j : Frequency) (q : Q) (Y : Plane) :
    (transformData d φ k).coefficientPath (a := a) (b := b) (refineGeometry g k) j (q, Y) =
      d.coefficientPath g j (φ q, coverPower k Y) := by
  apply pathFamily_congr_slice
  intro s
  exact coefficientAlong_transform d φ g k j q Y s

/-- The transported forcing path equals the original one. -/
private theorem forcingPath_transform {a b : ℝ} (d : LinearData P V E) (φ : Q → P)
    (g : Geometry) (k : ℕ) (j : Frequency) (q : Q) (Y : Plane) :
    (transformData d φ k).forcingPath (a := a) (b := b) (refineGeometry g k) j (q, Y) =
      d.forcingPath g j (φ q, coverPower k Y) := by
  apply pathFamily_congr_slice
  intro s
  exact forcingAlong_transform d φ g k j q Y s

variable [CompleteSpace E] {a b : ℝ}

/-- The anchored solve of transported data equals the original anchored solve. -/
private theorem anchoredSolve_transform (d : LinearData P V E) (φ : Q → P)
    (g : Geometry) (hab : a ≤ b) (k : ℕ) (j : Frequency) (q : Q) (Y : Plane) (s : ℝ) :
    (transformData d φ k).anchoredSolve (refineGeometry g k) hab j (q, Y) s =
      d.anchoredSolve g hab j (φ q, coverPower k Y) s := by
  unfold LinearData.anchoredSolve
  rw [coefficientPath_transform, forcingPath_transform]

/-- The copy solve of transported data equals the original copy solve. -/
theorem copySolve_transform (d : LinearData P V E) (φ : Q → P)
    (g : Geometry) (hab : a ≤ b) (k : ℕ) (j : Frequency) (q : Q) (Y : Plane) :
    (transformData d φ k).copySolve (refineGeometry g k) hab j (q, Y) =
      d.copySolve g hab j (φ q, coverPower k Y) := by
  unfold LinearData.copySolve
  rw [coordinates_refine, anchoredSolve_transform]

end Paths

/-! ## Physical units: scaling the source scales the solution -/

section SourceScale

variable {P V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b : ℝ}

/-- The linear data with its source multiplied by `c`. -/
noncomputable def scaleSource (d : LinearData P V E) (c : ℝ) : LinearData P V E :=
  { d with source := fun x ↦ c • d.source x }

omit [CompleteSpace E] in
/-- Path families are linear in a scalar factor, including the zero branch. -/
private theorem pathFamily_smul (F : P × ℝ → E) (p : P) (c : ℝ) :
    CompactSmoothFamily.family (Icc a b) (fun x ↦ c • F x) p =
      c • CompactSmoothFamily.family (Icc a b) F p := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_smul]
    simp only [CompactSmoothFamily.family, dite_eq_left continuous_const]
    rfl
  by_cases hF : Continuous (fun s : Icc a b ↦ F (p, s))
  · have hCF : Continuous (fun s : Icc a b ↦ c • F (p, s)) := continuous_const.smul hF
    ext s
    rw [CompactSmoothFamily.family_apply (Icc a b) _ _ hCF, ContinuousMap.smul_apply,
      CompactSmoothFamily.family_apply (Icc a b) _ _ hF]
  · have hCF : ¬ Continuous (fun s : Icc a b ↦ c • F (p, s)) := by
      intro hh
      have h : Continuous (fun s : Icc a b ↦ c⁻¹ • (c • F (p, s))) := continuous_const.smul hh
      apply hF
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h
    simp only [CompactSmoothFamily.family, dite_eq_right hF, dite_eq_right hCF, smul_zero]

/-- The zero-entry solution is linear in the source. -/
private theorem solution_zero_smul (hab : a ≤ b) (A : ParametricODE.Coefficient a b E)
    (f : ParametricODE.Curve a b E) (c : ℝ) :
    ParametricODE.solution hab A 0 (c • f) = c • ParametricODE.solution hab A 0 f := by
  simp only [ParametricODE.solution, ParametricODE.source, map_zero, zero_add, map_smul]

/-- The extended zero-entry solution is linear in the source. -/
private theorem solutionExtension_zero_smul (hab : a ≤ b) (A : ParametricODE.Coefficient a b E)
    (f : ParametricODE.Curve a b E) (c s : ℝ) :
    ParametricODE.solutionExtension hab A 0 (c • f) s =
      c • ParametricODE.solutionExtension hab A 0 f s := by
  have he : ParametricODE.applyCoefficient A (c • ParametricODE.solution hab A 0 f) + c • f =
      c • (ParametricODE.applyCoefficient A (ParametricODE.solution hab A 0 f) + f) := by
    simp only [ParametricODE.applyCoefficient, map_smul, smul_add]
  simp only [ParametricODE.solutionExtension, solution_zero_smul, he, zero_add,
    ParametricODE.extend, ContinuousMap.smul_apply, intervalIntegral.integral_smul]

/-- Scaling the source scales the anchored solve. -/
private theorem anchoredSolve_scaleSource (d : LinearData P V E) (g : Geometry) (hab : a ≤ b)
    (c : ℝ) (j : Frequency) (p : P) (Y : Plane) (s : ℝ) :
    (scaleSource d c).anchoredSolve g hab j (p, Y) s =
      c • d.anchoredSolve g hab j (p, Y) s := by
  have hf : (scaleSource d c).forcingPath (a := a) (b := b) g j (p, Y) =
      c • d.forcingPath g j (p, Y) := by
    unfold LinearData.forcingPath
    have hh : (scaleSource d c).forcingAlong g j = fun x ↦ c • d.forcingAlong g j x := by
      funext x
      simp only [LinearData.forcingAlong, scaleSource, map_smul]
    rw [hh, pathFamily_smul]
  change ParametricODE.solutionExtension hab (d.coefficientPath g j (p, Y)) 0
    ((scaleSource d c).forcingPath g j (p, Y)) s = _
  rw [hf, solutionExtension_zero_smul]
  rfl

/-- Scaling the source scales the copy solve. -/
theorem copySolve_scaleSource (d : LinearData P V E) (g : Geometry) (hab : a ≤ b)
    (c : ℝ) (j : Frequency) (p : P) (Y : Plane) :
    (scaleSource d c).copySolve g hab j (p, Y) = c • d.copySolve g hab j (p, Y) := by
  simp only [LinearData.copySolve, anchoredSolve_scaleSource]

end SourceScale

/-! ## Transporting the native clock, its anchor, and its cutoff together -/

/-- The affine change `s ↦ τ + rate s` of the native clock. -/
noncomputable def nativeTimeMap (τ rate : ℝ) (z : Plane) : Plane :=
  (z.1, τ + rate * z.2)

/-- The clock change is continuous. -/
theorem nativeTimeMap_continuous (τ rate : ℝ) : Continuous (nativeTimeMap τ rate) :=
  continuous_fst.prodMk (continuous_const.add (continuous_const.mul continuous_snd))

/-- The geometry with its native clock shifted by `τ` and scaled by `rate`. -/
noncomputable def timeGeometry (g : Geometry) (τ rate : ℝ) (hrate : rate ≠ 0) : Geometry where
  gap := g.gap
  basis := CommonCoverClass.scaledBasis g.basis rate hrate
  center := g.center + g.basis (0, τ)

/-- Native points of the clock-changed geometry are original points at the changed
clock. -/
private theorem point_timeGeometry (g : Geometry) (τ rate : ℝ) (hrate : rate ≠ 0)
    (j : Frequency) (z : Plane) :
    (timeGeometry g τ rate hrate).point j z = g.point j (nativeTimeMap τ rate z) := by
  simp only [Geometry.point, timeGeometry, CommonCoverClass.scaledBasis_apply, nativeTimeMap]
  have hv : (z.1, τ + rate * z.2) = (0, τ) + (z.1, rate * z.2) := by norm_num
  rw [hv, map_add g.basis]
  congr 1
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

/-- The clock change inverts the coordinates of the clock-changed geometry. -/
theorem coordinates_timeGeometry (g : Geometry) (τ rate : ℝ) (hrate : rate ≠ 0)
    (j : Frequency) (Y : Plane) :
    nativeTimeMap τ rate ((timeGeometry g τ rate hrate).coordinates j Y) = g.coordinates j Y := by
  have h := point_timeGeometry g τ rate hrate j ((timeGeometry g τ rate hrate).coordinates j Y)
  rw [Geometry.point_coordinates] at h
  have hh := congrArg (g.coordinates j) h
  rw [g.coordinates_point] at hh
  exact hh.symm

/-- The clock change leaves the first native coordinate unchanged. -/
private theorem coordinates_timeGeometry_fst (g : Geometry) (τ rate : ℝ) (hrate : rate ≠ 0)
    (j : Frequency) (Y : Plane) :
    ((timeGeometry g τ rate hrate).coordinates j Y).1 = (g.coordinates j Y).1 := by
  simpa only [nativeTimeMap] using
    congrArg Prod.fst (coordinates_timeGeometry g τ rate hrate j Y)

/-- Native paths of the clock-changed geometry are reparametrized original paths. -/
private theorem path_timeGeometry (g : Geometry) (τ rate : ℝ) (hrate : rate ≠ 0)
    (j : Frequency) (Y : Plane) (s : ℝ) :
    (timeGeometry g τ rate hrate).path j Y s = g.path j Y (τ + rate * s) := by
  simp only [Geometry.path, point_timeGeometry, nativeTimeMap, coordinates_timeGeometry_fst]

/-- A positive-rate clock change preserves the order of the endpoints. -/
theorem time_interval_mono {a b rate : ℝ} (τ : ℝ) (hrate : 0 < rate) (hab : a ≤ b) :
    τ + rate * a ≤ τ + rate * b := add_le_add_right (mul_le_mul_of_nonneg_left hab hrate.le) τ

section TimeData

variable {P V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Input data in the changed clock, with coefficient and forcing scaled by the rate. -/
noncomputable def timeData (d : LinearData P V E) (τ rate : ℝ) : LinearData P V E where
  coefficient z := rate • d.coefficient (z.1, nativeTimeMap τ rate z.2)
  forcingMap z := rate • d.forcingMap (z.1, nativeTimeMap τ rate z.2)
  source := d.source

/-- The clock-changed coefficient along a path is the rate times the original. -/
theorem coefficientAlong_timeData (d : LinearData P V E) (g : Geometry)
    (τ rate : ℝ) (hrate : rate ≠ 0) (j : Frequency) (p : P) (Y : Plane) (s : ℝ) :
    (timeData d τ rate).coefficientAlong (timeGeometry g τ rate hrate) j ((p, Y), s) =
      rate • d.coefficientAlong g j ((p, Y), τ + rate * s) := by
  simp only [LinearData.coefficientAlong, timeData, nativeTimeMap, coordinates_timeGeometry_fst]

/-- The clock-changed forcing along a path is the rate times the original. -/
theorem forcingAlong_timeData (d : LinearData P V E) (g : Geometry)
    (τ rate : ℝ) (hrate : rate ≠ 0) (j : Frequency) (p : P) (Y : Plane) (s : ℝ) :
    (timeData d τ rate).forcingAlong (timeGeometry g τ rate hrate) j ((p, Y), s) =
      rate • d.forcingAlong g j ((p, Y), τ + rate * s) := by
  simp only [LinearData.forcingAlong, timeData, nativeTimeMap,
    coordinates_timeGeometry_fst, path_timeGeometry, _root_.smul_apply]

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

variable [CompleteSpace E] {a b : ℝ}

end TimeData

/-! ## A single output represented in all transported charts -/

section PhysicalCompatibility

variable {P Q V E X I : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Input data transported through a slow map, a cover refinement, a clock change
and an amplitude. -/
noncomputable def transportData (d : LinearData P V E) (φ : Q → P) (k : ℕ)
    (τ rate amplitude : ℝ) : LinearData Q V E :=
  scaleSource (transformData (timeData d τ rate) φ k) amplitude

/-- The geometry transported through a clock change and a cover refinement. -/
noncomputable def transportGeometry (g : Geometry) (k : ℕ) (τ rate : ℝ) (hrate : rate ≠ 0) :
    Geometry := refineGeometry (timeGeometry g τ rate hrate) k

end PhysicalCompatibility

/-! ## Binding existing chart data through primitive input identities -/

section InputCompatibility

variable {P Q V E X I : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- These are identities of the coefficient and converted source before
any integration. They allow different source/map scalings with the same
product, and impose no assertion about solved fields. -/
structure SameInputsAt (d e : LinearData P V E) (p : P) : Prop where
  /-- The two linear systems have identical coefficients along the fixed parameter fiber. -/
  coefficient : ∀ z, d.coefficient (p, z) = e.coefficient (p, z)
  /-- The two linear systems have identical source-induced forcing along the fixed parameter
  fiber. -/
  forcing : ∀ z Y, d.forcingMap (p, z) (d.source (p, Y)) =
    e.forcingMap (p, z) (e.source (p, Y))

variable [CompleteSpace E] {a b : ℝ}

/-- Data with the same inputs at a slow point have the same anchored solve there. -/
theorem anchoredSolve_eq_of_sameInputs (d e : LinearData P V E) (g : Geometry)
    (hab : a ≤ b) (p : P) (hi : SameInputsAt d e p) (j : Frequency) (Y : Plane) (s : ℝ) :
    d.anchoredSolve g hab j (p, Y) s = e.anchoredSolve g hab j (p, Y) s := by
  have hA : d.coefficientPath (a := a) (b := b) g j (p, Y) =
      e.coefficientPath g j (p, Y) := by
    apply pathFamily_congr_slice
    intro t
    exact hi.coefficient _
  have hf : d.forcingPath (a := a) (b := b) g j (p, Y) = e.forcingPath g j (p, Y) := by
    apply pathFamily_congr_slice
    intro t
    exact hi.forcing _ _
  simp only [LinearData.anchoredSolve, hA, hf]

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

end InputCompatibility

end NavierStokes.CopySolveCompatibility
