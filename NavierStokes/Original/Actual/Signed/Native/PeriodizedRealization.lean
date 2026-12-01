/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Waves.Physical.Signed
import NavierStokes.Waves.Periodic.PeriodizedWaveBounds

/-!
# Native-copy realization of the signed reference wave

The primary pulse and the signed quotient are fixed. A `Layout` supplies, for each band, a
common cover geometry, a clock window and a compactly supported cutoff, and these give a
periodic reference clock and a periodic mask. On the support of each native copy the periodic
clock equals the native clock of that copy (`Layout.clock_eq_native`), so the Gaussian of the
periodic clock can be inserted once on each copy (`Layout.gaussian_mask_sum`). The native copies
are summed before any curl is taken, and `reference_raw_eq_sum` shows that this sum equals the
raw reference output. This is the periodization step of Section 6 applied to the signed pulses
of Lemma 7.4.

## Main definitions

* `Layout`: the native geometry of a periodized layout and its compact cutoff.
* `Layout.mask`, `Layout.clock`: the periodic mask and the periodic clock of a band.
* `periodizedPrimary`: the primary data with the periodic clock and the periodic mask.

## Main results

* `Layout.gaussian_mask_sum`: the periodic Gaussian times the mask is the sum of native copies.
* `reference_raw_eq_sum`: the raw reference output is the sum of its native copies.
-/

open NavierStokes.PhysicalResidualBridge (Cylinder)
open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.SelectedPeriodizedSignedRealization

open Set Function Filter
open HarmonicCalculus LinearWaveBounds WeightedClasses
open ProblemStatement
open scoped Topology ContDiff BigOperators InnerProductSpace

/-- The native geometry of a periodized layout and its compact cutoff. No summed coefficient or
solved-wave identity is a field of this record. -/
structure Layout where
  /-- The common-cover geometry of band `n`. -/
  geometry : ℕ → CommonCoverSolve.Geometry
  /-- The clock window of band `n`. -/
  window : ℕ → PeriodicPhaseAssembly.ClockWindow
  /-- The length that normalizes the clock of band `n`. -/
  length : ℕ → ℝ
  /-- The compact cutoff of band `n`, supported in the core of its window. -/
  cutoff : ℕ → Plane → ℝ
  /-- Every cutoff is supported in the core of its clock window. -/
  cutoff_support : ∀ n, support (cutoff n) ⊆ (window n).core
  /-- The torus quotient is injective on each outer clock window in physical lattice
  coordinates. -/
  injective : ∀ n, InjOn TorusAverages.quotientPoint
    ((fun z ↦ (geometry n).center + (geometry n).basis z) '' (window n).outer)

namespace Layout

variable (l : Layout)

/-- The cutoff of band `n` read in the chart coordinates of copy `k`. -/
noncomputable def nativeMask (n : ℕ) (k : Frequency) (Y : Plane) : ℝ :=
  l.cutoff n ((l.geometry n).coordinates k Y)

/-- The periodic mask of band `n`: the sum of all native copy masks. -/
noncomputable def mask (n : ℕ) (Y : Plane) : ℝ := ∑' k, l.nativeMask n k Y

/-- The periodic clock of band `n`, normalized by the band length. -/
noncomputable def clock (n : ℕ) (Y : Plane) : ℝ :=
  PeriodicPhaseAssembly.periodicClock (l.geometry n) (l.window n).cutoff Y / l.length n

/-- The native clock of copy `k`: the second chart coordinate of that copy over the band length. -/
noncomputable def nativeClock (n : ℕ) (k : Frequency) (Y : Plane) : ℝ :=
  ((l.geometry n).coordinates k Y).2 / l.length n

/-- The Gaussian profile of the periodic clock. -/
noncomputable def gaussian (n : ℕ) (Y : Plane) : ℝ := GaussianTailFlat.profile (l.clock n Y)

/-- The Gaussian profile of the native clock of copy `k`. -/
noncomputable def nativeGaussian (n : ℕ) (k : Frequency) (Y : Plane) : ℝ :=
  GaussianTailFlat.profile (l.nativeClock n k Y)

/-- The native copy masks are summable at every point. -/
private theorem mask_summable (n : ℕ) (Y : Plane) : Summable (fun k ↦ l.nativeMask n k Y) := by
  obtain ⟨J, hJ⟩ := (l.geometry n).finite_copy_cutoffs
    (.of_support_subset_isCompact (l.window n).core_compact (l.cutoff_support n)) ‖Y‖
  exact summable_of_ne_finset_zero (s := J) (hJ Y le_rfl)

/-- On the support of a native copy mask the periodic clock equals the native clock of that copy. -/
theorem clock_eq_native (n : ℕ) (k : Frequency) (Y : Plane) (hk : l.nativeMask n k Y ≠ 0) :
    l.clock n Y = l.nativeClock n k Y := by
  have h := PeriodicPhaseAssembly.periodicClock_germ (P := Unit)
    (l.geometry n) (l.window n) (l.injective n) k (z := ((), Y)) (l.cutoff_support n hk)
  exact congrArg (fun t ↦ t / l.length n) h.self_of_nhds

/-- Inserting the native Gaussian on each copy and summing gives the periodic Gaussian times the
periodic mask. The finite native support justifies the infinite sum. -/
theorem gaussian_mask_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (Y : Plane) (a : E) :
    (∑' k, l.nativeGaussian n k Y • (l.nativeMask n k Y • a)) =
      l.gaussian n Y • (l.mask n Y • a) := by
  calc
    _ = ∑' k, l.nativeMask n k Y • (l.gaussian n Y • a) := by
      apply tsum_congr
      intro k
      by_cases hk : l.nativeMask n k Y = 0
      · simp only [hk, zero_smul, smul_zero]
      · rw [gaussian, nativeGaussian, l.clock_eq_native n k Y hk]
        exact smul_comm _ _ _
    _ = l.mask n Y • (l.gaussian n Y • a) := (l.mask_summable n Y).tsum_smul_const _
    _ = _ := smul_comm _ _ _

end Layout

/-! ## The primitive homogeneous pressure is linear in its velocity -/

/-- The homogeneous pressure `i p(N, Ndot, u, A u) / K` of a velocity `u` at frequency `K`. -/
noncomputable def homogeneousPressure (K : ℝ) (N Ndot : ℝ^3) (A : ℝ^3 →L[ℝ] ℝ^3)
    (u : ℝ^3) : ℂ :=
  Complex.I * (TangentProjection.pressureCoefficient N Ndot u (A u) 0 : ℂ) / (K : ℂ)

/-- The homogeneous pressure commutes with scalar multiples of the velocity. -/
private theorem homogeneousPressure_smul (K c : ℝ) (N Ndot : ℝ^3) (A : ℝ^3 →L[ℝ] ℝ^3) (u : ℝ^3) :
    homogeneousPressure K N Ndot A (c • u) = c • homogeneousPressure K N Ndot A u := by
  simp only [homogeneousPressure, TangentProjection.pressureCoefficient, map_smul,
    inner_smul_right, inner_zero_right, add_zero, Complex.real_smul]
  push_cast
  ring

/-- The signed amplitude at a point is the signed scalar times the complexified unit pulse. -/
theorem coefficients_amplitude_at {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (H : ℕ → D → Mat2) (T R : ℕ → D → Vec2) (mask : ℕ → D → ℝ)
    (unit Ndot : ℕ → D → ℝ^3) (A : ℕ → D → ℝ^3 →L[ℝ] ℝ^3)
    (j : Fin 2) (n : ℕ) (x : D) :
    (SignedWaveUpdate.coefficients a s d H T R mask unit Ndot A j).amplitude n x =
      SignedWaveUpdate.signedScalar (D := D) s H T R mask j n x •
        CurlClassBounds.complexify (unit n x) := by
  simp only [SignedWaveUpdate.coefficients, SignedWaveUpdate.homogeneousCoefficients,
    SignedWaveUpdate.signedVector, map_smul]

/-- The signed pressure at a point is the signed scalar times the homogeneous pressure of the unit
pulse. -/
theorem coefficients_pressure_at {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (H : ℕ → D → Mat2) (T R : ℕ → D → Vec2) (mask : ℕ → D → ℝ)
    (unit Ndot : ℕ → D → ℝ^3) (A : ℕ → D → ℝ^3 →L[ℝ] ℝ^3)
    (j : Fin 2) (n : ℕ) (x : D) :
    (SignedWaveUpdate.coefficients a s d H T R mask unit Ndot A j).pressure n x =
      SignedWaveUpdate.signedScalar (D := D) s H T R mask j n x •
        homogeneousPressure (a.frequency n) (a.normal s d n x) (Ndot n x) (A n x) (unit n x) :=
  homogeneousPressure_smul _ _ _ _ _ _

/-- A mask factor that is constant in the solve pulls out of the signed scalar. -/
theorem signedScalar_mul_mask {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (s : StripData D) (H : ℕ → D → Mat2) (T R : ℕ → D → Vec2)
    (mask factor : ℕ → D → ℝ) (j : Fin 2) (n : ℕ) (x : D) :
    SignedWaveUpdate.signedScalar (D := D) s H T R (fun n x ↦ mask n x * factor n x) j n x =
      factor n x * SignedWaveUpdate.signedScalar (D := D) s H T R mask j n x := by
  unfold SignedWaveUpdate.signedScalar
  ring

/-! ## Periodic reference constructed from the same primary data -/

section Reference

variable {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow}
  (B : PhysicalSignedWave.PrimaryData U) (l : Layout)

/-- The primary data with the periodic clock as second coordinate and the periodic mask as an extra
mask factor. -/
noncomputable def periodizedPrimary : PhysicalSignedWave.PrimaryData U :=
  {B with
    coordinate := fun n x ↦ ((B.coordinate n x).1, l.clock n x.1.2.2)
    mask := fun n x ↦ B.mask n x * l.mask n x.1.2.2}

variable {reference : ℕ} (V : B.Views reference)

/-- The primary mask at the reference band, read through the view map. -/
noncomputable def sharedMask (n : ℕ) (x : Cylinder) : ℝ := B.mask reference (V.map n x)

/-- The normalized pulse at the reference band with the native clock of copy `k`, read through the
view map. -/
noncomputable def nativeUnit (j : Fin 2) (k : Frequency) (n : ℕ) (x : Cylinder) : ℝ^3 :=
  PrimaryPulseBounds.normalizedPulse ((B.pulse j).frame reference)
    ((B.pulse j).lam reference) ((B.pulse j).u reference) ((B.pulse j).L reference)
    ((B.coordinate reference (V.map n x)).1, l.nativeClock reference k (V.map n x).1.2.2)

/-- The signed wave coefficients built by one call to the homogeneous signed quotient constructor,
with a given mask and unit pulse. -/
noncomputable def coefficientsWith (request : ℕ → Cylinder → Vec2) (j : Fin 2)
    (mask : ℕ → Cylinder → ℝ) (unit : ℕ → Cylinder → ℝ^3) : WaveCoefficients Cylinder :=
  SignedWaveUpdate.coefficients
    ((periodizedPrimary B l).viewBase V.background V.frequency (fun n ↦ V.map n) reference)
    V.strip V.directions (fun n x ↦ (periodizedPrimary B l).matrix reference (V.map n x))
    ((periodizedPrimary B l).viewTarget V.strip V.velocity (fun n ↦ V.map n) reference)
      request mask unit
    (fun n x ↦ (V.normal n * V.clock n) • B.normalMotion reference (V.map n x))
    (fun n x ↦ V.clock n • B.action reference (V.map n x)) j

end Reference

/-! ## The raw reference output as a sum of native copies -/

section SupportLocal

variable {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow}
  (B : PhysicalSignedWave.PrimaryData U) (l : Layout)

/-- The normalized pulse at band `n` with the native clock of copy `k`. -/
noncomputable def referenceNativeUnit (j : Fin 2) (n : ℕ) (k : Frequency) (x : Cylinder) : ℝ^3 :=
  PrimaryPulseBounds.normalizedPulse ((B.pulse j).frame n)
    ((B.pulse j).lam n) ((B.pulse j).u n) ((B.pulse j).L n)
    ((B.coordinate n x).1, l.nativeClock n k x.1.2.2)

/-- On the support of a native copy mask, the periodized fundamental pulse is the native unit of
that copy. -/
theorem referenceUnit_eq_native (j : Fin 2) (n : ℕ) (k : Frequency) (x : Cylinder)
    (hk : l.nativeMask n k x.1.2.2 ≠ 0) :
    (periodizedPrimary B l).fundamental j n x = referenceNativeUnit B l j n k x := by
  change PrimaryPulseBounds.normalizedPulse _ _ _ _ (_, l.clock n x.1.2.2) = _
  rw [l.clock_eq_native n k x.1.2.2 hk]
  rfl

/-- The signed scalar of the unperiodized primary data. -/
noncomputable def referenceScalar (request : ℕ → Cylinder → Vec2) (j : Fin 2)
    (n : ℕ) (x : Cylinder) : ℝ :=
  SignedWaveUpdate.signedScalar B.strip B.matrix B.target request B.mask j n x

/-- The raw periodized output is the sum over native copies of mask, Gaussian, reference scalar and
native unit. -/
theorem reference_raw_eq_sum (request : ℕ → Cylinder → Vec2) (j : Fin 2) (n : ℕ) :
    (periodizedPrimary B l).raw request j n = fun x ↦
      ∑' k, l.nativeMask n k x.1.2.2 • (l.nativeGaussian n k x.1.2.2 •
        (referenceScalar B request j n x •
          CurlClassBounds.complexify (referenceNativeUnit B l j n k x))) := by
  funext x
  change l.gaussian n x.1.2.2 • ((periodizedPrimary B l).coefficients request j).amplitude n x = _
  rw [PhysicalSignedWave.PrimaryData.coefficients, coefficients_amplitude_at]
  have hs : SignedWaveUpdate.signedScalar (periodizedPrimary B l).strip
      (periodizedPrimary B l).matrix (periodizedPrimary B l).target request
      (periodizedPrimary B l).mask j n x = l.mask n x.1.2.2 * referenceScalar B request j n x :=
    signedScalar_mul_mask (D := Cylinder) B.strip B.matrix B.target request B.mask _ j n x
  rw [hs, mul_smul, ← l.gaussian_mask_sum]
  apply tsum_congr
  intro k
  by_cases hk : l.nativeMask n k x.1.2.2 = 0
  · simp only [hk, zero_smul, smul_zero]
  · rw [referenceUnit_eq_native B l j n k x hk]
    exact smul_comm _ _ _

end SupportLocal

end NavierStokes.SelectedPeriodizedSignedRealization
