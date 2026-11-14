/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Mean.Bounds.IncrementBounds
import NavierStokes.Torus.Harmonics.Fields.Basic
import NavierStokes.Mean.Updates.TemporalMeanUpdate
import NavierStokes.Mean.Updates.RankUpdate
import CAS.CEGA

/-!
# Fields and residuals of a correction state

A stage state of Definition 9.4 is stored as fields: the mean velocity and pressure
increments, the velocity oscillation with its pressure, and the base, Gaussian and alias errors
on the same space as the oscillation. The wave covariance `W_ab` of (8.1) is an angular
average, and the mean residuals `E_θ`, `E_z` and `D_r p_m - g_r` are the expressions of (8.3).
The pressure reconstruction and the five-row rank inverse of Section 8 act on these fields.

## Main definitions

* `Context`: the fixed operators, base and virtual sources shared by all stages.
* `State`: the fields of a correction state.
* `State.covariance`: the wave covariance of (8.1).
* `State.meanGoodResidual`: the mean residual minus the mean of the stored errors.
* `HarmonicBlock`: the harmonic coefficients of one label.
* `ReconstructionData`, `RankData`: the data of the pressure primitive and the rank inverse.

## Main results

* `rank_rows_on_patch`: the five rank rows hold where the base is the reserved background.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Definition 9.4: a correction state with the fields (9.7); Proposition 8.1: the mean residuals
  (8.3), with the covariance `W_ab` of (8.1).
-/

open NavierStokes.PressureStream (Lift)

noncomputable section

namespace NavierStokes.CorrectionState

open Set MeasureTheory MeanIncrementBounds WeightedClasses
open scoped BigOperators ContDiff

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Mean scalar fields, indexed by band and point, as in `MeanIncrementBounds`. -/
abbrev ScalarField (D : Type) := MeanIncrementBounds.Field D
/-- Symmetric-matrix-valued fields, as `3 × 3` arrays of scalar fields. -/
abbrev Tensor (D : Type) := Fin 3 → Fin 3 → ScalarField D

/-- Velocity oscillations: a vector field for each band on the lifted chart times the angle. -/
abbrev Oscillation (D : Type) := ℕ → (D × ℝ) → Fin 3 → ℝ
/-- Scalar oscillations, such as the oscillatory pressure, on the chart times the angle. -/
abbrev OscillatoryScalar (D : Type) := ℕ → (D × ℝ) → ℝ
/-- Vector-valued mean fields in cylindrical components `(r, θ, z)`. -/
abbrev MeanVector (D : Type) := ℕ → D → Fin 3 → ℝ

/-- Fixed data used by every correction stage. -/
structure Context (D : Type) where
  /-- The graph operators of the chart. -/
  operators : Operators D
  /-- The mean components of the fixed base field. -/
  base : Triple D
  /-- The virtual azimuthal source in `E_θ`. -/
  virtualTheta : ScalarField D
  /-- The virtual axial source in `E_z`. -/
  virtualAxial : ScalarField D

/-- The three additive errors of a state, stored as fields on the oscillation space. -/
structure ExcludedErrors (D : Type) where
  /-- The base error, which carries the base-flat error `E_B` of (5.41). -/
  base : Oscillation D
  /-- The Gaussian error of the wave stages. -/
  gaussian : Oscillation D
  /-- The alias error. -/
  aliasError : Oscillation D

namespace ExcludedErrors

/-- No excluded errors. -/
noncomputable def zero : ExcludedErrors D := ⟨0, 0, 0⟩

/-- Sum of the base, Gaussian and alias errors. -/
noncomputable def total (e : ExcludedErrors D) : Oscillation D :=
  e.base + e.gaussian + e.aliasError

/-- Componentwise sum of two error records. -/
noncomputable def add (e f : ExcludedErrors D) : ExcludedErrors D :=
  ⟨e.base + f.base, e.gaussian + f.gaussian, e.aliasError + f.aliasError⟩

end ExcludedErrors

/-- A velocity and pressure state on a lifted chart times the angular circle. -/
structure State (D : Type) where
  /-- The mean velocity increment in cylindrical components. -/
  mean : Triple D
  /-- The mean pressure increment. -/
  pressure : ScalarField D
  /-- The velocity oscillation. -/
  oscillation : Oscillation D
  /-- The oscillatory pressure. -/
  oscillatoryPressure : OscillatoryScalar D
  /-- The stored additive errors. -/
  errors : ExcludedErrors D

/-- The angular average `(2 π)⁻¹ ∫ θ in 0..2 π, f n (x, θ)`. -/
noncomputable def angularAverage (f : OscillatoryScalar D) : ScalarField D :=
  fun n x ↦ (∫ θ in (0 : ℝ)..2 * Real.pi, f n (x, θ)) / (2 * Real.pi)

/-- Angular average of the product `u_i v_j`, the bilinear form behind `W_ab` in (8.1). -/
noncomputable def bilinearCovariance (u v : Oscillation D) (i j : Fin 3) : ScalarField D :=
  angularAverage (fun n p ↦ u n p i * v n p j)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The angular average of an angle-independent field is the field itself. -/
theorem angularAverage_axisymmetric (f : ScalarField D) :
    angularAverage (fun n p ↦ f n p.1) = f := by cas

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Swapping the two fields and the two indices leaves the covariance unchanged. -/
theorem bilinearCovariance_comm (u v : Oscillation D) (i j : Fin 3) :
    bilinearCovariance u v i j = bilinearCovariance v u j i := by cas

namespace State

/-- The wave covariance `W_ab = ⟨w_a w_b⟩_θ` of the state's oscillation, as in (8.1). -/
noncomputable def covariance (s : State D) (i j : Fin 3) : ScalarField D :=
  bilinearCovariance s.oscillation s.oscillation i j

/-- Base plus mean plus oscillation: the full velocity `u` of (8.1) in cylindrical
components. -/
noncomputable def totalVelocity (s : State D) (c : Context D) : Oscillation D :=
  fun n p ↦ ![c.base.radial n p.1 + s.mean.radial n p.1 + s.oscillation n p 0,
    c.base.angular n p.1 + s.mean.angular n p.1 + s.oscillation n p 1,
    c.base.axial n p.1 + s.mean.axial n p.1 + s.oscillation n p 2]

/-- The total pressure increment, the mean pressure plus the oscillatory pressure. The fixed
base pressure is not included. -/
noncomputable def totalPressureIncrement (s : State D) : OscillatoryScalar D :=
  fun n p ↦ s.pressure n p.1 + s.oscillatoryPressure n p

/-- Azimuthal mean residual `E_θ` of (8.3), with the virtual azimuthal source of the context. -/
noncomputable def thetaResidual (s : State D) (c : Context D) : ScalarField D :=
  MeanIncrementBounds.thetaResidual c.operators c.base s.mean s.covariance c.virtualTheta

/-- Axial mean residual `E_z` of (8.3), including the mean pressure and the virtual axial source. -/
noncomputable def axialResidual (s : State D) (c : Context D) : ScalarField D :=
  MeanIncrementBounds.axialResidual c.operators c.base s.mean s.covariance
    s.pressure c.virtualAxial

/-- The radial pressure source `g_r` of (8.3). -/
noncomputable def gr (s : State D) (c : Context D) : ScalarField D :=
  MeanIncrementBounds.gr c.operators c.base s.mean s.covariance

/-- Radial mean residual `D_r p_m - g_r`. -/
noncomputable def radialResidual (s : State D) (c : Context D) : ScalarField D :=
  c.operators.dr s.pressure - s.gr c

/-- The three mean residuals `(radial, θ, z)` computed from the state, without the base error. -/
noncomputable def reducedMeanResidual (s : State D) (c : Context D) : MeanVector D :=
  fun n x ↦ ![s.radialResidual c n x, s.thetaResidual c n x, s.axialResidual c n x]

/-- Angular average of the stored base error, one entry for each cylindrical component. -/
noncomputable def meanBaseError (s : State D) : MeanVector D :=
  fun n x i ↦ angularAverage (fun k p ↦ s.errors.base k p i) n x

/-- The mean residual: the reduced residual of (8.3) plus the angular mean of the base error,
which carries the base-flat error `E_B` of (5.41). -/
noncomputable def meanResidual (s : State D) (c : Context D) : MeanVector D :=
  s.reducedMeanResidual c + s.meanBaseError

/-- Angular average of all stored excluded errors. -/
noncomputable def meanExcluded (s : State D) : MeanVector D :=
  fun n x i ↦ angularAverage (fun k p ↦ s.errors.total k p i) n x

/-- The good mean residual: the mean residual minus the angular mean of all stored errors. -/
noncomputable def meanGoodResidual (s : State D) (c : Context D) : MeanVector D :=
  s.meanResidual c - s.meanExcluded

/-- The state with the given mean, pressure, oscillation, oscillatory pressure and error
increments added. -/
noncomputable def addIncrement (s : State D) (m : Triple D) (p : ScalarField D)
    (u : Oscillation D) (q : OscillatoryScalar D) (e : ExcludedErrors D) : State D where
  mean := updated s.mean m
  pressure := s.pressure + p
  oscillation := s.oscillation + u
  oscillatoryPressure := s.oscillatoryPressure + q
  errors := s.errors.add e

/-- Replace one state's alias contribution while retaining all other accumulated aliases. -/
noncomputable def refreshAlias (aliasField : State D → Oscillation D) (old current : State D) :
    State D :=
  { current with errors := { current.errors with aliasError :=
      current.errors.aliasError + (aliasField current - aliasField old) } }

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Adding an increment adds its mean components and its oscillation to the full velocity. -/
theorem totalVelocity_addIncrement (s : State D) (c : Context D) (m : Triple D)
    (p : ScalarField D) (u : Oscillation D) (q : OscillatoryScalar D) (e : ExcludedErrors D) :
    (s.addIncrement m p u q e).totalVelocity c =
      fun n x ↦ s.totalVelocity c n x +
        ![m.radial n x.1, m.angular n x.1, m.axial n x.1] + u n x := by
  funext n x i
  fin_cases i <;> simp [totalVelocity, addIncrement, updated] <;> ring

end State

/-- The harmonic block of one label: velocity and pressure coefficients with the frequency, phase
and angular frequency of each band. -/
structure HarmonicBlock (D : Type) where
  /-- The harmonic coefficients of each velocity component. -/
  velocity : ℕ → Fin 3 → HarmonicFields.Coefficients D
  /-- The harmonic coefficients of the pressure. -/
  pressure : ℕ → HarmonicFields.Coefficients D
  /-- The fast frequency of each band. -/
  frequency : ℕ → ℝ
  /-- The phase of each band. -/
  phase : ℕ → D → ℝ
  /-- The angular frequency of each band. -/
  angularFrequency : ℕ → ℤ

namespace HarmonicBlock

/-- Real part of the harmonic velocity field of the block on each band. -/
noncomputable def oscillation (b : HarmonicBlock D) : Oscillation D :=
  fun n p i ↦ (HarmonicFields.field (b.velocity n i) (b.frequency n)
    (b.phase n) (b.angularFrequency n) p).re

/-- Real part of the harmonic pressure field of the block on each band. -/
noncomputable def oscillatoryPressure (b : HarmonicBlock D) : OscillatoryScalar D :=
  fun n p ↦ (HarmonicFields.field (b.pressure n) (b.frequency n)
    (b.phase n) (b.angularFrequency n) p).re

/-- Every velocity component and the pressure of the block have Fourier support in `[-N, N]`. -/
def BandLimited (b : HarmonicBlock D) (N : ℕ) : Prop :=
  (∀ n i, HarmonicFields.BandLimited (b.velocity n i) N) ∧
    ∀ n, HarmonicFields.BandLimited (b.pressure n) N

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Enlarging the permitted Fourier support preserves a block's bandwidth.
The same inclusion applies to every velocity component and to the pressure;
neither the coefficients nor their carrier frequency are changed. -/
theorem BandLimited.mono {b : HarmonicBlock D} {N M : ℕ}
    (hb : b.BandLimited N) (hNM : N ≤ M) : b.BandLimited M :=
  ⟨fun n i ↦ (hb.1 n i).mono hNM, fun n ↦ (hb.2 n).mono hNM⟩

/-- Bounds are on stripped, grouped, nonzero harmonic coefficients. -/
def WaveBounds (s : StripData D) (P : ℕ → D → ℝ) (α : ℝ)
    (b : HarmonicBlock D) : Prop :=
  ∀ (i : Fin 3) (j : ℤ), j ≠ 0 →
    WaveClass s P α (fun n x ↦ b.velocity n i j x)

end HarmonicBlock

/-- The sum of two blocks, keeping the carrier (frequency, phase and angular frequency) of the
first. -/
noncomputable def _root_.NavierStokes.HarmonicWaveInteraction.addBlock (a b : HarmonicBlock D) :
    HarmonicBlock D where
  velocity := fun n i ↦ a.velocity n i + b.velocity n i
  pressure := fun n ↦ a.pressure n + b.pressure n
  frequency := a.frequency
  phase := a.phase
  angularFrequency := a.angularFrequency

/-- The mean portion of the cumulative bounds after initialization. -/
structure CumulativeBounds (s : StripData D) (u : State D) : Prop where
  /-- The mean velocity satisfies the cumulative strip bounds. -/
  velocity : MeanIncrementBounds.CumulativeBounds s u.mean
  /-- The mean pressure belongs to the strip mean class of order nine tenths. -/
  pressure : MeanClass s (9 / 10) u.pressure

/-- Mean and pressure increments may have different exponents above the cumulative threshold. -/
theorem CumulativeBounds.of_increment {s : StripData D} {u v : State D} {m : Triple D}
    {H K : ℝ} (hu : CumulativeBounds s u) (hm : v.mean = updated u.mean m)
    (hi : IncrementBounds s H m) (hp : MeanClass s K (v.pressure - u.pressure))
    (hH : 9 / 10 ≤ H) (hK : 9 / 10 ≤ K) : CumulativeBounds s v := by
  refine ⟨?_, ?_⟩
  · rw [hm]
    exact cumulative_updated hu.velocity hi hH
  · have he : v.pressure = u.pressure + (v.pressure - u.pressure) := by abel
    rw [he]
    exact hu.pressure.add (hp.mono_exponent hK)

/-- The mean residual portion of (9.8), computed from the state fields. -/
structure MeanResidualBounds (s : StripData D) (σ : ℝ) (c : Context D)
    (u : State D) : Prop where
  /-- The angular good mean residual has bounds of order `1 + σ`. -/
  angular : MeanClass s (1 + σ) (fun n x ↦ u.meanGoodResidual c n x 1)
  /-- The axial good mean residual has bounds of order `1 + σ`. -/
  axial : MeanClass s (1 + σ) (fun n x ↦ u.meanGoodResidual c n x 2)

section Moments

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Radial moment of the full auxiliary torus mean. -/
noncomputable def radialMoment (k : ℕ) (f : ScalarField (Lift S)) : ScalarField S :=
  fun n p ↦ PressureStream.pressureMass (fun x ↦ x.1 ^ k * f n x) p

/-- The radial pressure defect `P = ∫ ⟨g_r⟩_Y dR` of (8.12). -/
noncomputable def pressureDefect (c : Context (Lift S))
    (u : State (Lift S)) : ScalarField S := radialMoment 0 (u.gr c)

/-- The azimuthal defect `J_θ` of (8.15): the `R²` moment of the azimuthal flux. -/
noncomputable def thetaDefect (c : Context (Lift S))
    (u : State (Lift S)) : ScalarField S :=
  radialMoment 2 (thetaAxial c.base u.mean + u.covariance 2 1)

/-- The axial defect `J_z` of (8.15): the `R` moment of the axial flux minus half the `R²`
moment of `g_r`. -/
noncomputable def axialDefect (c : Context (Lift S))
    (u : State (Lift S)) : ScalarField S :=
  radialMoment 1 (axialAxial c.base u.mean + u.covariance 2 2) -
    (1 / 2 : ℝ) • radialMoment 2 (u.gr c)

/-- The rows are ordered `(P, Jθ, Jz)`, as in `MeanRankUpdate`. -/
noncomputable def debt (c : Context (Lift S))
    (u : State (Lift S)) : ℕ → S → Fin 3 → ℝ :=
  fun n x ↦ ![pressureDefect c u n x, thetaDefect c u n x, axialDefect c u n x]

/-- The three defects `(P, J_θ, J_z)` have order `1 + σ`, the defect part of (9.8). -/
def DefectBounds (s : StripData S) (σ : ℝ) (c : Context (Lift S))
    (u : State (Lift S)) : Prop :=
  ∀ i : Fin 3, UnweightedClass s (1 + σ) (fun n x ↦ debt c u n x i)

end Moments

/-- Geometry of the compact shifted pressure/stream primitive. -/
structure ReconstructionData where
  /-- The exponent of the radial pullback. -/
  exponent : ℝ
  /-- The inner radius of the primitive. -/
  inner : ℝ
  /-- The outer radius of the primitive. -/
  outer : ℝ
  /-- The radial primitive annulus has strictly ordered inner and outer radii. -/
  inner_lt_outer : inner < outer
  /-- The radial frequency of each band. -/
  frequency : ℕ → ℝ
  /-- The radial direction of the primitive in the slow plane. -/
  radialDirection : Plane

section Fields

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Explicit graph operators with the pressure primitive's radial direction. -/
noncomputable def graphOperators (r : ReconstructionData) (epsilon fast : ℕ → ℝ)
    (axial slowTime : S × Plane) (temporal : Plane) :
    MeanIncrementBounds.Operators (Lift S) where
  epsilon := epsilon
  radialFrequency := r.frequency
  fastCoefficient := fast
  radius := Prod.fst
  radialProfile := fun x ↦ RadialPullback.radialJacobian r.exponent x.1
  eR := (1, (0, 0))
  eZ := (0, axial)
  eT := (0, slowTime)
  vR := (0, (0, r.radialDirection))
  vT := (0, (0, temporal))

/-- The radial derivative of the graph operators is the graph derivative along the radial
direction of the pressure primitive. -/
theorem graphOperators_dr (r : ReconstructionData) (epsilon fast : ℕ → ℝ)
    (axial slowTime : S × Plane) (temporal : Plane)
    (f : ScalarField (Lift S)) (n : ℕ) (x : Lift S) :
    (graphOperators r epsilon fast axial slowTime temporal).dr f n x =
      PressureStream.graphDr (PressureStream.physicalSpeed r.exponent (r.frequency n))
        (0, r.radialDirection) (f n) x := by
  have he : ((1 : ℝ), ((0 : S), (0 : Plane))) +
      (r.frequency n * RadialPullback.radialJacobian r.exponent x.1) •
        ((0 : ℝ), ((0 : S), r.radialDirection)) =
      PressureStream.radialVector (PressureStream.physicalSpeed r.exponent (r.frequency n))
        ((0 : S), r.radialDirection) x := by
    simp [PressureStream.radialVector, PressureStream.physicalSpeed, mul_comm]
  rw [PressureStream.graphDr, ← he, map_add, map_smul]
  simp [graphOperators, MeanIncrementBounds.Operators.dr, WeightedClasses.graphDerivative,
    smul_eq_mul, mul_assoc]

/-- The axial derivative of the graph operators is the graph derivative along `ε · axial`. -/
theorem graphOperators_dz (r : ReconstructionData) (epsilon fast : ℕ → ℝ)
    (axial slowTime : S × Plane) (temporal : Plane)
    (f : ScalarField (Lift S)) (n : ℕ) (x : Lift S) :
    (graphOperators r epsilon fast axial slowTime temporal).dz f n x =
      PressureStream.graphDz (epsilon n • axial) (f n) x := by
  have he : ((0 : ℝ), epsilon n • axial) = epsilon n • ((0 : ℝ), axial) := by simp
  change epsilon n * fderiv ℝ (f n) x (0, axial) =
    fderiv ℝ (f n) x (0, epsilon n • axial)
  rw [he, map_smul]
  rfl

end Fields

/-- The data of the five-row inverse: the background exponent, the normalized radial interval,
and the length, velocity and background amplitude, which may depend on the band and the slow
variables. -/
structure RankData (S : Type) where
  /-- The exponent of the power-law background (8.24). -/
  lambda : ℝ
  /-- The inner endpoint of the normalized radial interval. -/
  inner : ℝ
  /-- The outer endpoint of the normalized radial interval. -/
  outer : ℝ
  /-- The physical length scale `ℓ`. -/
  length : ℕ → S → ℝ
  /-- The physical velocity scale `U`. -/
  velocity : ℕ → S → ℝ
  /-- The amplitude `C` of the power-law background. -/
  coefficient : ℕ → S → ℝ

section Rank

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Azimuthal increment of the five-row inverse for the current defects on band `n`. -/
noncomputable def rankAngular (r : RankData S) (c : Context (Lift S))
    (u : State (Lift S)) (n : ℕ) : ℝ × S → ℝ :=
  MeanRankUpdate.angularFamily r.lambda r.inner r.outer (r.length n) (r.velocity n)
    (r.coefficient n) (debt c u n)

/-- Desired axial increment `γ_d` of the five-row inverse for the current defects on band `n`. -/
noncomputable def rankDesiredAxial (r : RankData S) (c : Context (Lift S))
    (u : State (Lift S)) (n : ℕ) : ℝ × S → ℝ :=
  MeanRankUpdate.desiredAxialFamily r.lambda r.inner r.outer (r.length n) (r.velocity n)
    (r.coefficient n) (debt c u n)

/-- The model five rows hold for the prescribed background with the current defects. -/
theorem rank_model_rows (r : RankData S) (c : Context (Lift S)) (u : State (Lift S))
    (n : ℕ) (x : S) (hlam : 0 < r.lambda) (hC : r.coefficient n x ≠ 0)
    (ha : 0 < r.inner) (hab : r.inner < r.outer) (hell : 0 < r.length n x)
    (hU : r.velocity n x ≠ 0) :
    FiveRowRank.FiveRows
      (MeanRankUpdate.background r.lambda (r.coefficient n x) (r.length n x) (r.velocity n x))
      (fun _ ↦ 0) (debt c u n x)
      (fun R ↦ rankAngular r c u n (R, x))
      (fun R ↦ rankDesiredAxial r c u n (R, x)) :=
  MeanRankUpdate.physical_five_rows hlam hC ha hab hell hU (debt c u n x)

/-- The linear rows hold for the base whenever it agrees with the
prescribed background on the support of the constructed bumps. -/
theorem rank_rows_on_patch (r : RankData S) (c : Context (Lift S)) (u : State (Lift S))
    (n : ℕ) (x : S) (Y : Plane)
    (hlam : 0 < r.lambda) (hC : r.coefficient n x ≠ 0)
    (ha : 0 < r.inner) (hab : r.inner < r.outer) (hell : 0 < r.length n x)
    (hU : r.velocity n x ≠ 0)
    (hV : ∀ R ∈ Ioo (r.length n x * r.inner) (r.length n x * r.outer),
      c.base.angular n (R, (x, Y)) =
        MeanRankUpdate.background r.lambda (r.coefficient n x) (r.length n x) (r.velocity n x) R)
    (hG : ∀ R ∈ Ioo (r.length n x * r.inner) (r.length n x * r.outer),
      c.base.axial n (R, (x, Y)) = 0) :
    FiveRowRank.FiveRows (fun R ↦ c.base.angular n (R, (x, Y)))
      (fun R ↦ c.base.axial n (R, (x, Y))) (debt c u n x)
      (fun R ↦ rankAngular r c u n (R, x))
      (fun R ↦ rankDesiredAxial r c u n (R, x)) :=
  MeanRankUpdate.physical_rows_on_patch hlam hC ha hab hell hU (debt c u n x) _ _ hV hG

end Rank

end NavierStokes.CorrectionState
