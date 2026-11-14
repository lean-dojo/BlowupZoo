/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Mean.Packets.Data.Provider
public import Euler.Analysis.Lp.Smooth.Coefficient.Continuity
public import Euler.Mean.Reconstruction.OrbitSmoothL2Field

/-!
# Closure properties of admissible mean forcing

Admissible forcing is closed under finite sums, bounded linear maps and spatial directional
derivatives, and every witness consists of smooth fields and their continuous L² jets. Sobolev
evaluation bounds one smooth L² factor in sup norm, so finite-dimensional bilinear products are
admissible as well. Finally the solved mean fields, their time derivatives and pressure forces
are admissible, which lets the §3.5 recursion feed each `B_p` into later forces.

## Main definitions

* `Forcing.map`: admissible forcing under a bounded linear map.
* `Forcing.multiply`: admissible forcing times a bounded smooth coefficient.
* `Forcing.vectorForcing`: the output velocity as admissible forcing.
* `Forcing.pressureForceForcing`: the output pressure force as admissible forcing.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

section

noncomputable section

namespace Euler.MeanPacketProvider

open Set MeasureTheory ContinuousLinearMap EulerMeanSolenoidal EulerLpTranslation
  EulerLpTranslation.SmoothL2Field Euler.PacketProfileRecursion
open scoped ContDiff

namespace Forcing

variable {D : Data} {raw raw' : VectorField}

/-- Admissible forcing from smooth slices with continuous L² jets; the path is the zeroth jet. -/
def ofSlices (A : ℝ → SmoothL2Field ℝ^3)
    (hA : ∀ n, Continuous (fun t : Icc (0 : ℝ) D.T ↦ (A t).jetLp n))
    (heq : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(x,θ)) = (A t).field x) : Forcing D raw where
  slices := A
  jets_continuous := hA
  path := ⟨fun t ↦ (A t).toLp, continuous_toLp (fun t : Icc (0 : ℝ) D.T ↦ A t) (hA 0)⟩
  path_eq _ := rfl
  raw_eq := heq

/-- Applying a bounded linear map preserves every L² jet. -/
def map (G : Forcing D raw) (L : ℝ^3 →L[ℝ] ℝ^3) : Forcing D (fun z ↦ L (raw z)) :=
  ofSlices (fun t ↦ mapField L (G.slices t))
    (continuous_jetLp_mapField L (fun t : Icc (0 : ℝ) D.T ↦ G.slices t) G.jets_continuous)
    (fun t x θ ↦ by simp only [G.raw_eq t x θ, mapField_field])

/-- Admissible forcings are closed under scalar multiplication. -/
def smul (G : Forcing D raw) (c : ℝ) : Forcing D (c • raw) :=
  G.map (c • ContinuousLinearMap.id ℝ ℝ^3)

end Forcing

end Euler.MeanPacketProvider

end

end

section

/-! ## Multiplication closure of admissible mean forcing -/

noncomputable section

namespace Euler.MeanPacketProvider.Forcing

open Set Euler.PacketProfileRecursion Euler.LpSmoothCoefficientProduct

variable {D : Data} {raw : VectorField}

/-- Multiplying the raw field by a bounded smooth coefficient path
preserves all L² spatial jets and their time continuity. -/
def multiply (G : Forcing D raw) (A : SmoothTimeField (Icc (0 : ℝ) D.T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)) :
    Forcing D (fun z ↦ A.field (D.clamp z.1) z.2.1 (raw z)) :=
  ofSlices (fun r ↦ product A (D.clamp r) (G.slices r))
    (fun n ↦ by
      simpa only [Data.clamp_coe] using continuous_product_jet A
        (fun t : Icc (0 : ℝ) D.T ↦ G.slices t) G.jets_continuous n)
    (fun t x θ ↦ by rw [G.raw_eq t x θ]; rfl)

end Euler.MeanPacketProvider.Forcing

end

end

section

/-!
## Nonlinear closure of admissible mean forcing

Sobolev evaluation gives bounded coefficients from one smooth `L²` factor, so
finite-dimensional bilinear products preserve the spatial `L²` jets and their time
continuity.
-/

noncomputable section

namespace Euler.MeanPacketProvider

open Set ContinuousLinearMap Euler.PacketProfileRecursion

namespace Forcing

variable {D : Data} {raw raw' : VectorField}

/-- Admissibility depends only on the raw field on the time interval. -/
def congr (G : Forcing D raw)
    (heq : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw' (t, (x, θ)) = raw (t, (x, θ))) : Forcing D raw' where
  slices := G.slices
  jets_continuous := G.jets_continuous
  path := G.path
  path_eq := G.path_eq
  raw_eq t x θ := (heq t x θ).trans (G.raw_eq t x θ)

end Forcing

end Euler.MeanPacketProvider

end

end

section

/-!
## Solved mean fields are admissible forcing

The continuous `L²` solution path and its spatial translation orbit give the smooth
`L²` slices required of forcing. The same holds for its time derivative and pressure
force.
-/

noncomputable section

namespace Euler.MeanPacketProvider

open Set MeasureTheory EulerMeanSolenoidal Euler.MeanSmoothRepresentative
  Euler.MeanTimeContinuousTranslation Euler.MeanScalarPressure Euler.PacketProfileRecursion
open scoped ContDiff

namespace Forcing

variable {D : Data} {raw : VectorField}

/-- Admissible forcing from an L² path with a smooth translation orbit. -/
@[expose] def ofOrbitPath (p : C(Icc (0 : ℝ) D.T, L2))
    (hp : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation D.T a p))
    (heq : ∀ (t : Icc (0 : ℝ) D.T) x θ,
      raw (t,(x,θ)) = representative (p t) (pathTranslation_evaluation_contDiff D.T p hp t) x) :
    Forcing D raw where
  slices t :=
      smoothL2Field (p (D.clamp t)) (pathTranslation_evaluation_contDiff D.T p hp (D.clamp t))
  jets_continuous n := by
    simpa only [Data.clamp_coe] using smoothL2Field_path_jet_continuous D.T p hp n
  path := p
  path_eq t := by
    rw [Data.clamp_coe, smoothL2Field_toLp]
  raw_eq t x θ := by
    simpa only [Data.clamp_coe, smoothL2Field_field] using heq t x θ

/-- The velocity `B` returned by the mean solver is admissible forcing. -/
@[expose] def vectorForcing (G : Forcing D raw) : Forcing D G.vector :=
  ofOrbitPath G.velocityPath G.velocityPath_orbit (fun t x θ ↦ by
    simp only [vector, pathRepresentative, Data.clamp_coe])

/-- The time derivative `B_t` is admissible forcing. -/
@[expose] def vectorDerivativeForcing (G : Forcing D raw) : Forcing D G.vectorDerivative :=
  ofOrbitPath G.derivativePath G.derivativePath_orbit (fun t x θ ↦ by
    simp only [vectorDerivative, pathRepresentative, Data.clamp_coe])

/-- The pressure force of the mean solution, as a raw cylinder field. -/
@[expose] def pressureForce (G : Forcing D raw) : VectorField := fun z ↦
  pathRepresentative D.T G.pressureForcePath G.pressureForcePath_orbit (D.clamp z.1) z.2.1

/-- The pressure force `dq̄ = f - B_t - M B` is admissible forcing. -/
@[expose] def pressureForceForcing (G : Forcing D raw) : Forcing D G.pressureForce :=
  ofOrbitPath G.pressureForcePath G.pressureForcePath_orbit (fun t x θ ↦ by
    simp only [pressureForce, pathRepresentative, Data.clamp_coe])

end Forcing

end Euler.MeanPacketProvider

end

end
