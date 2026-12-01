/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Histories.Basic
import NavierStokes.Profiles.Similarity.Profile
import NavierStokes.Profiles.Residual.Leading.Divergence
import NavierStokes.Profiles.Residual.SlowExpansion
import Mathlib.Analysis.SpecialFunctions.Sqrt
import CAS.CEGA

/-!
# The leading stress and its divergence

The angular and axial stress coefficients, the `rθ` and `rz` components of the stress `T₀` of
(4.11), are built from the regular lag primitives of `ProfileHistories`. The axial divergence
identity holds, the inviscid transport coefficients are identified with the lag sources, and the
similarity scaling pulls the stress back to physical variables, as in the proof of
Proposition 4.2.

## Main definitions

* `theta`, `axial`: the `rθ` and `rz` components of the stress `T₀` of (4.11).
* `sourceTheta`, `sourceAxial`: the lag sources `S_q` and `S_n` of (4.9).
* `radialDivergence`: the cylindrical radial divergence in the coordinate `s = r²/2`.

## Main results

* `theta_transport_coefficient`, `axial_transport_coefficient`: the inviscid residual
  coefficients in terms of the lag sources.
* `radialDivergence_pullback`: the physical stress scaling gives the profile divergence.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 4.2 and equation (4.11): the stress coefficients and their radial divergence.
-/

noncomputable section

namespace NavierStokes.LeadingStress

open ProfileHistories
open SimilarityProfile (partialX partialEta pullback inner)
open CoordinateAlgebra (A L)
open scoped Topology ContDiff

variable {Ω : RadialDomain} (P : Profiles Ω)

/-- The angular source `S_q`; `Profiles.angularSource` is `H S_q`. -/
noncomputable def sourceTheta (h : ℝ) (w : Point) : ℝ :=
  P.angularSource h w / P.H w

/-- The axial source `S_n`. -/
noncomputable def sourceAxial (h : ℝ) (w : Point) : ℝ := P.axialSource h w

/-- The coefficient of the angular radial stress, the `rθ` component of `T₀` in (4.11). -/
noncomputable def theta (h : ℝ) (w : Point) : ℝ :=
  P.f w * w.1 * P.angularLag h w / L h w.2 + 2 * w.1 * partialX P.f w

/-- The coefficient of the axial radial stress, the `rz` component of `T₀` in (4.11). -/
noncomputable def axial (h : ℝ) (w : Point) : ℝ :=
  Real.sqrt (2 * w.1) * (partialX P.U w + P.axialLag h w / (2 * L h w.2))

/-- The angular slope `-2 X ∂_X f / f`. -/
noncomputable def slopeA (w : Point) : ℝ := -2 * w.1 * partialX P.f w / P.f w
/-- The axial slope `2 X ∂_X U / E`. -/
noncomputable def slopeB (w : Point) : ℝ := 2 * w.1 * partialX P.U w / P.E w

/-- The angular stress coefficient is `f` times the lag minus the angular slope. -/
theorem theta_eq_lag_minus_slope (h : ℝ) {w : Point} (hf : P.f w ≠ 0) :
    theta P h w = P.f w * (w.1 * P.angularLag h w / L h w.2 - slopeA P w) := by cas

/-- For positive `X` the axial stress coefficient is `f` times the lag plus the axial slope. -/
theorem axial_eq_lag_plus_slope (h : ℝ) {w : Point} (hX : 0 < w.1)
    (hf : P.f w ≠ 0) :
    axial P h w = P.f w *
      (w.1 * P.axialLag h w / (L h w.2 * P.E w) + slopeB P w) := by
  have hr : Real.sqrt (2 * w.1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hr2 : Real.sqrt (2 * w.1) ^ 2 = 2 * w.1 := Real.sq_sqrt (by positivity)
  unfold axial slopeB Profiles.E
  generalize Real.sqrt (2 * w.1) = r at *
  by_cases hL : L h w.2 = 0
  · simp only [hL, mul_zero, zero_mul, div_zero, add_zero, zero_add]
    field_simp
    linear_combination partialX P.U w * hr2
  · field_simp
    linear_combination (2 * L h w.2 * partialX P.U w + P.axialLag h w) * hr2

/-- `partialX f` is the derivative of the radial slice. -/
theorem partialX_hasDerivAt {f : Field} {w : Point} (hf : DifferentiableAt ℝ f w) :
    HasDerivAt (fun x ↦ f (x, w.2)) (partialX f w) w.1 := by
  exact hf.hasFDerivAt.comp_hasDerivAt w.1
    ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))

/-- The radial derivative of `H = 2 X f`. -/
private theorem partialX_H {w : Point} (hw : w ∈ Ω.carrier) :
    partialX P.H w = 2 * P.f w + 2 * w.1 * partialX P.f w := by
  have hf := partialX_hasDerivAt (P.f_smooth.differentiableOn (by simp) w hw
    |>.differentiableAt (Ω.isOpen.mem_nhds hw))
  have hH := partialX_hasDerivAt (P.H_smooth.differentiableOn (by simp) w hw
    |>.differentiableAt (Ω.isOpen.mem_nhds hw))
  have hd := ((hasDerivAt_id w.1).const_mul 2).mul hf
  exact (hH.unique hd).trans (by simp)

/-- The angular stress coefficient is smooth away from the axis and the zeros of `f` and `L`. -/
theorem theta_smoothAt (h : ℝ) {w : Point} (hw : w ∈ Ω.carrier)
    (hX : w.1 ≠ 0) (hf : P.f w ≠ 0) (hL : L h w.2 ≠ 0) :
    ContDiffAt ℝ ∞ (theta P h) w := by
  have hff := P.f_smooth.contDiffAt (Ω.isOpen.mem_nhds hw)
  have hfx : ContDiffAt ℝ ∞ (partialX P.f) w :=
    (radialPartial_smooth Ω P.f_smooth).contDiffAt (Ω.isOpen.mem_nhds hw)
  have hq := P.angularLag_smoothAt h hw hX (P.H_ne_zero hX hf)
  have hl : ContDiffAt ℝ ∞ (fun v : Point ↦ L h v.2) w :=
    contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_snd.pow 2))
  exact ((((hff.mul contDiffAt_fst).mul hq).div hl hL).add
    ((contDiffAt_const.mul contDiffAt_fst).mul hfx))

/-- The axial stress coefficient is smooth away from the axis and the zeros of `L`. -/
theorem axial_smoothAt (h : ℝ) {w : Point} (hw : w ∈ Ω.carrier)
    (hX : w.1 ≠ 0) (hL : L h w.2 ≠ 0) :
    ContDiffAt ℝ ∞ (axial P h) w := by
  have hux : ContDiffAt ℝ ∞ (partialX P.U) w :=
    (radialPartial_smooth Ω P.U_smooth).contDiffAt (Ω.isOpen.mem_nhds hw)
  have hn := P.axialLag_smoothAt h hw hX
  have hl : ContDiffAt ℝ ∞ (fun v : Point ↦ 2 * L h v.2) w :=
    contDiffAt_const.mul (contDiffAt_const.sub
      (contDiffAt_const.mul (contDiffAt_snd.pow 2)))
  exact ((contDiffAt_const.mul contDiffAt_fst).sqrt (mul_ne_zero (by norm_num) hX)).mul
    (hux.add (hn.div hl (mul_ne_zero (by norm_num) hL)))

/-- The coefficient of the angular inviscid residual is the negative lag source. -/
theorem theta_transport_coefficient (h : ℝ) {w : Point} (hw : w ∈ Ω.carrier)
    (hX : w.1 ≠ 0) (hf : P.f w ≠ 0) (hL : L h w.2 ≠ 0) :
    SimilarityProfile.T h (-A h - 1 / 2) P.f w +
        SlowDivergence.radialFlux h 0 P.U w * (partialX P.f w + P.f w / w.1) +
        P.U w * SimilarityProfile.Z h (-A h - 1 / 2) P.f w =
      -P.f w * sourceTheta P h w / L h w.2 := by
  have hHx : radialPartial P.H w = 2 * P.f w + 2 * w.1 * partialX P.f w :=
    partialX_H P hw
  unfold sourceTheta Profiles.angularSource StressAlgebra.angularSource
  rw [hHx, P.parameterPartial_H hw, P.W_formula h hw]
  dsimp [SimilarityProfile.T, SimilarityProfile.Z, CoordinateAlgebra.timeCoeff,
    CoordinateAlgebra.axialCoeff, SlowDivergence.radialFlux, Profiles.H, Profiles.Ubar,
    CoordinateAlgebra.A, CoordinateAlgebra.D, StressAlgebra.axialExponent,
    StressAlgebra.coordinateFactor, CoordinateAlgebra.d, partialX, partialEta,
    radialPartial, parameterPartial]
  field_simp ; ring

/-- The axial inviscid residual includes the derivative of the constructed pressure. -/
theorem axial_transport_coefficient (h : ℝ) {w : Point} (hw : w ∈ Ω.carrier)
    (hL : L h w.2 ≠ 0) :
    SimilarityProfile.T h (-A h) P.U w +
        SlowDivergence.radialFlux h 0 P.U w * partialX P.U w +
        P.U w * SimilarityProfile.Z h (-A h) P.U w +
        SimilarityProfile.Z h (-2 * A h) P.pressure w =
      -sourceAxial P h w / L h w.2 := by
  have hπ : partialX P.pressure w = P.f w ^ 2 := P.radialPartial_pressure hw
  unfold sourceAxial Profiles.axialSource StressAlgebra.axialSource
  dsimp [SimilarityProfile.T, SimilarityProfile.Z, CoordinateAlgebra.timeCoeff,
    CoordinateAlgebra.axialCoeff]
  rw [hπ, P.W_formula h hw]
  dsimp [SlowDivergence.radialFlux, Profiles.Ubar, CoordinateAlgebra.A, CoordinateAlgebra.D,
    StressAlgebra.axialExponent, StressAlgebra.velocityExponent, StressAlgebra.coordinateFactor,
    CoordinateAlgebra.d, partialX, partialEta, radialPartial, parameterPartial]
  field_simp ; ring

/-- Cylindrical radial divergence `(∂r + k/r)S`, in the regular coordinate `s=r²/2`. -/
noncomputable def radialDivergence (k : ℝ) (S : SimilarityProfile.PhysicalProfile)
    (p : SimilarityProfile.PhysicalPoint) : ℝ :=
  Real.sqrt (2 * p.2.1) * SimilarityProfile.partialS S p +
    k * S p / Real.sqrt (2 * p.2.1)

/-- The physical radius in terms of the similarity factor `q` and the inner radius. -/
private theorem physical_radius {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : SimilarityProfile.PhysicalPoint} (hp : p.1 < 1) :
    Real.sqrt (2 * p.2.1) = SimilarityProfile.q h p ^ (1 / (2 : ℝ)) *
      Real.sqrt (2 * (inner h p).1) := by
  rw [← SlowExpansionResidual.q_mul_X hh hh1 hp,
    show 2 * (SimilarityProfile.q h p * (inner h p).1) =
      SimilarityProfile.q h p * (2 * (inner h p).1) by ring,
    Real.sqrt_mul (SimilarityProfile.q_pos hh hh1 hp).le, Real.sqrt_eq_rpow]

/-- The physical stress scaling produces exactly the cylindrical profile divergence. -/
theorem radialDivergence_pullback {h b : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (k : ℝ) {S : Field} {p : SimilarityProfile.PhysicalPoint} (hp : p.1 < 1)
    (hS : DifferentiableAt ℝ S (inner h p)) :
    radialDivergence k (pullback h b S) p = SimilarityProfile.q h p ^ (b - 1 / 2) *
      (Real.sqrt (2 * (inner h p).1) * partialX S (inner h p) +
        k * S (inner h p) / Real.sqrt (2 * (inner h p).1)) := by
  have hq := SimilarityProfile.q_pos hh hh1 hp
  have hprod : SimilarityProfile.q h p ^ (1 / (2 : ℝ)) *
      SimilarityProfile.q h p ^ (b - 1) = SimilarityProfile.q h p ^ (b - 1 / 2) := by cas
  have hdiv : SimilarityProfile.q h p ^ b / SimilarityProfile.q h p ^ (1 / (2 : ℝ)) =
      SimilarityProfile.q h p ^ (b - 1 / 2) := (Real.rpow_sub hq _ _).symm
  unfold radialDivergence
  rw [SimilarityProfile.partialS_pullback hh hh1 hp hS, physical_radius hh hh1 hp]
  unfold pullback
  calc
    _ = (SimilarityProfile.q h p ^ (1 / (2 : ℝ)) * SimilarityProfile.q h p ^ (b - 1)) *
        (Real.sqrt (2 * (inner h p).1) * partialX S (inner h p)) +
        (SimilarityProfile.q h p ^ b / SimilarityProfile.q h p ^ (1 / (2 : ℝ))) *
          (k * S (inner h p) / Real.sqrt (2 * (inner h p).1)) := by ring
    _ = _ := by rw [hprod, hdiv]; ring

/-- The physical radius times `q ^ b` in terms of the inner radius. -/
theorem radius_mul_rpow {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (b : ℝ) {p : SimilarityProfile.PhysicalPoint} (hp : p.1 < 1) :
    Real.sqrt (2 * p.2.1) * SimilarityProfile.q h p ^ b =
      SimilarityProfile.q h p ^ (b + 1 / 2) * Real.sqrt (2 * (inner h p).1) := by
  rw [physical_radius hh hh1 hp]
  calc
    _ = (SimilarityProfile.q h p ^ (1 / (2 : ℝ)) * SimilarityProfile.q h p ^ b) *
        Real.sqrt (2 * (inner h p).1) := by ring
    _ = _ := by rw [← Real.rpow_add (SimilarityProfile.q_pos hh hh1 hp), add_comm]

/-- Off the axis the inner point has positive `X`. -/
theorem inner_X_pos {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : SimilarityProfile.PhysicalPoint} (hp : p.1 < 1) (hs : 0 < p.2.1) :
    0 < (inner h p).1 := div_pos hs (SimilarityProfile.q_pos hh hh1 hp)

end NavierStokes.LeadingStress
