/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Histories.Basic
public import NavierStokes.Profiles.Similarity.Profile

/-!
# The radial flux of a positive-order axial profile

At positive order `n` the axial coefficient `U` determines the radial velocity coefficient through
`∂_X V = -Z_{-A,n} U` (paper (5.2)), and (5.15) writes `V` as a radial integral. Expressed through
the radial average `average U` of `ProfileHistories`, that integral gives a closed formula for the
flux.

## Main definitions

* `radialFlux`: the positive-order radial flux of an axial profile.

## Main results

* `radialFlux_div_radial`, `radialFlux_eq_histories`: `radialFlux / X` has no hidden division
  by `X`.
* `radialFlux_smoothAt`: the flux is smooth wherever the similarity denominator `L h η` is
  nonzero.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 5.1: equation (5.2), with `V_n` the radial integral of (5.15).
-/

public section

noncomputable section

namespace NavierStokes.SlowDivergence

open Set Filter MeasureTheory
open scoped Topology ContDiff
open ProfileHistories

/-- The positive-order radial flux of an axial profile `U`, with order increment `lam`:
`X / L(η) · (2η U - 2η (D + lam) ⟨U⟩ - d(η) ∂_η ⟨U⟩)`, where `⟨U⟩` is the radial
average of `U` over `[0, X]`. -/
def radialFlux (h lam : ℝ) (U : Field) (p : Point) : ℝ :=
  p.1 / CoordinateAlgebra.L h p.2 *
    (2 * p.2 * U p - 2 * p.2 * (CoordinateAlgebra.D h + lam) * average U p -
      CoordinateAlgebra.d p.2 * SimilarityProfile.partialEta (average U) p)

/-- Dividing the radial flux by `X ≠ 0` cancels the leading factor `X`. -/
theorem radialFlux_div_radial (h lam : ℝ) (U : Field) {p : Point} (hX : p.1 ≠ 0) :
    radialFlux h lam U p / p.1 = (CoordinateAlgebra.L h p.2)⁻¹ *
      (2 * p.2 * U p - 2 * p.2 * (CoordinateAlgebra.D h + lam) * average U p -
        CoordinateAlgebra.d p.2 * SimilarityProfile.partialEta (average U) p) := by cas

/-- The same flux through radial primitives instead of averages: every division by
`X` disappears, so the formula can be differentiated at the axis. -/
theorem radialFlux_eq_histories (Ω : RadialDomain) {U : Field}
    (hU : ContDiffOn ℝ ∞ U Ω.carrier) (h lam : ℝ) {p : Point} (hp : p ∈ Ω.carrier) :
    radialFlux h lam U p =
      (2 * p.2 * (p.1 * U p) -
        2 * p.2 * (CoordinateAlgebra.D h + lam) * primitive U p -
          CoordinateAlgebra.d p.2 * primitive (parameterPartial U) p) /
            CoordinateAlgebra.L h p.2 := by
  have hη : SimilarityProfile.partialEta (average U) p = average (parameterPartial U) p :=
    parameterPartial_average Ω hU hp
  simp only [radialFlux, hη, primitive_eq_mul_average, div_eq_mul_inv]
  ring

/-- The radial flux of a smooth profile is smooth at every point where the similarity
denominator `L h η` does not vanish. -/
theorem radialFlux_smoothAt (Ω : RadialDomain) {U : Field}
    (hU : ContDiffOn ℝ ∞ U Ω.carrier) (h lam : ℝ) {p : Point} (hp : p ∈ Ω.carrier)
    (hL : CoordinateAlgebra.L h p.2 ≠ 0) : ContDiffAt ℝ ∞ (radialFlux h lam U) p := by
  have hu := hU.contDiffAt (Ω.isOpen.mem_nhds hp)
  have ha := (average_smooth Ω hU).contDiffAt (Ω.isOpen.mem_nhds hp)
  have hη := (parameterPartial_smooth Ω (average_smooth Ω hU)).contDiffAt (Ω.isOpen.mem_nhds hp)
  exact (contDiffAt_fst.div
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_snd.pow 2))) hL).mul
      ((((contDiffAt_const.mul contDiffAt_snd).mul hu).sub
        (((contDiffAt_const.mul contDiffAt_snd).mul contDiffAt_const).mul ha)).sub
          ((contDiffAt_const.sub (contDiffAt_snd.pow 2)).mul hη))

end NavierStokes.SlowDivergence

end
