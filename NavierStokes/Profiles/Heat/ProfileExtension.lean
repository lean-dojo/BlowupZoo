/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Radial.HeatProfile
public import NavierStokes.Analysis.Extensions.BorelExtension
public import NavierStokes.Analysis.Extensions.EndpointExtension
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# A smooth extension of the radial heat profile

Lemma A.6 uses the heat factor `H(Z) = Γ(a)⁻¹ ∫₀^∞ e^{-v} v^{a-1} (1 + Zv)^{1-a} dv` of
(A.32), with `a = 1 + h`, which is smooth up to `Z = 0` from the right with the one-sided
derivatives (A.34), (A.35). For fixed `a > 1` those right jets at zero are realized on the
negative side by a Borel series, and gluing the two branches gives a smooth function on `ℝ` that
equals `profile a` on `[0, ∞)` and has every derivative bounded on the whole line. The rescaled
profiles in `ν` and in `η` are then smooth across `η = ±1`, which is the closed-interval
smoothness in `η` stated in Lemma A.6.

## Main definitions

* `endpointJet`: the right jets of the heat factor at zero.
* `leftBranch`: a Borel series with these jets on the negative side.
* `extension`: the glued smooth extension of the heat factor to `ℝ`.
* `scaledProfile`, `physicalProfile`: `extension a (2 ν / X)` and its value at `ν = 1 - η ^ 2`.

## Main results

* `extension_contDiff`, `extension_eq_profile`: the extension is smooth and equals the heat
  factor on `[0, ∞)`.
* `extension_derivative_bound`: every derivative of the extension is bounded on `ℝ`.
* `physicalProfile_contDiffOn`: the physical profile is smooth across `η = ±1`.

## Implementation notes

The paper obtains this smoothness from the one-sided derivatives of `H` at `Z = 0` and the chain
rule. We extend `H` past zero instead, because we state the smoothness in Proposition A.7 on the
open band `-3/2 < η < 3/2`, where `d = 1 - η²` is negative near the ends.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma A.6: the smoothness of the heat profile in `η` up to `η = ±1`.
-/

public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.HeatProfileExtension

open RadialHeatProfile

/-- The right jets `H^{(n)}(0)` of the heat profile at zero, computed from the integral kernels. -/
noncomputable def endpointJet (a : ℝ) (n : ℕ) : ℝ := profileJet a n 0

/-- The negative branch: the compactly supported Borel series with jets `endpointJet a`. -/
noncomputable def leftBranch (a : ℝ) : ℝ → ℝ := BorelExtension.extension (endpointJet a)

/-- The Borel branch is smooth. -/
private theorem leftBranch_contDiff (a : ℝ) : ContDiff ℝ ∞ (leftBranch a) :=
  BorelExtension.extension_contDiff (endpointJet a)

/-- For `a > 1`, the left jets of the Borel branch match the right jets of the heat profile at zero.
-/
private theorem matching_jets {a : ℝ} (ha : 1 < a) (n : ℕ) :
    iteratedDerivWithin n (leftBranch a) (Iic 0) 0 =
      iteratedDerivWithin n (profile a) (Ici 0) 0 := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Iic 0)
      ((leftBranch_contDiff a).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffAt (mem_Iic.mpr le_rfl)]
  exact (BorelExtension.extension_jets (endpointJet a) n).trans
    (iteratedDerivWithin_profile ha n le_rfl).symm

/-- The glued function: the Borel branch on `(-∞, 0]` and the heat profile on `[0, ∞)`. -/
@[expose] noncomputable def extension (a : ℝ) : ℝ → ℝ :=
  EndpointExtension.glue 0 (leftBranch a) (profile a)

/-- For `a > 1` the glued extension is smooth on `ℝ`. -/
theorem extension_contDiff {a : ℝ} (ha : 1 < a) : ContDiff ℝ ∞ (extension a) :=
  EndpointExtension.contDiff_glue (leftBranch_contDiff a).contDiffOn
    (profile_contDiffOn ha) (matching_jets ha)

/-- The extension equals the heat profile on `[0, ∞)`. -/
theorem extension_eq_profile (a : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    extension a z = profile a z := by
  refine EndpointExtension.glue_eqOn_right ?_ hz
  simpa only [iteratedDeriv_zero, endpointJet, profileJet, derivativeCoeff, mul_one, profile,
    leftBranch] using
    BorelExtension.extension_jets (endpointJet a) 0

/-- For `a > 1` the extension takes the value `H(0) = 1` at zero. -/
theorem extension_zero {a : ℝ} (ha : 1 < a) : extension a 0 = 1 := by
  rw [extension_eq_profile a le_rfl, profile_zero ha]

/-- For `a > 1` and `z ≥ 0`, the `n`-th derivative of the extension at `z` is `profileJet a n z`. -/
theorem iteratedDeriv_extension_eq_profileJet {a : ℝ} (ha : 1 < a)
    (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    iteratedDeriv n (extension a) z = profileJet a n z := by
  rw [extension, EndpointExtension.iteratedDeriv_glue
    (leftBranch_contDiff a).contDiffOn (profile_contDiffOn ha) (matching_jets ha)]
  exact (EndpointExtension.glue_eqOn_right (matching_jets ha n) hz).trans
    (iteratedDerivWithin_profile ha n hz)

/-- For `a > 1` the extension is positive on `[0, ∞)`. -/
theorem extension_pos {a z : ℝ} (ha : 1 < a) (hz : 0 ≤ z) :
    0 < extension a z :=
  extension_eq_profile a hz ▸ profile_pos ha hz

/-! ## Global fixed-order derivative bounds -/

/-- The majorant sum bounding the `n`-th derivative of the Borel branch. -/
noncomputable def leftBound (a : ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, BorelExtension.majorant (endpointJet a) n j

/-- The `n`-th derivative of the Borel branch is bounded by `leftBound a n` everywhere. -/
private theorem leftBranch_derivative_bound (a : ℝ) (n : ℕ) (z : ℝ) :
    ‖iteratedDeriv n (leftBranch a) z‖ ≤ leftBound a n := by
  rw [leftBranch, BorelExtension.iteratedDeriv_extension]
  exact tsum_of_norm_bounded (BorelExtension.majorant_summable (endpointJet a) n).hasSum
    (fun j ↦ BorelExtension.norm_iteratedDeriv_term_le_majorant (endpointJet a) n j z)

/-- A bound for the `n`-th derivative of the extension, uniform over `ℝ`. -/
noncomputable def derivativeBound (a : ℝ) (n : ℕ) : ℝ :=
  max (leftBound a n)
    (|(Real.Gamma a)⁻¹ * derivativeCoeff a n| * Real.Gamma (a + (n : ℝ)))

/-- `derivativeBound a n ≥ 0`. -/
theorem derivativeBound_nonneg (a : ℝ) (n : ℕ) : 0 ≤ derivativeBound a n :=
  ((norm_nonneg _).trans (leftBranch_derivative_bound a n 0)).trans (le_max_left _ _)

/-- For `a > 1`, `|extension^{(n)}(z)| ≤ derivativeBound a n` for every real `z`. -/
theorem extension_derivative_bound {a : ℝ} (ha : 1 < a) (n : ℕ) (z : ℝ) :
    ‖iteratedDeriv n (extension a) z‖ ≤ derivativeBound a n := by
  by_cases hz : 0 ≤ z
  · rw [iteratedDeriv_extension_eq_profileJet ha n hz,
      ← iteratedDerivWithin_profile ha n hz, Real.norm_eq_abs]
    exact (profile_derivative_bound ha n hz).trans (le_max_right _ _)
  · have hz' : z < 0 := lt_of_not_ge hz
    have heq : extension a =ᶠ[𝓝 z] leftBranch a := by
      filter_upwards [Iio_mem_nhds hz'] with y hy
      exact EndpointExtension.glue_eq_left (show y < 0 from hy).le
    rw [heq.iteratedDeriv_eq]
    exact (leftBranch_derivative_bound a n z).trans (le_max_left _ _)

/-! ## Physical parameter composition -/

/-- The diffusion-scaled profile `ν ↦ extension a (2ν/X)`. -/
@[expose] noncomputable def scaledProfile (a X ν : ℝ) : ℝ := extension a (2 * ν / X)

/-- For `a > 1` the scaled profile is smooth on `X > 0`. -/
theorem scaledProfile_contDiffOn {a : ℝ} (ha : 1 < a) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ scaledProfile a p.1 p.2)
      (Ioi 0 ×ˢ (univ : Set ℝ)) :=
  (extension_contDiff ha).comp_contDiffOn
    ((contDiffOn_const.mul contDiffOn_snd).div contDiffOn_fst
      (fun p hp ↦ (show 0 < p.1 from hp.1).ne'))

/-- For `X > 0` and `ν ≥ 0` the scaled profile is `profile a (2ν/X)`. -/
theorem scaledProfile_eq_profile (a : ℝ) {X ν : ℝ} (hX : 0 < X) (hν : 0 ≤ ν) :
    scaledProfile a X ν = profile a (2 * ν / X) :=
  extension_eq_profile a (by positivity)

/-- The `n`-th `ν`-derivative of the scaled profile is `(2/X)ⁿ·extension^{(n)}(2ν/X)`. -/
theorem iteratedDeriv_scaledProfile {a : ℝ} (ha : 1 < a) (n : ℕ) (X ν : ℝ) :
    iteratedDeriv n (scaledProfile a X) ν =
      (2 / X) ^ n * iteratedDeriv n (extension a) (2 * ν / X) := by
  have heq : scaledProfile a X = fun u : ℝ ↦ extension a ((2 / X) * u) := by cas
  rw [heq, iteratedDeriv_comp_const_mul ((extension_contDiff ha).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)) (2 / X), mul_div_right_comm]

/-- For `a > 1` and `X > 0`, `|scaledProfile a X ν - 1| ≤ 2·derivativeBound a 1·|ν|/X`, by the mean
value theorem for the extension; it dominates the extended tail integrals. -/
theorem scaledProfile_sub_one_bound {a : ℝ} (ha : 1 < a) {X : ℝ} (hX : 0 < X)
    (ν : ℝ) :
    |scaledProfile a X ν - 1| ≤ 2 * derivativeBound a 1 * |ν| / X := by
  calc
    _ ≤ derivativeBound a 1 * |2 * ν / X - 0| := by
      have hc := (extension_contDiff ha).differentiable (by simp)
      have hb (y : ℝ) (_hy : y ∈ (univ : Set ℝ)) :
          ‖deriv (extension a) y‖ ≤ derivativeBound a 1 := by
        simpa only [iteratedDeriv_one] using extension_derivative_bound ha 1 y
      simpa only [scaledProfile, extension_zero ha, Real.norm_eq_abs] using
        (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
          (fun y _ ↦ hc y) hb (mem_univ 0) (mem_univ (2 * ν / X))
    _ = _ := by
      rw [sub_zero, abs_div, abs_mul, abs_of_pos hX, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring

/-- The heat factor at `Z = 2(1 - η²)/X`, through the smooth extension. -/
@[expose] noncomputable def physicalProfile (a X η : ℝ) : ℝ := scaledProfile a X (1 - η ^ 2)

/-- For `a > 1` the physical profile is smooth on `X > 0`, including across `η = ±1`. -/
theorem physicalProfile_contDiffOn {a : ℝ} (ha : 1 < a) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ physicalProfile a p.1 p.2)
      (Ioi 0 ×ˢ (univ : Set ℝ)) :=
  (extension_contDiff ha).comp_contDiffOn
    ((contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_snd.pow 2))).div contDiffOn_fst
      (fun p hp ↦ (show 0 < p.1 from hp.1).ne'))

/-- For `X > 0` and `|η| ≤ 1` the physical profile is `profile a (2(1 - η²)/X)`. -/
theorem physicalProfile_eq_profile (a : ℝ) {X η : ℝ} (hX : 0 < X)
    (hη : η ∈ Icc (-1 : ℝ) 1) :
    physicalProfile a X η = profile a (2 * (1 - η ^ 2) / X) :=
  scaledProfile_eq_profile a hX (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one η).mpr (abs_le.mpr hη)))

end NavierStokes.HeatProfileExtension
