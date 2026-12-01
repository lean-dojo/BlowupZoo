/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Fluid.DeGregorio.Translation
public import PDE.Solution.Singularity.FiniteTime.NonlinearHeat.ConstantBlowUp
import PDE.Analysis.Fourier.HilbertTransform.RealPair.Poisson.Derivative
import CAS.ExactTactic

/-!
# Explicit blowup of the generalized Constantin–Lax–Majda model with `a = 1 / 2`

The generalized Constantin–Lax–Majda model `ω_t + a u ω_x = u_x ω`, `u_x = Hω` on the real line,
with `H` the Hilbert transform, is LeanPDE's De Gregorio family. Its member `a = 1 / 2`, where
transport acts at half strength, still has an explicit solution. `GeneralizedCLM.blowup` gives,
for every `K > 0`, `b₀ > 0` and real `x₀`, a classical solution in LeanPDE's sense,
`DeGregorio.IsClassicalSolutionOn (1 / 2)`, at all times before `T = 8 b₀³ / (3 K)`: with
`y = x - x₀` and `b = (b₀³ - 3 K t / 8) ^ (1 / 3)`, the vorticity `-2 K y / (y² + b²)²` with the
velocity `K y / (b (y² + b²))`. At every time before `T` the velocity gradient at every point
`x` is the principal value `(1 / π) p.v. ∫ ω (y) / (x - y) dy`, the maximum of `|ω|` is
`√3 w (t)`, the velocity gradient at `x₀` is `(8 / 3) w (t)` and the kinetic energy `∫ u²` is
finite, equal to `(4 π K / 3) w (t)`, where `w` is the level-0 solution of `w' = w²` from
`3 K / (8 b₀³)`, which blows up at `T`. The vorticity is exactly self-similar,
`ω (x, t) = (T - t)⁻¹ Ω ((x - x₀) / (T - t) ^ (1 / 3))`.

This is level 3.5 of the blowup ladder, between `Stretching.Blowup`, the member `a = 0` without
transport, and De Gregorio's model, the member `a = 1` (level 4, `DeGregorio.blowup`). The length
scale of this blowup is `(T - t) ^ (1 / 3)`, that of level 3 is `T - t`, and level 4 has the
scaling exponent `-1` (`DeGregorio.Outline`). The velocity of level 3 has infinite kinetic energy;
this one has finite kinetic energy before `T`.

## How it works

For `x₀ = 0` the function `u_x + i ω` is `-K / (b (x - i b)²)`: a double pole at `i b` in the
upper half plane, where level 3 has the simple pole of `-i A / (x - i b)`. With a height `b` that
depends on time, the residual `ω_t + u ω_x / 2 - u_x ω` of these fields works out to
`K x (8 b² b' + K) / (b (x² + b²)³)`. For `K > 0` and `b > 0` it vanishes at every `x` exactly
when `(b³)' = -3 K / 8`: the cube of the height decreases linearly and the pole reaches the real
line at `T`. Lean checks the equation for this height only: both fields are rational in `x` and
`b`, and `cas` verifies the identity.

The relation `u_x = Hω` is proved in two forms. LeanPDE's classical solutions ask for
`IsHilbertPair`: `ω (·, t)` and `u_x (·, t)` represent an `L²` class and its image under the
Fourier multiplier `-i sgn ξ`, an almost-everywhere statement. Here it is the Hilbert transform
of the differentiated Poisson kernel, LeanPDE's `isHilbertPair_deriv_poisson` in
`PDE.Analysis.Fourier.HilbertTransform.RealPair.Poisson.Derivative`. The pointwise form is the
principal value at every `x`, LeanPDE's `HasHilbertPV`. It follows from the first form because
the vorticity is integrable and continuously differentiable and the velocity gradient is
continuous (LeanPDE's `IsHilbertPair.hasHilbertPV`, applied in `hasHilbertPV_deriv_poisson` of
the same module).

The velocity is `K / b` times the conjugate Poisson kernel `x / (b² + x²)`, whose square integral
is `π / (2 b)` (`integral_sq_conjugate_poisson`). The model is invariant under translations in
space (`DeGregorio.IsClassicalSolutionOn.translate` and `DeGregorio.Fields.hasHilbertPV_translate`
in `PDE.Fluid.DeGregorio.Translation`), which moves the solution to any centre `x₀`.

## Correspondence with the sources

The solution is Theorem 2 of Lushnikov, Silantyev and Siegel, with their equations (1), (2),
(33), (34), (37), (38), (39) and Remark 3. Its member `K = √(3 / 8)` has the self-similar profile
of equation (2.2) of Chen. Theorem 2 is `isClassicalSolutionOn_translate` together with
`hasHilbertPV_translate`, and `blowup` is its case `t_c > 0` with the datum at time `0`, the
singularity at `t_c` and Remark 3. Below, `T` and `w` are those of `blowup`, and `ṽ`, `t_c`, `x₀`
are the constants `ṽ_c`, `t_c`, `x₀` of Theorem 2.

| Source | Lean | Relation | Reason |
| --- | --- | --- | --- |
| (1) with `a = 1 / 2` | `IsClassicalSolutionOn (1 / 2)` | Same | at every point |
| `H` (2) | `HasHilbertPV` clause | Same | principal value at every `x` |
| `ω` (33), `u` (34) | `vorticity`, `velocity` | Same, different form | `v_c = b` |
| (37), `ṽ > 0` | `height`, `hK` | Same, different form | `K = 8 ṽ³ / 3` |
| `x₀` real | `x₀`, `Fields.translate` | Same | every real `x₀` |
| `t_c` real | every real `b₀` | Same, different form | `t_c = 8 b₀³ / (3 K)` |
| (38), (39) | `profile`, self-similar clause | Same | `ṽ = (3 K / 8) ^ (1 / 3)` |
| Chen (2.2) | `profile_sqrt`, `hasHilbertPV_deriv_poisson` | Same | at `K = √(3 / 8)` |
| singular at `t_c > 0` | `hb₀`, `√3 * w t`, `8 / 3 * w t` | Better in Lean | exact values |
| Remark 3 | `Integrable`, `4 * π * K / 3 * w t` | Better in Lean | exact value |

* Rows 1 and 2. The transport equation holds at every point, with the fields differentiable. The
  relation `u_x = Hω` holds in two forms. Inside `IsClassicalSolutionOn` it is LeanPDE's
  `IsHilbertPair`, the almost-everywhere `L²` relation for the multiplier `-i sgn ξ`. The
  `HasHilbertPV` clause is (2) itself: at every time `t < T` and every point `x` the integrals
  `(1 / π) ∫_{|x - y| > ε} ω (y, t) / (x - y) dy` converge to `u_x (x, t)` as `ε → 0`.
* Rows 3 and 4. With `v_c = b` and `ω̃₋₂ = K / (2 b)`, (33) is `-2 K y / (y² + b²)²` and (34) is
  `K y / (b (y² + b²))`, where `y = x - x₀`; (37) is `b³ = ṽ³ (t_c - t)`, so `K = 8 ṽ³ / 3`,
  `b₀³ = ṽ³ t_c` and `T = t_c`.
* Row 6. `isClassicalSolutionOn_translate` has no hypothesis on `b₀`, and `8 b₀³ / (3 K)` takes
  every real value; `b₀` is negative when `t_c` is. The height is the real power
  `(b₀³ - 3 K t / 8) ^ (1 / 3)`, whose base `ṽ³ (t_c - t)` is positive at every time `t < T`.
  `blowup` starts at time `0` from the height `b₀ > 0`, so there `t_c = T > 0`, the case in which
  the source speaks of a singularity at `t_c`.
* Row 7. (38) is `(t_c - t)⁻¹ (4 i ṽ² / 3) ((ξ - i ṽ)⁻² - (ξ + i ṽ)⁻²)` with the variable (39),
  `ξ = (x - x₀) / (t_c - t) ^ (1 / 3)`, and the factor after `(t_c - t)⁻¹` is `profile K ξ`.
* Row 8. (2.2) is `Ω = -2 b x / (x² + b²)²`, `U_x = (b² - x²) / (b² + x²)² = HΩ`,
  `U = x / (b² + x²)`, `c_l = 1 / 3`, `c_ω = -1`, `b = √(3 / 8)`. `profile_sqrt` says that
  `profile K` is this `Ω` at `K = √(3 / 8)`, where `(3 K / 8) ^ (1 / 3) = K`, and
  `hasHilbertPV_deriv_poisson` at `ε = b` is `U_x = HΩ`. The exponents `c_l` and `c_ω` are those
  of the self-similar clause of `blowup`. The other members `K > 0` are the scales `ṽ` of
  Theorem 2.
* Rows 9 and 10. The sources say that the solution becomes singular at `t_c` and that its kinetic
  energy is finite before `t_c`. Lean gives the maximum of `|ω|`, the velocity gradient at `x₀`
  and the kinetic energy as multiples of `w`.

Theorem 3 of the same paper says that `a = 0` and `a = 1 / 2` are the only members of the family
with a solution of this form, one conjugate pair of power singularities and nothing else; these
are levels 3 and 3.5. That theorem is not formalized here.

## Main results

* `GeneralizedCLM.isClassicalSolutionOn_translate`: the explicit solution at all times before
  `8 b₀³ / (3 K)`, for every `K > 0` and all real `b₀` and `x₀`.
* `GeneralizedCLM.hasHilbertPV_translate`: at all these times the velocity gradient of this
  solution is the Hilbert principal value of its vorticity at every point.
* `GeneralizedCLM.blowup`: for every `K > 0`, `b₀ > 0` and real `x₀`, the solution from its
  datum at time `0`, the pointwise relation `u_x = Hω`, its maximum, velocity gradient at `x₀`
  and kinetic energy, each a multiple of the level-0 solution that blows up at
  `T = 8 b₀³ / (3 K)`, and its self-similar form.
* `GeneralizedCLM.profile_sqrt`: at `K = √(3 / 8)` the profile is `-2 K ξ / (ξ² + K²)²`.

## References

* P. M. Lushnikov, D. A. Silantyev, and M. Siegel, "Collapse vs. blow up and global existence in
  the generalized Constantin-Lax-Majda equation", *J. Nonlinear Sci.* 31 (2021), 82; numbering of
  arXiv:2010.01201v2, Theorem 2 and Remark 3, pp. 10-11, and Theorem 3, p. 11.
  <https://arxiv.org/abs/2010.01201v2>
* J. Chen, "Singularity formation and global well-posedness for the generalized
  Constantin-Lax-Majda equation with dissipation", *Nonlinearity* 33 (2020), no. 5, 2502;
  numbering of arXiv:1908.09385v1, (2.2), p. 4.
  <https://arxiv.org/abs/1908.09385v1>
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open PDE.Analysis PDE.Solution.Singularity.FiniteTime

namespace GeneralizedCLM

variable {K b₀ x t : ℝ}

/-- The height `(b₀³ - 3 K t / 8) ^ (1 / 3)` above the real line of the pole of
`-K / (b (x - i b)²)`. -/
def height (K b₀ t : ℝ) : ℝ :=
  (b₀ ^ 3 - 3 * K * t / 8) ^ (1 / 3 : ℝ)

/-- The vorticity `-2 K x / (x² + b²)²`, where `b` is the height. -/
def vorticity (K b₀ x t : ℝ) : ℝ :=
  -(2 * K * x) / (x ^ 2 + height K b₀ t ^ 2) ^ 2

/-- The velocity `K x / (b (x² + b²))`, where `b` is the height. -/
def velocity (K b₀ x t : ℝ) : ℝ :=
  K * x / (height K b₀ t * (x ^ 2 + height K b₀ t ^ 2))

/-- The vorticity and the velocity, in LeanPDE's order of arguments, space before time. -/
def fields (K b₀ : ℝ) : DeGregorio.Fields :=
  ⟨vorticity K b₀, velocity K b₀⟩

/-- The self-similar profile `-2 K ξ / (ξ² + β²)²` of the vorticity, where
`β = (3 K / 8) ^ (1 / 3)`. -/
def profile (K ξ : ℝ) : ℝ :=
  -(2 * K * ξ) / (ξ ^ 2 + ((3 * K / 8) ^ (1 / 3 : ℝ)) ^ 2) ^ 2

/-- Before `8 b₀³ / (3 K)` the cube `b₀³ - 3 K t / 8` of the height is positive. -/
theorem cube_pos (hK : 0 < K) (ht : t < 8 * b₀ ^ 3 / (3 * K)) : 0 < b₀ ^ 3 - 3 * K * t / 8 := by
  cas using [(lt_div_iff₀ (by positivity)).mp ht]

/-- The height is positive where its cube is. -/
theorem height_pos (hc : 0 < b₀ ^ 3 - 3 * K * t / 8) : 0 < height K b₀ t :=
  Real.rpow_pos_of_pos hc _

/-- The cube of the height is `b₀³ - 3 K t / 8`, where this is positive. -/
theorem height_pow_three (hc : 0 < b₀ ^ 3 - 3 * K * t / 8) :
    height K b₀ t ^ 3 = b₀ ^ 3 - 3 * K * t / 8 := by
  unfold height
  cas using hc

/-- The height `b` solves `b' = -K / (8 b²)`, where its cube is positive. -/
theorem hasDerivAt_height (hc : 0 < b₀ ^ 3 - 3 * K * t / 8) :
    HasDerivAt (height K b₀) (-K / (8 * height K b₀ t ^ 2)) t := by
  unfold height
  cas using hc

/-- The time derivative `-K² x / (b (x² + b²)³)` of the vorticity, where the cube of the height
is positive. -/
theorem hasDerivAt_vorticity (hc : 0 < b₀ ^ 3 - 3 * K * t / 8) :
    HasDerivAt (vorticity K b₀ x)
      (-(K ^ 2 * x) / (height K b₀ t * (x ^ 2 + height K b₀ t ^ 2) ^ 3)) t := by
  have hb := height_pos hc
  have hd : x ^ 2 + height K b₀ t ^ 2 ≠ 0 := by positivity
  have hW : HasDerivAt (fun c : ℝ ↦ -(2 * K * x) / (x ^ 2 + c ^ 2) ^ 2)
      (8 * K * x * height K b₀ t / (x ^ 2 + height K b₀ t ^ 2) ^ 3) (height K b₀ t) := by
    generalize height K b₀ t = b at hb hd ⊢
    cas using [hb.ne', hd]
  refine (hW.comp t (hasDerivAt_height hc)).congr_deriv ?_
  generalize height K b₀ t = b at hb hd ⊢
  cas using [hb.ne', hd]

/-- The velocity gradient `(K / b) (b² - x²) / (b² + x²)²`, where the height is positive. -/
theorem hasDerivAt_velocity (hb : 0 < height K b₀ t) :
    HasDerivAt (fun y ↦ velocity K b₀ y t)
      (K / height K b₀ t * ((height K b₀ t ^ 2 - x ^ 2) / (height K b₀ t ^ 2 + x ^ 2) ^ 2)) x := by
  unfold velocity
  generalize height K b₀ t = b at hb ⊢
  have hd : x ^ 2 + b ^ 2 ≠ 0 := by positivity
  cas using [hb.ne', hd]

/-- The vorticity is `K / b` times the derivative `-2 b x / (b² + x²)²` of the Poisson kernel
`b / (b² + x²)`, where the height `b` is positive. -/
theorem vorticity_eq_deriv_poisson (hb : 0 < height K b₀ t) :
    (fun x ↦ vorticity K b₀ x t) = fun x ↦ K / height K b₀ t *
      (-(2 * height K b₀ t * x) / (height K b₀ t ^ 2 + x ^ 2) ^ 2) := by
  funext x
  unfold vorticity
  generalize height K b₀ t = b at hb ⊢
  have hd : x ^ 2 + b ^ 2 ≠ 0 := by positivity
  cas using [hb.ne', hd]

/-- The velocity gradient is the Hilbert transform of the vorticity, as an almost-everywhere
relation between `L²` classes, where the height is positive. -/
theorem isHilbertPair (hb : 0 < height K b₀ t) :
    IsHilbertPair (fun x ↦ vorticity K b₀ x t) (deriv fun x ↦ velocity K b₀ x t) := by
  rw [vorticity_eq_deriv_poisson hb, show deriv (fun x ↦ velocity K b₀ x t) = _ from
    funext fun x ↦ (hasDerivAt_velocity hb).deriv]
  exact (isHilbertPair_deriv_poisson hb).const_mul (K / height K b₀ t)

/-- The velocity gradient is the Hilbert principal value of the vorticity at every point `x`:
`u_x (x, t) = (1 / π) p.v. ∫ ω (y, t) / (x - y) dy`, where the height is positive. -/
theorem hasHilbertPV (hb : 0 < height K b₀ t) (x : ℝ) :
    HasHilbertPV (fun y ↦ vorticity K b₀ y t) x (deriv (fun y ↦ velocity K b₀ y t) x) := by
  rw [vorticity_eq_deriv_poisson hb, (hasDerivAt_velocity hb).deriv]
  exact (hasHilbertPV_deriv_poisson hb x).const_mul (K / height K b₀ t)

/-- The fields solve the model with `a = 1 / 2` at all times before `8 b₀³ / (3 K)`, for every
`K > 0` and every real `b₀`. -/
theorem isClassicalSolutionOn (hK : 0 < K) :
    DeGregorio.IsClassicalSolutionOn (1 / 2) (fields K b₀) (Iio (8 * b₀ ^ 3 / (3 * K))) where
  regularity := {
    vorticity_differentiableAt := fun {x t} ht ↦ by
      have hc := cube_pos hK ht
      have hd : x ^ 2 + ((b₀ ^ 3 - 3 * K * t / 8) ^ (1 / 3 : ℝ)) ^ 2 ≠ 0 := by positivity
      have hω : Function.uncurry (fields K b₀).vorticity = fun q : ℝ × ℝ ↦
          -(2 * K * q.1) / (q.1 ^ 2 + ((b₀ ^ 3 - 3 * K * q.2 / 8) ^ (1 / 3 : ℝ)) ^ 2) ^ 2 := rfl
      rw [hω]
      fun_prop (disch := first | exact hd | exact Or.inl hc.ne' | exact pow_ne_zero 2 hd)
    velocity_differentiableAt := fun ht ↦
      (hasDerivAt_velocity (height_pos (cube_pos hK ht))).differentiableAt }
  transport := fun x t ht ↦ by
    have hc := cube_pos hK ht
    have hb := height_pos hc
    change deriv (vorticity K b₀ x) t +
        1 / 2 * velocity K b₀ x t * deriv (fun y ↦ vorticity K b₀ y t) x =
      deriv (fun y ↦ velocity K b₀ y t) x * vorticity K b₀ x t
    rw [(hasDerivAt_vorticity hc).deriv]
    unfold vorticity velocity
    generalize height K b₀ t = b at hb ⊢
    have hd : x ^ 2 + b ^ 2 ≠ 0 := by positivity
    cas using [hb.ne', hd]
  biotSavart := fun _ ht ↦ isHilbertPair (height_pos (cube_pos hK ht))

/-- The fields translated by `x₀` solve the model with `a = 1 / 2` at all times before
`8 b₀³ / (3 K)`, for every `K > 0` and all real `b₀` and `x₀`. With `ṽ = (3 K / 8) ^ (1 / 3)` and
`t_c = 8 b₀³ / (3 K)` this is Theorem 2 of Lushnikov, Silantyev and Siegel, with `u_x = Hω` in
LeanPDE's almost-everywhere form `IsHilbertPair`; `hasHilbertPV_translate` is the pointwise
form. -/
theorem isClassicalSolutionOn_translate (hK : 0 < K) (x₀ : ℝ) :
    DeGregorio.IsClassicalSolutionOn (1 / 2) ((fields K b₀).translate x₀)
      (Iio (8 * b₀ ^ 3 / (3 * K))) :=
  (isClassicalSolutionOn hK).translate x₀

/-- The velocity gradient of the fields translated by `x₀` is the Hilbert principal value of
their vorticity at every point: `u_x (x, t) = (1 / π) p.v. ∫ ω (y, t) / (x - y) dy` for every
real `x` and every time `t` before `8 b₀³ / (3 K)`, for every `K > 0` and all real `b₀` and `x₀`.
This is `u_x = Hω` with the Hilbert transform (2) of Lushnikov, Silantyev and Siegel. -/
theorem hasHilbertPV_translate (hK : 0 < K) (x₀ : ℝ) (ht : t < 8 * b₀ ^ 3 / (3 * K)) (x : ℝ) :
    HasHilbertPV (fun y ↦ ((fields K b₀).translate x₀).vorticity y t) x
      (deriv (fun y ↦ ((fields K b₀).translate x₀).velocity y t) x) :=
  DeGregorio.Fields.hasHilbertPV_translate (hasHilbertPV (height_pos (cube_pos hK ht)) (x - x₀))

/-- The level-0 solution `w = NonlinearHeat.odeSolution 2 (3 K / (8 b₀³))` is `3 K / (8 b³)`,
where the cube of the height is positive. -/
theorem solution_two_eq (hK : 0 < K) (hc : 0 < b₀ ^ 3 - 3 * K * t / 8) :
    NonlinearHeat.odeSolution 2 (3 * K / (8 * b₀ ^ 3)) t = 3 * K / (8 * height K b₀ t ^ 3) := by
  rw [NonlinearHeat.odeSolution_two, height_pow_three hc]
  cas using [hK.ne', hc.ne']

/-- The maximum of `|ω (·, t)|` is `√3 · 3 K / (8 b³)`, attained at `x = b / √3`, where the
height `b` is positive. -/
theorem isGreatest_abs_vorticity (hK : 0 < K) (hb : 0 < height K b₀ t) :
    IsGreatest (range fun x ↦ |vorticity K b₀ x t|)
      (√3 * (3 * K / (8 * height K b₀ t ^ 3))) := by
  unfold vorticity
  generalize height K b₀ t = b at hb ⊢
  have h3 : √3 ^ 2 = 3 := by cas
  have habs (x : ℝ) : |-(2 * K * x) / (x ^ 2 + b ^ 2) ^ 2| =
      2 * K * |x| / (|x| ^ 2 + b ^ 2) ^ 2 := by cas using [hK, hb]
  refine ⟨⟨b / √3, ?_⟩, ?_⟩
  · change |-(2 * K * (b / √3)) / ((b / √3) ^ 2 + b ^ 2) ^ 2| = _
    rw [habs, abs_of_pos (by positivity : 0 < b / √3)]
    cas using [h3, (by positivity : √3 ≠ 0), hb.ne']
  · rintro _ ⟨x, rfl⟩
    change |-(2 * K * x) / (x ^ 2 + b ^ 2) ^ 2| ≤ _
    have hy := abs_nonneg x
    rw [habs, show √3 * (3 * K / (8 * b ^ 3)) = 3 * √3 * K / (8 * b ^ 3) by cas]
    generalize |x| = y at hy ⊢
    have hid : 3 * √3 * (y ^ 2 + b ^ 2) ^ 2 - 16 * b ^ 3 * y =
        (√3 * y - b) ^ 2 * (√3 * y ^ 2 + 2 * b * y + 3 * √3 * b ^ 2) := by cas using [h3]
    have hnn : 0 ≤ 3 * √3 * (y ^ 2 + b ^ 2) ^ 2 - 16 * b ^ 3 * y := hid ▸ by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    cas using [mul_nonneg hK.le hnn]

/-- The kinetic energy `∫ u²` is finite, equal to `π K² / (2 b³)`, where the height `b` is
positive. -/
theorem integral_sq_velocity (hb : 0 < height K b₀ t) :
    Integrable (fun x ↦ velocity K b₀ x t ^ 2) ∧
      ∫ x, velocity K b₀ x t ^ 2 = Real.pi * K ^ 2 / (2 * height K b₀ t ^ 3) := by
  unfold velocity
  generalize height K b₀ t = b at hb ⊢
  have hu : (fun x : ℝ ↦ (K * x / (b * (x ^ 2 + b ^ 2))) ^ 2) =
      fun x ↦ (K / b) ^ 2 * (x / (b ^ 2 + x ^ 2)) ^ 2 := by
    funext x
    have hd : x ^ 2 + b ^ 2 ≠ 0 := by positivity
    cas using [hb.ne', hd]
  rw [hu, integral_const_mul, integral_sq_conjugate_poisson hb]
  exact ⟨(isHilbertPair_poisson hb).memLp_right.integrable_sq.const_mul _, by cas using [hb.ne']⟩

/-- The vorticity is self-similar: `ω (x, t) = (T - t)⁻¹ Ω (x / (T - t) ^ (1 / 3))` before
`T = 8 b₀³ / (3 K)`, where `Ω` is `profile K`. -/
theorem vorticity_eq_profile (hK : 0 < K) (ht : t < 8 * b₀ ^ 3 / (3 * K)) :
    vorticity K b₀ x t = (8 * b₀ ^ 3 / (3 * K) - t)⁻¹ *
      profile K (x / (8 * b₀ ^ 3 / (3 * K) - t) ^ (1 / 3 : ℝ)) := by
  have hτ : 0 < 8 * b₀ ^ 3 / (3 * K) - t := sub_pos.mpr ht
  have hr := Real.rpow_pos_of_pos hτ (1 / 3)
  have hβ : 0 < (3 * K / 8) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hr3 : ((8 * b₀ ^ 3 / (3 * K) - t) ^ (1 / 3 : ℝ)) ^ 3 = 8 * b₀ ^ 3 / (3 * K) - t := by
    cas using hτ
  have hh : height K b₀ t =
      (3 * K / 8) ^ (1 / 3 : ℝ) * (8 * b₀ ^ 3 / (3 * K) - t) ^ (1 / 3 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hτ.le, height]
    congr 1
    cas using [hK.ne']
  have key (β r : ℝ) (hβ : 0 < β) (hr : 0 < r) : -(2 * K * x) / (x ^ 2 + (β * r) ^ 2) ^ 2 =
      (r ^ 3)⁻¹ * (-(2 * K * (x / r)) / ((x / r) ^ 2 + β ^ 2) ^ 2) := by
    have hd : x ^ 2 + (β * r) ^ 2 ≠ 0 := by positivity
    have hd' : (x / r) ^ 2 + β ^ 2 ≠ 0 := by positivity
    cas using [hr.ne', hd, hd']
  rw [vorticity, profile, hh, key _ _ hβ hr, hr3]

/-- The member `K = √(3 / 8)` has the self-similar profile `-2 K ξ / (ξ² + K²)²`, because
`(3 K / 8) ^ (1 / 3) = K` there. This is `Ω` of equation (2.2) of Chen, with `b = √(3 / 8)`. -/
theorem profile_sqrt (ξ : ℝ) :
    profile (√(3 / 8)) ξ = -(2 * √(3 / 8) * ξ) / (ξ ^ 2 + √(3 / 8) ^ 2) ^ 2 := by
  unfold profile
  cas

/-- **Blowup of the generalized Constantin–Lax–Majda model with `a = 1 / 2`.** For `K > 0`,
`b₀ > 0` and real `x₀`, with `T = 8 b₀³ / (3 K)` and
`w = NonlinearHeat.odeSolution 2 (3 K / (8 b₀³))`, the fields `fields K b₀` translated by `x₀`
are a classical solution of `ω_t + u ω_x / 2 = u_x ω`, `u_x = Hω` at all times before `T`, from
the vorticity `-2 K (x - x₀) / ((x - x₀)² + b₀²)²` at time `0`, with velocity vanishing at `x₀`.
At every time `t < T` the velocity gradient at every point `x` is the principal value
`(1 / π) p.v. ∫ ω (y, t) / (x - y) dy`, the maximum of `|ω|` is `√3 w (t)`, the velocity gradient
at `x₀` is `(8 / 3) w (t)`, the kinetic energy `∫ u²` is finite and equal to `(4 π K / 3) w (t)`,
and `ω (x, t) = (T - t)⁻¹ Ω ((x - x₀) / (T - t) ^ (1 / 3))` for every `x`, where `Ω` is
`profile K`. And `w` tends to infinity at `T`, the blowup time of level 0. -/
theorem blowup {K b₀ : ℝ} (hK : 0 < K) (hb₀ : 0 < b₀) (x₀ : ℝ) :
    let T := 8 * b₀ ^ 3 / (3 * K)
    let w := NonlinearHeat.odeSolution 2 (3 * K / (8 * b₀ ^ 3))
    let F := (fields K b₀).translate x₀
    DeGregorio.IsClassicalSolutionOn (1 / 2) F (Iio T) ∧
      (∀ x, F.vorticity x 0 = -(2 * K * (x - x₀)) / ((x - x₀) ^ 2 + b₀ ^ 2) ^ 2) ∧
      (∀ t, F.velocity x₀ t = 0) ∧
      (∀ t < T,
        (∀ x, HasHilbertPV (fun y ↦ F.vorticity y t) x (deriv (fun y ↦ F.velocity y t) x)) ∧
        IsGreatest (range fun x ↦ |F.vorticity x t|) (√3 * w t) ∧
        deriv (fun x ↦ F.velocity x t) x₀ = 8 / 3 * w t ∧
        Integrable (fun x ↦ F.velocity x t ^ 2) ∧
        ∫ x, F.velocity x t ^ 2 = 4 * Real.pi * K / 3 * w t ∧
        ∀ x, F.vorticity x t =
          (T - t)⁻¹ * profile K ((x - x₀) / (T - t) ^ (1 / 3 : ℝ))) ∧
      T = NonlinearHeat.odeBlowUpTime 2 (3 * K / (8 * b₀ ^ 3)) ∧ Tendsto w (𝓝[<] T) atTop := by
  intro T w F
  have hT : T = NonlinearHeat.odeBlowUpTime 2 (3 * K / (8 * b₀ ^ 3)) := by
    rw [NonlinearHeat.odeBlowUpTime_two, inv_div]
  refine ⟨isClassicalSolutionOn_translate hK x₀, fun x ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_, hT, ?_⟩
  · have h0 : height K b₀ 0 = b₀ := by
      unfold height
      cas using hb₀
    change vorticity K b₀ (x - x₀) 0 = _
    rw [vorticity, h0]
  · change velocity K b₀ (x₀ - x₀) t = 0
    unfold velocity
    cas
  · have hc := cube_pos hK ht
    have hb := height_pos hc
    have hw : w t = 3 * K / (8 * height K b₀ t ^ 3) := solution_two_eq hK hc
    have hmax := isGreatest_abs_vorticity hK hb
    rw [← (Equiv.subRight x₀).surjective.range_comp, ← hw] at hmax
    refine ⟨hasHilbertPV_translate hK x₀ ht, hmax, ?_,
      (integral_sq_velocity hb).1.comp_sub_right x₀, ?_, fun x ↦ vorticity_eq_profile hK ht⟩
    · rw [show deriv (fun x ↦ F.velocity x t) x₀ = deriv (fun x ↦ velocity K b₀ x t) (x₀ - x₀)
          from deriv_comp_sub_const (fun x ↦ velocity K b₀ x t) x₀ x₀,
        sub_self, (hasDerivAt_velocity hb).deriv, hw]
      generalize height K b₀ t = b at hb ⊢
      cas using [hb.ne']
    · rw [show ∫ x, F.velocity x t ^ 2 = ∫ x, velocity K b₀ x t ^ 2
          from integral_sub_right_eq_self (fun x ↦ velocity K b₀ x t ^ 2) x₀,
        (integral_sq_velocity hb).2, hw]
      generalize height K b₀ t = b at hb ⊢
      cas using [hb.ne']
  · rw [hT]
    exact NonlinearHeat.tendsto_odeSolution one_lt_two

end GeneralizedCLM
