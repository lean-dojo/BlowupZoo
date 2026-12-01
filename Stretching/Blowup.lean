/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Fluid.DeGregorio.Model
public import PDE.Solution.Singularity.FiniteTime.NonlinearHeat.ConstantBlowUp
import PDE.Analysis.Fourier.HilbertTransform.RealPair.Poisson
import CAS.ExactTactic

/-!
# Explicit blowup of the vortex stretching model

The model `ω_t = (Hω) ω` on the real line, with `H` the Hilbert transform, keeps only the
stretching term of the vorticity equation. It is the member `a = 0` of LeanPDE's De Gregorio
family `ω_t + a u ω_x = u_x ω`, `u_x = Hω`, and Constantin, Lax and Majda proposed it as a model
of vortex stretching. `Stretching.blowup` gives, for every `A > 0` and `c > 0`, a classical
solution in LeanPDE's sense, `DeGregorio.IsClassicalSolutionOn 0`, from the vorticity
`-A x / (x² + c²)`, whose velocity stays bounded while the maximum of `|ω|` and the velocity
gradient at the origin blow up at `T = 2 c / A`.

This is level 3 of the blowup ladder, the first nonlocal one, after `Heat.Blowup`. The member
`a = 1 / 2`, level 3.5, has transport at half strength and still has an explicit solution,
`GeneralizedCLM.blowup`. Level 4 is De Gregorio's model, the member `a = 1`; `DeGregorio.blowup`
in `DeGregorio.Outline` proves its blowup from a computer-assisted profile instead of a formula.

## How it works

The function `z = Hω + i ω` extends holomorphically to the lower half plane, and the model becomes
`z_t = z² / 2` there, the complex form of level 0 with `p = 2`. Its solution is
`z₀ / (1 - t z₀ / 2)`. For the datum `z₀ = -i A / (x - i c)` this is `z = -i A / (x - i b)` with
`b = c - A t / 2`, whose simple pole `i b` lies in the upper half plane and moves down to the real
line, which it reaches at `T`. The imaginary part is the vorticity
`-A x / (x² + b²)` and the real part the velocity gradient `A b / (x² + b²)`, the derivative of the
velocity `A arctan (x / b)`. Both are rational, so `cas` checks the equation directly.

The relation `u_x = Hω` is the Hilbert transform of the Poisson kernel. LeanPDE defines `H` as the
Fourier multiplier `-i sgn ξ` on `L²` and proves that the conjugate Poisson kernel `x / (b² + x²)`
is the Hilbert transform of the Poisson kernel `b / (b² + x²)` (`isHilbertPair_poisson`); since
`H² = -1`, the pair rotates to `(x / (b² + x²), -b / (b² + x²))` (`IsHilbertPair.rotate`).

At the origin the vorticity vanishes and the velocity gradient is `2 w (t)`, where
`w = NonlinearHeat.odeSolution 2 (A / (2 c))` is the level-0 solution `A / (2 c - A t)`; the
maximum of `|ω (·, t)|`, attained at `x = b`, is `w (t)` itself.

## Main results

* `Stretching.blowup`: the explicit solution, its bounded velocity, and the blowup of
  `max |ω|` and of the velocity gradient at `T = 2 c / A`, both given by level 0.

## References

* P. Constantin, P. D. Lax, and A. Majda, "A simple one-dimensional model for the
  three-dimensional vorticity equation", *Comm. Pure Appl. Math.* 38 (1985), no. 6, 715-724.
  <https://doi.org/10.1002/cpa.3160380605>
-/

@[expose] public noncomputable section

open Filter Set Topology
open PDE.Analysis PDE.Solution.Singularity.FiniteTime

namespace Stretching

variable {A c x t : ℝ}

/-- The height `c - A t / 2` above the real line of the pole of `-i A / (x - i (c - A t / 2))`. -/
def height (A c t : ℝ) : ℝ :=
  c - A * t / 2

/-- The vorticity `-A x / (x² + b²)`, where `b` is the height. -/
def vorticity (A c x t : ℝ) : ℝ :=
  -(A * x) / (x ^ 2 + height A c t ^ 2)

/-- The velocity `A arctan (x / b)`, where `b` is the height. -/
def velocity (A c x t : ℝ) : ℝ :=
  A * Real.arctan (x / height A c t)

/-- The vorticity and the velocity, in LeanPDE's order of arguments, space before time. -/
def fields (A c : ℝ) : DeGregorio.Fields :=
  ⟨vorticity A c, velocity A c⟩

/-- Before `2 c / A` the height is positive. -/
theorem height_pos (hA : 0 < A) (ht : t < 2 * c / A) : 0 < height A c t := by
  rw [lt_div_iff₀ hA] at ht
  unfold height
  linarith

/-- The velocity gradient `A b / (x² + b²)`. -/
theorem hasDerivAt_velocity (hb : 0 < height A c t) :
    HasDerivAt (fun y ↦ velocity A c y t)
      (A * height A c t / (x ^ 2 + height A c t ^ 2)) x := by
  have hb' := hb.ne'
  have hd : height A c t ^ 2 + x ^ 2 ≠ 0 := by positivity
  refine (((hasDerivAt_id x).div_const (height A c t)).arctan.const_mul A).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- The time derivative `-A² x b / (x² + b²)²` of the vorticity. -/
theorem hasDerivAt_vorticity (hb : 0 < height A c t) :
    HasDerivAt (vorticity A c x)
      (-(A ^ 2 * x * height A c t) / (x ^ 2 + height A c t ^ 2) ^ 2) t := by
  have hd : x ^ 2 + height A c t ^ 2 ≠ 0 := by positivity
  unfold vorticity height at *
  cas using [hd]

/-- The velocity gradient is the Hilbert transform of the vorticity. -/
theorem isHilbertPair (hb : 0 < height A c t) :
    IsHilbertPair (fun x ↦ vorticity A c x t) (deriv fun x ↦ velocity A c x t) := by
  have hderiv : (deriv fun x ↦ velocity A c x t) =
      fun x ↦ A * height A c t / (x ^ 2 + height A c t ^ 2) :=
    funext fun _ ↦ (hasDerivAt_velocity hb).deriv
  rw [hderiv]
  convert (isHilbertPair_poisson hb).rotate.const_mul (-A) using 1 <;> funext x
  · simp only [vorticity]
    ring
  · ring

/-- The fields solve the vortex stretching model before `2 c / A`. For `c ≤ 0` the interval is
empty, which is why `blowup` takes `0 < c`. -/
theorem isClassicalSolutionOn (hA : 0 < A) :
    DeGregorio.IsClassicalSolutionOn 0 (fields A c) (Ico 0 (2 * c / A)) where
  regularity := {
    vorticity_differentiableAt := fun {x t} ht ↦ by
      have hb := height_pos hA ht.2
      have hd : x ^ 2 + (c - A * t / 2) ^ 2 ≠ 0 := by unfold height at hb; positivity
      have hω : Function.uncurry (fields A c).vorticity =
          fun q : ℝ × ℝ ↦ -(A * q.1) / (q.1 ^ 2 + (c - A * q.2 / 2) ^ 2) := rfl
      rw [hω]
      fun_prop (disch := exact hd)
    velocity_differentiableAt := fun ht ↦
      (hasDerivAt_velocity (height_pos hA ht.2)).differentiableAt }
  transport := fun x t ht ↦ by
    have hb := height_pos hA ht.2
    have hd : x ^ 2 + height A c t ^ 2 ≠ 0 := by positivity
    change deriv (vorticity A c x) t + 0 * velocity A c x t * _ =
      deriv (fun y ↦ velocity A c y t) x * vorticity A c x t
    rw [hasDerivAt_vorticity hb |>.deriv, (hasDerivAt_velocity hb).deriv, vorticity]
    field_simp
    ring
  biotSavart := fun _ ht ↦ isHilbertPair (height_pos hA ht.2)

/-- The level-0 solution `w = NonlinearHeat.odeSolution 2 (A / (2 c))` is `A / (2 b)`. -/
theorem solution_two_eq (hA : 0 < A) (hc : 0 < c) (t : ℝ) :
    NonlinearHeat.odeSolution 2 (A / (2 * c)) t = A / (2 * height A c t) := by
  rw [NonlinearHeat.odeSolution_two]
  unfold height
  have hA' := hA.ne'
  have hc' := hc.ne'
  cas using [hA', hc']

/-- The maximum of `|ω (·, t)|` is `A / (2 b)`, attained at `x = b`. -/
theorem isGreatest_abs_vorticity (hb : 0 < height A c t) (hA : 0 < A) :
    IsGreatest (range fun x ↦ |vorticity A c x t|) (A / (2 * height A c t)) := by
  unfold vorticity
  generalize height A c t = b at hb ⊢
  refine ⟨⟨b, ?_⟩, ?_⟩
  · have hbb : 0 < b ^ 2 + b ^ 2 := by positivity
    change |-(A * b) / (b ^ 2 + b ^ 2)| = A / (2 * b)
    rw [abs_div, abs_neg, abs_of_pos (mul_pos hA hb), abs_of_pos hbb]
    field_simp
    ring
  · rintro _ ⟨x, rfl⟩
    have hxb : 0 < x ^ 2 + b ^ 2 := by positivity
    change |-(A * x) / (x ^ 2 + b ^ 2)| ≤ A / (2 * b)
    rw [abs_div, abs_neg, abs_mul, abs_of_pos hA, abs_of_pos hxb,
      div_le_div_iff₀ hxb (by positivity)]
    nlinarith [mul_nonneg hA.le (sq_nonneg (|x| - b)), sq_abs x]

/-- **Blowup of the vortex stretching model.** For `A > 0` and `c > 0`, with `T = 2 c / A`
and `w = NonlinearHeat.odeSolution 2 (A / (2 c))`, the fields `fields A c` are a classical
solution of `ω_t = (Hω) ω` on `[0, T)` from the vorticity `-A x / (x² + c²)` with velocity
vanishing at the origin and bounded by `A π / 2`. At every time of `[0, T)` the maximum of `|ω|`
is `w (t)` and the velocity gradient at the origin is `2 w (t)`, and `w` tends to infinity at `T`,
the blowup time of level 0. -/
theorem blowup {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    let T := 2 * c / A
    let w := NonlinearHeat.odeSolution 2 (A / (2 * c))
    DeGregorio.IsClassicalSolutionOn 0 (fields A c) (Ico 0 T) ∧
      (∀ x, (fields A c).vorticity x 0 = -(A * x) / (x ^ 2 + c ^ 2)) ∧
      (∀ t, (fields A c).velocity 0 t = 0) ∧
      (∀ x t, |(fields A c).velocity x t| ≤ A * (Real.pi / 2)) ∧
      (∀ t ∈ Ico 0 T, IsGreatest (range fun x ↦ |(fields A c).vorticity x t|) (w t) ∧
        deriv (fun x ↦ (fields A c).velocity x t) 0 = 2 * w t) ∧
      T = NonlinearHeat.odeBlowUpTime 2 (A / (2 * c)) ∧ Tendsto w (𝓝[<] T) atTop := by
  intro T w
  have hT : T = NonlinearHeat.odeBlowUpTime 2 (A / (2 * c)) := by
    rw [NonlinearHeat.odeBlowUpTime_two, inv_div]
  refine ⟨isClassicalSolutionOn hA, fun x ↦ ?_, fun t ↦ ?_, fun x t ↦ ?_, fun t ht ↦ ?_, hT, ?_⟩
  · simp [fields, vorticity, height]
  · simp [fields, velocity]
  · change |A * Real.arctan _| ≤ _
    rw [abs_mul, abs_of_pos hA]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,
      (Real.arctan_lt_pi_div_two _).le⟩) hA.le
  · have hb := height_pos hA ht.2
    have hb' := hb.ne'
    change IsGreatest _ (NonlinearHeat.odeSolution 2 (A / (2 * c)) t) ∧
      deriv (fun y ↦ velocity A c y t) 0 = 2 * NonlinearHeat.odeSolution 2 (A / (2 * c)) t
    rw [(hasDerivAt_velocity hb).deriv, solution_two_eq hA hc]
    refine ⟨isGreatest_abs_vorticity hb hA, ?_⟩
    field_simp
    ring
  · rw [hT]
    exact NonlinearHeat.tendsto_odeSolution one_lt_two

end Stretching
