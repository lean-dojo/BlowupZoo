module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Angular factors of the homogeneous stream

## Motivation
Which signed polar coefficients supply the Cartesian velocity gradient in the far field?

## The idea
Differentiate the homogeneous polar stream before taking magnitudes. The two diagonal
velocity derivatives differ only by sign, so one mixed stream jet pays for both.

## Main results
* `mixed_eq_neg` (all): the diagonal angular factors have opposite signs.
* `signedFactors_le_raw` (all): the earlier triangle prices still suffice.

## Relations
The derivative identities of `ProfileVelocityBounds.gradient_le` use `gradientFactor`.

## What stays open
The angular factors are functions, not verified numerical bounds.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup.PolarStream

open Real Set

/-- The angular factor `Hₖ` of `ū^N_k = r^{1+ᾱ} Hₖ(β)`. -/
def velocityFactor (f : ℝ → ℝ) (α : ℝ) (k : Fin 2) (β : ℝ) : ℝ :=
  ![-((2 + α) * sin β * f β + cos β * deriv f β),
    (2 + α) * cos β * f β - sin β * deriv f β] k

/-- The derivative `Hₖ'` of the angular factor of `ū^N_k`. -/
def velocityFactorDeriv (f : ℝ → ℝ) (α : ℝ) (k : Fin 2) (β : ℝ) : ℝ :=
  ![-((2 + α) * cos β * f β + (1 + α) * sin β * deriv f β + cos β * deriv (deriv f) β),
    -((2 + α) * sin β * f β) + (1 + α) * cos β * deriv f β - sin β * deriv (deriv f) β] k

/-- The signed angular coefficient of the derivative in direction `j` of velocity component `k`. -/
def gradientFactor (f : ℝ → ℝ) (α : ℝ) (j k : Fin 2) (β : ℝ) : ℝ :=
  ![(1 + α) * cos β * velocityFactor f α k β - sin β * velocityFactorDeriv f α k β,
    (1 + α) * sin β * velocityFactor f α k β + cos β * velocityFactorDeriv f α k β] j

/-- Both diagonal velocity derivatives use the same mixed stream jet, with opposite sign. -/
theorem mixed_eq_neg (f : ℝ → ℝ) (α β : ℝ) :
    gradientFactor f α 0 0 β = -gradientFactor f α 1 1 β := by
  simp [gradientFactor, velocityFactor, velocityFactorDeriv]
  ring

/-- The three absolute stream Hessian prices as a matrix indexed by direction and component. -/
def hessianCaps (xx xy yy : ℝ) (j k : Fin 2) : ℝ := ![![xy, xx], ![yy, xy]] j k

/-- Three signed angular estimates give all four velocity gradient bounds; the unlisted
diagonal has the opposite sign to the mixed entry. -/
theorem gradient_le_hessianCaps (f : ℝ → ℝ) (α β xx xy yy : ℝ)
    (hxx : |gradientFactor f α 0 1 β| ≤ xx) (hxy : |gradientFactor f α 0 0 β| ≤ xy)
    (hyy : |gradientFactor f α 1 0 β| ≤ yy) (j k : Fin 2) :
    |gradientFactor f α j k β| ≤ hessianCaps xx xy yy j k := by
  have hmix := mixed_eq_neg f α β
  fin_cases j <;> fin_cases k
  · exact hxy
  · exact hxx
  · exact hyy
  · rw [hmix, abs_neg] at hxy
    exact hxy

variable (raw : Fin 3 → ℝ → ℝ) (α : ℝ)

/-- The bound at the angle `β` of the angular factor of `ū^N_k = r^{1+ᾱ} Hₖ(β)`, with `m = 2 + ᾱ`:
`H₁ = -(m sin β f̄ + cos β f̄')` and `H₂ = m cos β f̄ - sin β f̄'`, bounded by the triangle
inequality with the bounds `Fᵢ(β)` of `|∂_β^i f̄|`, Supplementary material I, Section 8.6. -/
def angularValue (k : Fin 2) (β : ℝ) : ℝ :=
  ![(2 + α) * Real.sin β * raw 0 β + Real.cos β * raw 1 β,
    (2 + α) * Real.cos β * raw 0 β + Real.sin β * raw 1 β] k

/-- The bound at the angle `β` of the derivative `Hₖ'(β)` of the angular factor of `ū^N_k`:
`H₁' = -(m cos β f̄ + (1 + ᾱ) sin β f̄' + cos β f̄'')` and
`H₂' = -m sin β f̄ + (1 + ᾱ) cos β f̄' - sin β f̄''`, `m = 2 + ᾱ`, by the triangle inequality. -/
def angularSlope (k : Fin 2) (β : ℝ) : ℝ :=
  ![(2 + α) * Real.cos β * raw 0 β + (1 + α) * Real.sin β * raw 1 β +
      Real.cos β * raw 2 β,
    (2 + α) * Real.sin β * raw 0 β + (1 + α) * Real.cos β * raw 1 β +
      Real.sin β * raw 2 β] k

/-- The bound at the angle `β` of the angular factor of `∂ⱼū^N_k = r^{ᾱ} ((1 + ᾱ) cos β Hₖ -
sin β Hₖ')` (`j = 1`) and `r^{ᾱ} ((1 + ᾱ) sin β Hₖ + cos β Hₖ')` (`j = 2`), from
`∂ₓ = cos β ∂ᵣ - (sin β / r) ∂_β` and `∂_y = sin β ∂ᵣ + (cos β / r) ∂_β`, Supplementary material
I, Section 8.6. -/
def angularGradient (j k : Fin 2) (β : ℝ) : ℝ :=
  ![(1 + α) * Real.cos β * angularValue raw α k β + Real.sin β * angularSlope raw α k β,
    (1 + α) * Real.sin β * angularValue raw α k β + Real.cos β * angularSlope raw α k β] j

private theorem abs_add_three_mul_le {c₁ c₂ c₃ x₁ x₂ x₃ B₁ B₂ B₃ : ℝ} (h₁ : 0 ≤ c₁)
    (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) (hx₁ : |x₁| ≤ B₁) (hx₂ : |x₂| ≤ B₂) (hx₃ : |x₃| ≤ B₃) :
    |c₁ * x₁ + c₂ * x₂ + c₃ * x₃| ≤ c₁ * B₁ + c₂ * B₂ + c₃ * B₃ := by
  calc |c₁ * x₁ + c₂ * x₂ + c₃ * x₃| ≤ |c₁ * x₁| + |c₂ * x₂| + |c₃ * x₃| := abs_add_three _ _ _
    _ = c₁ * |x₁| + c₂ * |x₂| + c₃ * |x₃| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂, abs_of_nonneg h₃]
    _ ≤ c₁ * B₁ + c₂ * B₂ + c₃ * B₃ := by gcongr

private theorem abs_add_two_mul_le {c₁ c₂ x₁ x₂ B₁ B₂ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (hx₁ : |x₁| ≤ B₁) (hx₂ : |x₂| ≤ B₂) : |c₁ * x₁ + c₂ * x₂| ≤ c₁ * B₁ + c₂ * B₂ := by
  simpa using abs_add_three_mul_le h₁ h₂ le_rfl hx₁ hx₂ (show |(0 : ℝ)| ≤ 0 by simp)

private theorem abs_velocityFactor_le {raw : Fin 3 → ℝ → ℝ} {f : ℝ → ℝ} {α β : ℝ} (hα : -1 < α)
    (hβ : β ∈ Ioo 0 (π / 2)) (h0 : |f β| ≤ raw 0 β)
    (h1 : |deriv f β| ≤ raw 1 β) (h2 : |deriv (deriv f) β| ≤ raw 2 β)
    (k : Fin 2) :
    |velocityFactor f α k β| ≤ angularValue raw α k β ∧
      |velocityFactorDeriv f α k β| ≤ angularSlope raw α k β := by
  have hc : 0 ≤ cos β := (cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).le
  have hs : 0 ≤ sin β := (sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).le
  have hm : 0 ≤ 2 + α := by linarith
  have hm' : 0 ≤ 1 + α := by linarith
  have h1' : |-deriv f β| ≤ raw 1 β := by rwa [abs_neg]
  have h0' : |-f β| ≤ raw 0 β := by rwa [abs_neg]
  have h2' : |-deriv (deriv f) β| ≤ raw 2 β := by rwa [abs_neg]
  fin_cases k
  · refine ⟨?_, ?_⟩
    · have h := abs_add_two_mul_le (mul_nonneg hm hs) hc h0 h1
      simp only [velocityFactor, PolarStream.angularValue, Fin.zero_eta,
        Matrix.cons_val_zero]
      rwa [abs_neg]
    · have h := abs_add_three_mul_le (mul_nonneg hm hc) (mul_nonneg hm' hs) hc h0 h1 h2
      simp only [velocityFactorDeriv, PolarStream.angularSlope, Fin.zero_eta,
        Matrix.cons_val_zero]
      rwa [abs_neg]
  · refine ⟨?_, ?_⟩
    · have h := abs_add_two_mul_le (mul_nonneg hm hc) hs h0 h1'
      simp only [velocityFactor, PolarStream.angularValue, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      convert h using 2
      ring
    · have h := abs_add_three_mul_le (mul_nonneg hm hs) (mul_nonneg hm' hc) hs h0' h1 h2'
      simp only [velocityFactorDeriv, PolarStream.angularSlope, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      convert h using 2
      ring

/-- Raw angular derivative bounds still suffice for the older triangle-inequality prices. -/
theorem signedFactors_le_raw {raw : Fin 3 → ℝ → ℝ} {f : ℝ → ℝ} {α β : ℝ}
    (hα : -1 < α) (hβ : β ∈ Ioo 0 (π / 2)) (h0 : |f β| ≤ raw 0 β)
    (h1 : |deriv f β| ≤ raw 1 β) (h2 : |deriv (deriv f) β| ≤ raw 2 β) (j k : Fin 2) :
    |velocityFactor f α k β| ≤ angularValue raw α k β ∧
      |gradientFactor f α j k β| ≤ angularGradient raw α j k β := by
  obtain ⟨hv, hslope⟩ := abs_velocityFactor_le hα hβ h0 h1 h2 k
  refine ⟨hv, ?_⟩
  have hcos := (cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).le
  have hsin := (sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).le
  have hm : 0 ≤ 1 + α := by linarith
  have hneg : |-velocityFactorDeriv f α k β| ≤ angularSlope raw α k β := by simpa
  fin_cases j
  · simpa [gradientFactor, angularGradient, sub_eq_add_neg] using
      abs_add_two_mul_le (mul_nonneg hm hcos) hsin hv hneg
  · simpa [gradientFactor, angularGradient] using
      abs_add_two_mul_le (mul_nonneg hm hsin) hcos hv hslope

end Boussinesq.BoundaryBlowup.PolarStream
