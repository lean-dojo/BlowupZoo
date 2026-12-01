/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.BasisNorms
public import NavierStokes.Nonuniqueness.Ball.RadialNodes

/-!
# Per-mode checks of the capture certificates

The capture certificates use, for every ball mode, a rational approximation `ρ̂ = r / 2 ^ R` of
the frame scale `ρ = √(2π) κ` of its basis function (`2` for a meridional mode, `2 √α` for an
azimuthal one), and rational bounds of its squared norm on `B(0, 32)`. `rhoCheck` certifies
`|ρ - ρ̂| ≤ 2 ^ (-η) ρ̂` for every root within `2 ^ (-64)` of the stored root `n / 2 ^ 64`
(`abs_frameScale_sub_le_of_rhoCheck`); `massCheck` evaluates `basisNormEnclosure` on the root
interval `[(c - 1) / 2 ^ 32, (c + 1) / 2 ^ 32]`, `c` the stored root rounded to `2 ^ (-32)`, and
compares it with bounds on the grid `2 ^ (-40)` (`integral_norm_sq_mem_of_massCheck`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Metric Real PDE.Fluid.Stokes.Ball CAS.Continuum
open scoped RealInnerProductSpace

/-- The frame scale of a meridional basis function at a nonzero root is `2`. -/
theorem sqrt_two_pi_mul_radialFrameWeight_meridional {α : ℝ} (hα : α ≠ 0) :
    √(2 * π) * radialFrameWeight .meridional α 0 = 2 := by
  have hw : radialFrameWeight .meridional α 0 = √(2 / π) := by simp [radialFrameWeight, hα]
  rw [hw, ← Real.sqrt_mul (by positivity), show 2 * π * (2 / π) = 2 ^ 2 by field_simp]
  exact Real.sqrt_sq zero_le_two

/-- The frame scale of an azimuthal basis function at the root `α` is `2 √α`. -/
theorem sqrt_two_pi_mul_radialFrameWeight_azimuthal (α : ℝ) :
    √(2 * π) * radialFrameWeight .azimuthal α 2 = 2 * √α := by
  have hw : radialFrameWeight .azimuthal α 2 = √(2 * α / π) := by simp [radialFrameWeight]
  rw [hw, ← Real.sqrt_mul (by positivity), show 2 * π * (2 * α / π) = 2 ^ 2 * α by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

/-- The check of the scale numerator `r` of a mode of family `kind` with stored root numerator
`n`: `r = 2 ^ (R + 1)` for a meridional mode, and `(r (1 ∓ 2 ^ (-η)) / 2 ^ R)²` bracketing
`4 (n ∓ 1) / 2 ^ 64` for an azimuthal one. -/
def rhoCheck (kind : ModeKind) (n r R η : ℕ) : Bool :=
  match kind with
  | .meridional => r == 2 ^ (R + 1)
  | .azimuthal =>
      Nat.ble 1 n &&
        Nat.ble ((r * (2 ^ η - 1)) ^ 2 * 2 ^ 64) (4 * (n - 1) * 2 ^ (2 * R + 2 * η)) &&
          Nat.ble (4 * (n + 1) * 2 ^ (2 * R + 2 * η)) ((r * (2 ^ η + 1)) ^ 2 * 2 ^ 64)

/-- A number whose square lies between the squares of `(1 ∓ ε) h`, `h ≥ 0`, `0 ≤ ε ≤ 1`, is
within `ε h` of `h`. -/
theorem abs_sub_le_of_sq_mem {x h ε : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hε0 : 0 ≤ ε) (hε : ε ≤ 1)
    (hlo : ((1 - ε) * h) ^ 2 ≤ x ^ 2) (hhi : x ^ 2 ≤ ((1 + ε) * h) ^ 2) :
    |x - h| ≤ ε * h := by
  have ha : 0 ≤ (1 - ε) * h := mul_nonneg (by linarith) hh
  have hb : 0 ≤ (1 + ε) * h := mul_nonneg (by linarith) hh
  have h1 : (1 - ε) * h ≤ x := (pow_le_pow_iff_left₀ ha hx two_ne_zero).mp hlo
  have h2 : x ≤ (1 + ε) * h := (pow_le_pow_iff_left₀ hx hb two_ne_zero).mp hhi
  rw [abs_le]
  constructor <;> nlinarith

/-- **The scale of a mode.** For a root `α > 0` within `2 ^ (-64)` of `n / 2 ^ 64` and a passing
`rhoCheck`, the frame scale `√(2π) κ` is within relative `2 ^ (-η)` of `r / 2 ^ R`. -/
theorem abs_frameScale_sub_le_of_rhoCheck {kind : ModeKind} {n r R η : ℕ} (hη : 1 ≤ η)
    (h : rhoCheck kind n r R η = true) {α : ℝ} (hα0 : 0 < α)
    (hα : |α - (n : ℝ) / 2 ^ 64| < 1 / 2 ^ 64) :
    |√(2 * π) * radialFrameWeight kind α (if kind = .meridional then 0 else 2) -
        (r : ℝ) / 2 ^ R| ≤ 1 / 2 ^ η * ((r : ℝ) / 2 ^ R) := by
  have hR : (0 : ℝ) < 2 ^ R := by positivity
  cases kind with
  | meridional =>
    simp only [rhoCheck, beq_iff_eq] at h
    simp only [↓reduceIte]
    rw [sqrt_two_pi_mul_radialFrameWeight_meridional hα0.ne', h]
    push_cast
    rw [pow_succ, mul_div_cancel_left₀ _ hR.ne', sub_self, abs_zero]
    positivity
  | azimuthal =>
    simp only [rhoCheck, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨hn, hlo⟩, hhi⟩ := h
    simp only [reduceCtorEq, ↓reduceIte]
    rw [sqrt_two_pi_mul_radialFrameWeight_azimuthal α]
    have hη2 : (2 : ℝ) ≤ 2 ^ η := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ η := pow_le_pow_right₀ one_le_two hη
    rw [abs_lt] at hα
    have hone : 1 ≤ 2 ^ η := Nat.one_le_two_pow
    have hlo' : ((r : ℝ) * (2 ^ η - 1)) ^ 2 * 2 ^ 64 ≤
        4 * ((n : ℝ) - 1) * 2 ^ (2 * R + 2 * η) := by
      have h' := (Nat.cast_le (α := ℝ)).mpr hlo
      push_cast [Nat.cast_sub hone, Nat.cast_sub hn] at h'
      linarith
    have hhi' : 4 * ((n : ℝ) + 1) * 2 ^ (2 * R + 2 * η) ≤
        ((r : ℝ) * (2 ^ η + 1)) ^ 2 * 2 ^ 64 := by
      have h' := (Nat.cast_le (α := ℝ)).mpr hhi
      push_cast at h'
      linarith
    have h64 : (0 : ℝ) < 2 ^ 64 := by positivity
    have hηp : (0 : ℝ) < 2 ^ η := by positivity
    have hpow : (2 : ℝ) ^ (2 * R + 2 * η) = (2 ^ R) ^ 2 * (2 ^ η) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
    have hsq : (2 * √α) ^ 2 = 2 ^ 2 * α := by rw [mul_pow, Real.sq_sqrt hα0.le]
    refine abs_sub_le_of_sq_mem (by positivity) (by positivity) (by positivity) ?_ ?_ ?_
    · rw [div_le_one hηp]
      exact one_le_two.trans hη2
    · rw [hsq]
      have key : ((1 - 1 / 2 ^ η) * ((r : ℝ) / 2 ^ R)) ^ 2 =
          ((r : ℝ) * (2 ^ η - 1)) ^ 2 * 2 ^ 64 / (2 ^ (2 * R + 2 * η) * 2 ^ 64) := by
        rw [hpow]; field_simp
      rw [key, div_le_iff₀ (by positivity)]
      have hαn : ((n : ℝ) - 1) / 2 ^ 64 ≤ α := by
        rw [div_le_iff₀ h64]; nlinarith [hα.1]
      calc ((r : ℝ) * (2 ^ η - 1)) ^ 2 * 2 ^ 64 ≤ 4 * ((n : ℝ) - 1) * 2 ^ (2 * R + 2 * η) :=
            hlo'
        _ = 2 ^ 2 * (((n : ℝ) - 1) / 2 ^ 64) * (2 ^ (2 * R + 2 * η) * 2 ^ 64) := by
            field_simp; ring
        _ ≤ 2 ^ 2 * α * (2 ^ (2 * R + 2 * η) * 2 ^ 64) := by gcongr
    · rw [hsq]
      have key : ((1 + 1 / 2 ^ η) * ((r : ℝ) / 2 ^ R)) ^ 2 =
          ((r : ℝ) * (2 ^ η + 1)) ^ 2 * 2 ^ 64 / (2 ^ (2 * R + 2 * η) * 2 ^ 64) := by
        rw [hpow]; field_simp
      rw [key, le_div_iff₀ (by positivity)]
      have hαn : α ≤ ((n : ℝ) + 1) / 2 ^ 64 := by
        rw [le_div_iff₀ h64]; nlinarith [hα.2]
      calc 2 ^ 2 * α * (2 ^ (2 * R + 2 * η) * 2 ^ 64)
          ≤ 2 ^ 2 * (((n : ℝ) + 1) / 2 ^ 64) * (2 ^ (2 * R + 2 * η) * 2 ^ 64) := by gcongr
        _ = 4 * ((n : ℝ) + 1) * 2 ^ (2 * R + 2 * η) := by field_simp; ring
        _ ≤ _ := hhi'

/-- The check of the squared-norm bounds `mlo / 2 ^ 40`, `mhi / 2 ^ 40` of the basis function of
family `kind` and degree `l` at a root within `2 ^ (-64)` of `n / 2 ^ 64`, through the root
interval `[(c - 1) / 2 ^ 32, (c + 1) / 2 ^ 32]` for `c` the root rounded to `2 ^ (-32)`. -/
def massCheck (kind : ModeKind) (l n mlo mhi : ℕ) : Bool :=
  let c := (n + 2 ^ 31) / 2 ^ 32
  let I := basisNormEnclosure kind l (((c - 1 : ℕ) : ℚ) / 2 ^ 32) (((c + 1 : ℕ) : ℚ) / 2 ^ 32)
  Nat.ble ((c - 1) * 2 ^ 32 + 1) n && Nat.ble (n + 1) ((c + 1) * 2 ^ 32) && Nat.ble 2 c &&
    decide ((mlo : ℚ) / 2 ^ 40 ≤ I.lo) && decide (I.hi ≤ (mhi : ℚ) / 2 ^ 40)

/-- **The squared norm of a mode.** A passing `massCheck` bounds the squared norm of the basis
function at every root `α` of its boundary function within `2 ^ (-64)` of `n / 2 ^ 64`. -/
theorem integral_norm_sq_mem_of_massCheck {kind : ModeKind} {l n mlo mhi : ℕ}
    (h : massCheck kind l n mlo mhi = true) (hl : 1 ≤ l) {α : ℝ}
    (hα : |α - (n : ℝ) / 2 ^ 64| < 1 / 2 ^ 64) (hroot : boundaryFunction kind l α = 0) :
    (mlo : ℝ) / 2 ^ 40 ≤ ∫ x in ball (0 : ℝ^3) 32, ⟪besselBasis 32 kind l α x,
        besselBasis 32 kind l α x⟫ ∧
      ∫ x in ball (0 : ℝ^3) 32, ⟪besselBasis 32 kind l α x, besselBasis 32 kind l α x⟫ ≤
        (mhi : ℝ) / 2 ^ 40 := by
  simp only [massCheck, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hlo⟩, hhi⟩ := h
  generalize hc1 : (n + 2 ^ 31) / 2 ^ 32 - 1 = c1 at h1 h2 h3 hlo hhi
  generalize hc2 : (n + 2 ^ 31) / 2 ^ 32 + 1 = c2 at h1 h2 h3 hlo hhi
  have hc : 1 ≤ c1 := by omega
  have hlo0 : (0 : ℚ) < (c1 : ℚ) / 2 ^ 32 := by
    have : (1 : ℚ) ≤ (c1 : ℚ) := by exact_mod_cast hc
    positivity
  rw [abs_lt] at hα
  have h64 : (0 : ℝ) < 2 ^ 64 := by positivity
  have e1 : (c1 : ℝ) * 2 ^ 32 + 1 ≤ n := by exact_mod_cast h1
  have e2 : (n : ℝ) + 1 ≤ (c2 : ℝ) * 2 ^ 32 := by exact_mod_cast h2
  have hα' : α ∈ Set.Icc (((c1 : ℚ) / 2 ^ 32 : ℚ) : ℝ) (((c2 : ℚ) / 2 ^ 32 : ℚ) : ℝ) := by
    push_cast
    constructor
    · rw [div_le_iff₀ (by positivity)]
      have : ((n : ℝ) - 1) / 2 ^ 64 ≤ α := by rw [div_le_iff₀ h64]; nlinarith [hα.1]
      have h' : (c1 : ℝ) * 2 ^ 32 / 2 ^ 64 ≤ ((n : ℝ) - 1) / 2 ^ 64 := by gcongr; linarith
      calc (c1 : ℝ) = (c1 : ℝ) * 2 ^ 32 / 2 ^ 64 * 2 ^ 32 := by field_simp
        _ ≤ α * 2 ^ 32 := by gcongr; exact h'.trans this
    · rw [le_div_iff₀ (by positivity)]
      have : α ≤ ((n : ℝ) + 1) / 2 ^ 64 := by rw [le_div_iff₀ h64]; nlinarith [hα.2]
      have h' : ((n : ℝ) + 1) / 2 ^ 64 ≤ (c2 : ℝ) * 2 ^ 32 / 2 ^ 64 := by gcongr
      calc α * 2 ^ 32 ≤ (c2 : ℝ) * 2 ^ 32 / 2 ^ 64 * 2 ^ 32 := by gcongr; exact this.trans h'
        _ = (c2 : ℝ) := by field_simp
  obtain ⟨hm1, hm2⟩ := integral_ball_norm_sq_besselBasis_mem hl hlo0 hα' hroot
  constructor
  · refine le_trans ?_ hm1
    have := (Rat.cast_le (K := ℝ)).mpr hlo
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at this
    exact this
  · refine hm2.trans ?_
    have := (Rat.cast_le (K := ℝ)).mpr hhi
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at this
    exact this

end NavierStokes.Nonuniqueness.Ball
