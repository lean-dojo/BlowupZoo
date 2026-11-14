/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Torus.Coloring
public import NavierStokes.Profiles.Similarity.Scaling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Core.Numerics.CertifiedBounds
import CAS.CEGA

/-!
# Dyadic chart scales

For the dyadic index `ℓ` the chart of Section 6.1 fixes `Q = 2^{-ℓ}`, `ε = Q^h` and `S* = ℓ²` (6.1),
the growth rates `Λ_g = 4 - √2 < T_g = 4 + √2` and the exponents `ρ_g = log Λ_g / log T_g`,
`κ_s = 10⁻⁵`, `d_r = 2((1+h)ρ_g - hκ_s)` of (6.2). The covering index `i(ℓ)` of (6.5) is the floor
from `SlotColoring`. The two comparisons stated after (6.6) hold: `c_i = T_g^i Q^{1+h}` lies in
`[1/(T_g S*), 1/S*]`, and `M_i = Λ_g^i Q^{d_r/2}` equals `ε^{-κ_s} c_i^{ρ_g}`, hence is comparable
to `ε^{-κ_s} S*^{-ρ_g}`. The slot length `L_s = 2r₀/c_i ≍ S*` and the carrier `k = ⌈ε^{-1/2}⌉` of
(7.2) are bounded, and every fixed power of `S*` times a positive power of `ε` tends to zero along
the dyadic sequence.

## Main definitions

* `Q`, `S`, `epsilon`: the chart scales of (6.1).
* `rho`, `kappa`, `radialExponent`: the exponents of (6.2).
* `timeCoefficient`, `radialCoefficient`: the coefficients `c_i` and `M_i`.
* `slotLength`, `carrier`: the slot length `L_s` and the carrier `k` of (7.2).

## Main results

* `timeCoefficient_bounds`, `radialCoefficient_eq`, `radialCoefficient_bounds`: the comparisons
  after (6.6).
* `slotLength_bounds`, `carrier_viscosity_bounds`: bounds on `L_s` and `k`.
* `slow_power_epsilon_tendsto_zero`: powers of `S*` times a positive power of `ε` tend to zero.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: equations (6.1), (6.2) and (6.5) and the comparisons after (6.6); the carrier of
  equation (7.2).
-/

public section

noncomputable section

namespace NavierStokes.ChartScales

open Filter
open scoped Topology

/-- The large eigenvalue `T_g = 4 + √2` of `J_g` in (6.2). -/
abbrev Tg : ℝ := SlotColoring.coverGrowth
/-- The small eigenvalue `Λ_g = 4 - √2` of `J_g` in (6.2). -/
def Lambda : ℝ := 4 - Real.sqrt 2
/-- The ratio `ρ_g = log Λ_g / log T_g` of (6.2). -/
def rho : ℝ := Real.log Lambda / Real.log Tg
/-- The small loss exponent `κ_s = 10⁻⁵` of (6.2). -/
def kappa : ℝ := 1 / 100000

/-- The loss bound `κ_s ≤ 1/200` assumed by every cycle estimate. The binding use is the
signed remainder class `1 + σ + 17/100 + κ ≤ 118/100 + σ - κ` in
`SignedMeanGain.signed_tensor_bounds`, which holds exactly when `κ ≤ 1/200`. -/
theorem kappa_small : kappa ≤ 1 / 200 := by norm_num [kappa]
/-- The radial exponent `d_r = 2((1+h)ρ_g - hκ_s)` of (6.2). -/
def radialExponent (h : ℝ) : ℝ := 2 * ((1 + h) * rho - h * kappa)

/-- The band scale `Q = 2^{-ℓ}` of (6.1). -/
abbrev Q (n : ℕ) : ℝ := SlotColoring.dyadicQ n
/-- The slow scale `S* = ℓ²` of (6.1). -/
@[expose] def S (n : ℕ) : ℝ := (n : ℝ) ^ 2
/-- The small parameter `ε = Q^h` of (6.1). -/
def epsilon (h : ℝ) (n : ℕ) : ℝ := Q n ^ h
/-- The covering index `i(ℓ)` of (6.5). -/
abbrev nativeIndex (h : ℝ) (n : ℕ) : ℕ := SlotColoring.nativeIndex h n

/-- The fast time coefficient `c_i = T_g^i Q^{1+h}` of (6.6). -/
def timeCoefficient (h : ℝ) (n : ℕ) : ℝ := Tg ^ nativeIndex h n * Q n ^ (1 + h)
/-- The fast radial coefficient `M_i = Λ_g^i Q^{d_r/2}` of (6.6). -/
def radialCoefficient (h : ℝ) (n : ℕ) : ℝ :=
  Lambda ^ nativeIndex h n * Q n ^ (radialExponent h / 2)

/-- Certified lower endpoint `0.562471372415` for `ρ_g`. -/
def rhoLower : ℝ := 562471372415 / 1000000000000
/-- Certified upper endpoint `0.562471372417` for `ρ_g`. -/
def rhoUpper : ℝ := 562471372417 / 1000000000000

/-- `1 < T_g`. -/
theorem Tg_one_lt : 1 < Tg := by
  unfold Tg SlotColoring.coverGrowth
  linarith [Real.sqrt_nonneg (2 : ℝ)]

/-- `0 < T_g`. -/
theorem Tg_pos : 0 < Tg := lt_trans zero_lt_one Tg_one_lt

/-- `2 < Λ_g`. -/
theorem Lambda_two_lt : 2 < Lambda := by cas

/-- `0 < Λ_g`. -/
theorem Lambda_pos : 0 < Lambda := lt_trans (by norm_num) Lambda_two_lt
/-- The certified enclosure `ρ_g ∈ (0.562471372415, 0.562471372417)`, from interval arithmetic on
`log(4 - √2) / log(4 + √2)` in `Core.CertifiedBounds`. -/
theorem rho_mem_Ioo :
    rho ∈ Set.Ioo rhoLower rhoUpper := by
  simpa only [rho, Lambda, Tg, SlotColoring.coverGrowth, rhoLower, rhoUpper] using
    Core.CertifiedBounds.chart_log_ratio_mem_Ioo

/-- `0 < ρ_g`. -/
theorem rho_pos : 0 < rho := (by norm_num [rhoLower] : (0 : ℝ) < rhoLower).trans rho_mem_Ioo.1

/-- `d_r > 0` for every `h ≥ 0`, in particular on the range `0 < h < 1/2` of (6.2). -/
theorem radialExponent_pos (h : ℝ) (hh : 0 ≤ h) : 0 < radialExponent h := by
  have hk : kappa < rho := (by norm_num [kappa, rhoLower] : kappa < rhoLower).trans rho_mem_Ioo.1
  unfold radialExponent
  nlinarith [mul_nonneg hh (sub_nonneg.2 hk.le), rho_pos]

/-- `0 < Q`. -/
theorem Q_pos (n : ℕ) : 0 < Q n := Real.rpow_pos_of_pos (by norm_num) _

/-- `Q m ^ a (Q n / Q m) ^ a = Q n ^ a`, at every real exponent. -/
theorem Q_rpow_mul_div_rpow (n m : ℕ) (a : ℝ) : Q m ^ a * (Q n / Q m) ^ a = Q n ^ a := by
  rw [Real.div_rpow (Q_pos n).le (Q_pos m).le]
  exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos (Q_pos m) a).ne'

/-- `Q ≤ 1`. -/
theorem Q_le_one (n : ℕ) : Q n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (Nat.cast_nonneg n))

/-- `0 < S*` for `ℓ ≥ 1`. -/
theorem S_pos {n : ℕ} (hn : 1 ≤ n) : 0 < S n := pow_pos (Nat.cast_pos.2 hn) _

/-- `0 < ε`. -/
theorem epsilon_pos (h : ℝ) (n : ℕ) : 0 < epsilon h n := Real.rpow_pos_of_pos (Q_pos n) _

/-- `ε ≤ 1` for `h ≥ 0`. -/
theorem epsilon_le_one (h : ℝ) (hh : 0 ≤ h) (n : ℕ) : epsilon h n ≤ 1 :=
  Real.rpow_le_one (Q_pos n).le (Q_le_one n) hh

/-- `0 < c_i`. -/
theorem timeCoefficient_pos (h : ℝ) (n : ℕ) : 0 < timeCoefficient h n :=
  mul_pos (pow_pos Tg_pos _) (Real.rpow_pos_of_pos (Q_pos n) _)

/-- `0 < M_i`. -/
theorem radialCoefficient_pos (h : ℝ) (n : ℕ) : 0 < radialCoefficient h n :=
  mul_pos (pow_pos Lambda_pos _) (Real.rpow_pos_of_pos (Q_pos n) _)

/-- `T_g^{ρ_g} = Λ_g`, the defining property of `ρ_g`. -/
private theorem Tg_rpow_rho : Tg ^ rho = Lambda := Real.rpow_logb Tg_pos Tg_one_lt.ne' Lambda_pos

/-- The floor in (6.5) gives `T_g^i ≤ Q^{-1-h}/S* < T_g^{i+1}`, the inequalities stated after
(6.6). -/
theorem native_power_bounds (h : ℝ) (hh : 0 ≤ h) {n : ℕ} (hn : 4 ≤ n) :
    Tg ^ nativeIndex h n ≤ Q n ^ (-1 - h) / S n ∧
      Q n ^ (-1 - h) / S n ≤ Tg * Tg ^ nativeIndex h n := by
  have hlo := Nat.floor_le (SlotColoring.nativeArgument_nonneg h hh hn)
  have hhi := (Nat.lt_floor_add_one (SlotColoring.nativeArgument h n)).le
  have lo := Real.rpow_le_rpow_of_exponent_le Tg_one_lt.le hlo
  have hi := Real.rpow_le_rpow_of_exponent_le Tg_one_lt.le hhi
  have hg : Tg ^ SlotColoring.nativeArgument h n = Q n ^ (-1 - h) / S n :=
    Real.rpow_logb Tg_pos Tg_one_lt.ne'
      (div_pos (Real.rpow_pos_of_pos (Q_pos n) _) (S_pos (by omega)))
  rw [hg, Real.rpow_natCast] at lo
  rw [hg, Real.rpow_add Tg_pos, Real.rpow_natCast, Real.rpow_one] at hi
  exact ⟨lo, by simpa only [nativeIndex, SlotColoring.nativeIndex, mul_comm] using hi⟩

/-- The comparison `c_i ≍ S*⁻¹` of (6.6), in the explicit form `1/(T_g S*) ≤ c_i ≤ 1/S*`. -/
theorem timeCoefficient_bounds (h : ℝ) (hh : 0 ≤ h) {n : ℕ} (hn : 4 ≤ n) :
    1 / (Tg * S n) ≤ timeCoefficient h n ∧ timeCoefficient h n ≤ 1 / S n := by
  obtain ⟨hl, hu⟩ := native_power_bounds h hh hn
  have hQ := (Real.rpow_pos_of_pos (Q_pos n) (1 + h)).le
  have target_times_Q : (Q n ^ (-1 - h) / S n) * Q n ^ (1 + h) = 1 / S n := by
    rw [div_mul_eq_mul_div, ← Real.rpow_add (Q_pos n)]
    norm_num
  constructor
  · have hu' := mul_le_mul_of_nonneg_right hu hQ
    rw [target_times_Q] at hu'
    have hdiv : (1 / S n) / Tg ≤ timeCoefficient h n := by
      apply (div_le_iff₀ Tg_pos).mpr
      simpa [timeCoefficient, mul_assoc, mul_comm, mul_left_comm] using hu'
    simpa only [div_div, mul_comm] using hdiv
  · have hl' := mul_le_mul_of_nonneg_right hl hQ
    simpa only [target_times_Q, timeCoefficient] using hl'

/-- `M_i = ε^{-κ_s} c_i^{ρ_g}`: the radial coefficient is a power of the time coefficient,
up to the small loss `ε^{-κ_s}`. -/
theorem radialCoefficient_eq (h : ℝ) (n : ℕ) :
    radialCoefficient h n = epsilon h n ^ (-kappa) * timeCoefficient h n ^ rho := by
  have hQ := Q_pos n
  have hT : 0 < Tg ^ nativeIndex h n := pow_pos Tg_pos _
  unfold radialCoefficient epsilon timeCoefficient radialExponent
  rw [Real.mul_rpow hT.le (Real.rpow_nonneg hQ.le _),
    ← Real.rpow_pow_comm Tg_pos.le, Tg_rpow_rho, ← Real.rpow_mul hQ.le,
    ← Real.rpow_mul hQ.le, mul_left_comm, ← Real.rpow_add hQ]
  ring_nf

/-- The comparison `M_i ≍ ε^{-κ_s} S*^{-ρ_g}` of (6.6), with explicit constants `1/Λ_g` and `1`. -/
theorem radialCoefficient_bounds (h : ℝ) (hh : 0 ≤ h) {n : ℕ} (hn : 4 ≤ n) :
    epsilon h n ^ (-kappa) * S n ^ (-rho) / Lambda ≤ radialCoefficient h n ∧
      radialCoefficient h n ≤ epsilon h n ^ (-kappa) * S n ^ (-rho) := by
  obtain ⟨hcL, hcU⟩ := timeCoefficient_bounds h hh hn
  have hS := S_pos (n := n) (by omega)
  have hp := (Real.rpow_pos_of_pos (epsilon_pos h n) (-kappa)).le
  have hl := Real.rpow_le_rpow (one_div_nonneg.mpr (mul_pos Tg_pos hS).le) hcL rho_pos.le
  have hu := Real.rpow_le_rpow (timeCoefficient_pos h n).le hcU rho_pos.le
  rw [Real.div_rpow zero_le_one (mul_pos Tg_pos hS).le, Real.one_rpow,
    Real.mul_rpow Tg_pos.le hS.le, Tg_rpow_rho, one_div, mul_inv, ← Real.rpow_neg hS.le,
    inv_mul_eq_div] at hl
  rw [one_div, Real.inv_rpow hS.le, ← Real.rpow_neg hS.le] at hu
  rw [radialCoefficient_eq]
  constructor
  · simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hl hp
  · exact mul_le_mul_of_nonneg_left hu hp

/-- `c_i⁻¹ ≤ T_g S*`. -/
theorem timeCoefficient_inv_upper (h : ℝ) (hh : 0 ≤ h) {n : ℕ} (hn : 4 ≤ n) :
    (timeCoefficient h n)⁻¹ ≤ Tg * S n := by
  simpa using inv_anti₀ (one_div_pos.mpr (mul_pos Tg_pos (S_pos (by omega))))
    (timeCoefficient_bounds h hh hn).1

/-- `M_i⁻¹ ≤ Λ_g ε^{κ_s} S*^{ρ_g}`. -/
theorem radialCoefficient_inv_upper (h : ℝ) (hh : 0 ≤ h) {n : ℕ} (hn : 4 ≤ n) :
    (radialCoefficient h n)⁻¹ ≤ Lambda * epsilon h n ^ kappa * S n ^ rho := by
  have hl := (radialCoefficient_bounds h hh hn).1
  have hpos : 0 < epsilon h n ^ (-kappa) * S n ^ (-rho) / Lambda :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (epsilon_pos h n) _)
      (Real.rpow_pos_of_pos (S_pos (by omega)) _)) Lambda_pos
  have hi := one_div_le_one_div_of_le hpos hl
  have hS : 0 < S n := S_pos (by omega)
  simpa [Real.rpow_neg (epsilon_pos h n).le, Real.rpow_neg hS.le,
    div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hi

/-- The rectangle length `L_s = 2r₀/c_i` of (6.11). -/
def slotLength (r0 h : ℝ) (n : ℕ) : ℝ := 2 * r0 / timeCoefficient h n

/-- `2r₀S* ≤ L_s ≤ 2r₀T_gS*`, so `L_s ≍ S*`. -/
theorem slotLength_bounds (r0 h : ℝ) (hr : 0 ≤ r0) (hh : 0 ≤ h) {n : ℕ} (hn : 4 ≤ n) :
    2 * r0 * S n ≤ slotLength r0 h n ∧ slotLength r0 h n ≤ 2 * r0 * Tg * S n := by
  have hm : 0 ≤ 2 * r0 := by positivity
  have hl := mul_le_mul_of_nonneg_left
    (by simpa using inv_anti₀ (timeCoefficient_pos h n) (timeCoefficient_bounds h hh hn).2) hm
  have hu := mul_le_mul_of_nonneg_left (timeCoefficient_inv_upper h hh hn) hm
  exact ⟨by simpa only [slotLength, div_eq_mul_inv] using hl,
    by simpa only [slotLength, div_eq_mul_inv, mul_assoc] using hu⟩

/-- The carrier frequency `k = ⌈ε^{-1/2}⌉` of (7.2). -/
@[expose] def carrier (h : ℝ) (n : ℕ) : ℕ := Scaling.carrierFrequency (epsilon h n)

/-- `1 ≤ εk² ≤ 4`, so the viscous term `εk²` in (7.5) is of order one. -/
theorem carrier_viscosity_bounds (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    1 ≤ epsilon h n * (carrier h n : ℝ) ^ 2 ∧
      epsilon h n * (carrier h n : ℝ) ^ 2 ≤ 4 := by
  obtain ⟨hl, hu, h4⟩ := Scaling.order_one_viscosity (epsilon_pos h n) (epsilon_le_one h hh n)
  exact ⟨hl, hu.trans h4⟩

/-- `√ε/2 ≤ 1/k ≤ √ε`. -/
theorem carrier_inv_bounds (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    Real.sqrt (epsilon h n) / 2 ≤ 1 / (carrier h n : ℝ) ∧
      1 / (carrier h n : ℝ) ≤ Real.sqrt (epsilon h n) :=
  Scaling.reciprocal_frequency_bounds (epsilon_pos h n) (epsilon_le_one h hh n)

/-- For `h > 0` and `b > 0`, `S*^a ε^b → 0` as `ℓ → ∞`, for every real `a`, since
`S*^a ε^b = ℓ^{2a} exp(-hb log 2 · ℓ)`. -/
theorem slow_power_epsilon_tendsto_zero (h : ℝ) (hh : 0 < h) (a b : ℝ) (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ S n ^ a * epsilon h n ^ b) atTop (𝓝 0) := by
  have key (n : ℕ) : S n ^ a * epsilon h n ^ b =
      (n : ℝ) ^ (2 * a) * Real.exp (-(h * b * Real.log 2) * (n : ℝ)) := by
    unfold epsilon Q SlotColoring.dyadicQ S
    rw [← Real.rpow_mul (Real.rpow_pos_of_pos two_pos _).le, ← Real.rpow_mul zero_le_two,
      Real.rpow_def_of_pos two_pos, ← Real.rpow_natCast_mul (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  have hc : 0 < h * b * Real.log 2 :=
    mul_pos (mul_pos hh hb) (Real.log_pos (by norm_num))
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (2 * a) (h * b * Real.log 2) hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [key, Function.comp_def] using ht

/-- Eventually `S*^a ε^b < δ`. -/
theorem eventually_slow_power_epsilon_lt (h : ℝ) (hh : 0 < h) (a b δ : ℝ)
    (hb : 0 < b) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, S n ^ a * epsilon h n ^ b < δ :=
  (tendsto_order.1 (slow_power_epsilon_tendsto_zero h hh a b hb)).2 δ hδ

/-- For `h > 0`, `S*^a / k → 0` along the dyadic sequence, for every real `a`. -/
theorem slow_power_div_carrier_tendsto_zero (h : ℝ) (hh : 0 < h) (a : ℝ) :
    Tendsto (fun n : ℕ ↦ S n ^ a / (carrier h n : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero
    (fun n ↦ div_nonneg (Real.rpow_nonneg (sq_nonneg (n : ℝ)) a) (Nat.cast_nonneg _))
    (g := fun n : ℕ ↦ S n ^ a * epsilon h n ^ (1 / 2 : ℝ))
  · intro n
    calc
      S n ^ a / (carrier h n : ℝ) = S n ^ a * (1 / (carrier h n : ℝ)) := by ring
      _ ≤ S n ^ a * Real.sqrt (epsilon h n) :=
        mul_le_mul_of_nonneg_left (carrier_inv_bounds h hh.le n).2
          (Real.rpow_nonneg (sq_nonneg (n : ℝ)) a)
      _ = S n ^ a * epsilon h n ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
  · exact slow_power_epsilon_tendsto_zero h hh a (1 / 2) (by norm_num)

end NavierStokes.ChartScales
