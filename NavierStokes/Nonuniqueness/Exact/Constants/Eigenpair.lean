/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Constants.Profile
public import Mathlib.Analysis.InnerProductSpace.Basic
import FloatLib.Tactic.Interval
import PDE.Analysis.Scalar.Powers.Roots

/-!
# Section 4.5.3 of Hou, Wang and Yang: the arithmetic of the eigenpair

## Motivation

Section 4.5.3 of arXiv:2509.25116v3 (pp. 45-47) checks that the eigenpair map of Proposition 2
sends a ball to itself and that the exact eigenvalue stays negative. Do the displays (4.97) to
(4.110) hold, and for which inputs?

## The idea

As in Section 4.5.2, they hold for every input within the printed bounds. The chain has three
kinds of numbers. The certified values come from the two records of `Inputs.lean`. The chosen
numbers `η_v = 0.232`, `R_v = 0.00016`, `a^v = 0.14`, `b^v = 0.0971` and `c^v = 0.007` are
definitions. The quantities of the analysis (`‖∇U‖₂`, `λ_con`, `λ_lin`, `ε₅`, `ε̂`, `ã`) are real
variables, and each display takes the printed bound of what it consumes as a hypothesis: for
instance (4.106) holds for every `g < 0.000445` in the place of `‖∇U‖₂` and every `λ_con` with
`|λ_con| < 0.0000142`. So the analysis can apply a display to its own norms, and the displays
chain exactly as the paper chains them.

Each proof replaces the inputs by their bounds, by monotonicity, and compares two explicit
numbers; where a root or `π` occurs, FloatLib's `interval`
tactic does the comparison in the kernel.

At the end the chain is closed without any hypothesis from the analysis: with the bounds of
`‖U‖₂` and `‖∇U‖₂` that `J` gives, the coefficients satisfy (4.56) and Assumption 7 holds.

## Main results

Scope of all of them: every `ProfileInputs` and `EigenpairInputs` with `Certified`, that is all
data whose certified constants are within the bounds printed in Section 4.5.1.

* `etaV`, `RV`, `aV`, `bV`, `cV`: the chosen numbers of (4.101) and (4.106) to (4.108).
* `forcing_coefficients_le`, `JU_forcing_lt`, `epsHat_lt`: the coefficients `p ≤ 0.107`,
  `q ≤ 0.0319` of the forcing, `J < 10⁻⁵`, and `ε̂ < 1.49·10⁻⁵`.
* `abs_lamCon_lt`: `|λ_con| < 0.0000142`.
* `pFeedback_lt`, `qFeedback_lt`, `eps5_le`, `JU_feedback_lt`, `JU_pFeedback_qFeedback_lt`: the
  coefficients `p < 20.3`, `q < 1.7` of the feedback and `ε₅ ≤ J < 0.00188`.
* `abs_lamLin_lt`, `abs_lamCon_add_lamLin_lt`: `|λ_lin| < 0.00241` and `|λ| < 0.00243`.
* `eigenpair_M1_lt`, `eigenpair_M2_lt`: `M₁ < 0.9028` and `M₂ < 0.0316` for the family `v`.
* `aV_lt`, `aTilde_gt`, `bV_lt`, `lt_cV`, `coefficients`: `a^v`, `b^v`, `c^v`
  satisfy (4.56), and `ã > 0.059`.
* `capacity_factors_gt`, `capacity_gt`, `output_lt`, `margin`: the two factors of (4.59), the
  capacity `> 1.82·10⁻⁵`, the output bound `< 0.000131 < R_v` and the margin of 22 percent.
* `eigenpairBoundedMapping_of_lt`: Assumption 7 holds.
* `lam_add_lt_and_neg`: `λ̄ + λ < -0.1106 < 0` (Step 6 and (4.64)).
* `inner_add_eq_one`, `add_ne_zero_of_inner_eq_zero` (scope: every real inner product space):
  `⟨v̄ + v, v̄⟩ = 1` and `v̄ + v ≠ 0` for a unit `v̄` and `v ⊥ v̄` (p. 47).
* `coefficients_of_certified`, `eigenpairBoundedMapping`: (4.56) and Assumption 7 with the
  bounds from `J` in the places of the analytic quantities.

## Relations

`eigenpair_M1_lt` and `eigenpair_M2_lt` are the instances for the family `v` of
`FamilyInputs.Certified.M1_le` and `M2_le`, as `profile_M1_lt` and `profile_M2_lt` are for `U`. The
bounds `0.000445` of `‖∇U‖₂` and `0.000487` of `‖U‖₂` are `JU_correction_grad_lt` and
`JU_correction_lt`. `EigenpairBoundedMapping.aTilde_pos` and `EigenpairBoundedMapping.sq_lt` of
`Defs.lean` then give the coercivity of the eigenpair form.

## What stays open

Steps 2 and 5 of Section 4.5.3 are the fixed point of Section 4.4 and are not here: that
`|λ_con| ≤ ‖v̄‖_∞ ‖∇U‖₂` ((4.54)), that `|λ_lin|` is below `(M₅ + ε₅/√η_v) R_v` on the ball
((4.61)) and that `ε₅` and `ε̂` are below the values of `J` ((4.52), (4.58)) are hypotheses of
the displays that use them. The paper certifies `M₅` at the mass weight `0.23187` and uses it
at `η_v = 0.232`; here `M₅` is the constant at `η_v`, and the passage between the two weights
belongs to the certificate of (4.87).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact

open Real PDE.Analysis
open scoped RealInnerProductSpace

/-! ## The chosen numbers -/

/-- The weight `η_v = 0.232` of the energy norm of the eigenpair ball ((4.101), p. 46). -/
noncomputable def etaV : ℝ := 232 / 1000

/-- The radius `R_v = 0.00016` of the eigenpair ball ((4.101), p. 46). -/
noncomputable def RV : ℝ := 16 / 100000

/-- The mass coefficient `a^v = 0.14` of the eigenpair form ((4.106), p. 46). -/
noncomputable def aV : ℝ := 14 / 100

/-- The gradient coefficient `b^v = 0.0971` of the eigenpair form ((4.107), p. 47). -/
noncomputable def bV : ℝ := 971 / 10000

/-- The mixed coefficient `c^v = 0.007` of the eigenpair form ((4.108), p. 47). -/
noncomputable def cV : ℝ := 7 / 1000

namespace EigenpairInputs

variable (t : EigenpairInputs) (s : ProfileInputs)

/-- The forcing bound `ε̂ = ε_v + J(a^U, b^U, c^U, ε_U; p, q)` of (4.58), p. 40, with
`p = ‖∇v̄‖_∞ + Θ_F` and `q = ‖v̄‖_∞`. -/
noncomputable def epsHat : ℝ := epsV + JU (t.dvSup + t.ΘF) t.vSup

/-- The bound `ε₅ = (1 + Θ_φ^v) (‖∇v̄‖_∞ N + ‖v̄‖_∞ g)` of (4.52), p. 39, with `N` in the place of
`‖U‖₂` and `g` in the place of `‖∇U‖₂`. -/
noncomputable def eps5 (N g : ℝ) : ℝ := (1 + t.Θφ) * (t.dvSup * N + t.vSup * g)

/-- The coefficient of `‖U₁‖₂` in the bound of `ε₅` (p. 46):
`(1 + Θ_φ^v) (‖∇v̄‖_∞ (1 + Θ_φ^U) + ‖v̄‖_∞ Θ_∇φ^U)`. -/
noncomputable def pFeedback : ℝ := (1 + t.Θφ) * (t.dvSup * (1 + s.Θφ) + t.vSup * s.Θdφ)

/-- The coefficient of `‖∇U₁‖₂` in the bound of `ε₅` (p. 46): `(1 + Θ_φ^v) ‖v̄‖_∞`. -/
noncomputable def qFeedback : ℝ := (1 + t.Θφ) * t.vSup

end EigenpairInputs

section Eigenpair

variable {s : ProfileInputs} {t : EigenpairInputs}

/-! ## Step 1: the forcing -/

/-- **(4.97), p. 45**: the coefficients of the forcing bound (4.58) satisfy
`‖∇v̄‖_∞ + Θ_F ≤ 0.0432 + 0.0638 = 0.107` and `‖v̄‖_∞ ≤ 0.0319`. -/
theorem forcing_coefficients_le (ht : t.Certified) : t.dvSup + t.ΘF ≤ 107 / 1000 ∧
    t.vSup ≤ 319 / 10000 :=
  ⟨by linarith [ht.dvSup_le, ht.ΘF_le], ht.vSup_le⟩

/-- **The joint bound of the forcing** (p. 45): `J(a^U, b^U, c^U, ε_U; 0.107, 0.0319) < 10⁻⁵`,
checked by `interval`. -/
theorem JU_forcing_lt : JU (107 / 1000) (319 / 10000) < 1 / 10 ^ 5 := by
  rw [JU, J, aU, bU, cU, epsU]
  interval

/-- The forcing bound `ε̂` is nonnegative. -/
theorem epsHat_nonneg (ht : t.Certified) : 0 ≤ t.epsHat :=
  add_nonneg (by rw [epsV]; interval)
    (JU_nonneg (add_nonneg ht.dvSup_nonneg ht.ΘF_nonneg) ht.vSup_nonneg)

/-- **(4.98), p. 45**: `ε̂ = ε_v + J(a^U, b^U, c^U, ε_U; p, q) < 4.81·10⁻⁶ + 10⁻⁵ < 1.49·10⁻⁵`,
by (4.97), the monotonicity of `J` and `JU_forcing_lt`. -/
theorem epsHat_lt (ht : t.Certified) : t.epsHat < 149 / 10 ^ 7 := by
  have h1 : JU (t.dvSup + t.ΘF) t.vSup ≤ JU (107 / 1000) (319 / 10000) :=
    JU_le_JU (add_nonneg ht.dvSup_nonneg ht.ΘF_nonneg) (forcing_coefficients_le ht).1 ht.vSup_nonneg
      (forcing_coefficients_le ht).2
  have h2 := JU_forcing_lt
  rw [EigenpairInputs.epsHat, epsV]
  linarith

/-! ## Step 2: the eigenvalue feedback on the input ball -/

/-- **(4.99), p. 46**: `|λ_con| ≤ ‖v̄‖_∞ ‖∇U‖₂ ≤ 0.0319 · 0.000445 < 0.0000142`, for every `g` in
the place of `‖∇U‖₂` that is below the bound `0.000445` of (4.96). The first inequality is
(4.54) and is a hypothesis. -/
theorem abs_lamCon_lt (ht : t.Certified) {lcon g : ℝ} (h54 : |lcon| ≤ t.vSup * g)
    (hg : g < 445 / 10 ^ 6) : |lcon| < 142 / 10 ^ 7 :=
  h54.trans_lt (((mul_le_mul_of_nonneg_left hg.le ht.vSup_nonneg).trans
    (mul_le_mul_of_nonneg_right ht.vSup_le (by interval))).trans_lt (by interval))

/-- The coefficient `p` of the feedback is nonnegative. -/
theorem pFeedback_nonneg (hs : s.Certified) (ht : t.Certified) : 0 ≤ t.pFeedback s := by
  have := ht.Θφ_nonneg
  have := ht.dvSup_nonneg
  have := hs.Θφ_nonneg
  have := ht.vSup_nonneg
  have := hs.Θdφ_nonneg
  unfold EigenpairInputs.pFeedback
  positivity

/-- The coefficient `q` of the feedback is nonnegative. -/
theorem qFeedback_nonneg (ht : t.Certified) : 0 ≤ t.qFeedback := by
  have := ht.Θφ_nonneg
  have := ht.vSup_nonneg
  unfold EigenpairInputs.qFeedback
  positivity

/-- **The first coefficient of (4.100)** (p. 46):
`(1 + Θ_φ^v) (‖∇v̄‖_∞ (1 + Θ_φ^U) + ‖v̄‖_∞ Θ_∇φ^U) ≤ 53.1 · (0.0432 · 5.29 + 0.0319 · 4.8) <
20.3`. -/
theorem pFeedback_lt (hs : s.Certified) (ht : t.Certified) : t.pFeedback s < 203 / 10 := by
  have h1 : t.pFeedback s ≤
      (1 + 521 / 10) * (432 / 10000 * (1 + 429 / 100) + 319 / 10000 * (48 / 10)) := by
    have := ht.Θφ_nonneg
    have := ht.Θφ_le
    have := ht.dvSup_nonneg
    have := ht.dvSup_le
    have := hs.Θφ_nonneg
    have := hs.Θφ_le
    have := ht.vSup_nonneg
    have := ht.vSup_le
    have := hs.Θdφ_nonneg
    have := hs.Θdφ_le
    unfold EigenpairInputs.pFeedback
    gcongr
  exact h1.trans_lt (by interval)

/-- **The second coefficient of (4.100)** (p. 46): `(1 + Θ_φ^v) ‖v̄‖_∞ ≤ 53.1 · 0.0319 < 1.7`. -/
theorem qFeedback_lt (ht : t.Certified) : t.qFeedback < 17 / 10 := by
  have h1 : t.qFeedback ≤ (1 + 521 / 10) * (319 / 10000) := by
    have := ht.Θφ_nonneg
    have := ht.Θφ_le
    have := ht.vSup_nonneg
    have := ht.vSup_le
    unfold EigenpairInputs.qFeedback
    gcongr
  exact h1.trans_lt (by interval)

/-- **(4.52) with (4.44)** (p. 46, "(4.52) and (4.44) give coefficients"): if `N ≤ (1 + Θ_φ^U) x`
and `g ≤ Θ_∇φ^U x + y`, as (4.44) says of `N = ‖U‖₂` and `g = ‖∇U‖₂` with `x = ‖U₁‖₂` and
`y = ‖∇U₁‖₂`, then `ε₅ ≤ p x + q y` with the two coefficients of the feedback. -/
theorem eps5_le (ht : t.Certified) {x y N g : ℝ} (hN : N ≤ (1 + s.Θφ) * x)
    (hg : g ≤ s.Θdφ * x + y) : t.eps5 N g ≤ t.pFeedback s * x + t.qFeedback * y := by
  have h1 : t.eps5 N g ≤
      (1 + t.Θφ) * (t.dvSup * ((1 + s.Θφ) * x) + t.vSup * (s.Θdφ * x + y)) := by
    have := ht.Θφ_nonneg
    have := ht.dvSup_nonneg
    have := ht.vSup_nonneg
    unfold EigenpairInputs.eps5
    gcongr
  exact h1.trans_eq (by unfold EigenpairInputs.pFeedback EigenpairInputs.qFeedback; ring)

/-- **The joint bound of the feedback** (p. 46): `J(a^U, b^U, c^U, ε_U; 20.3, 1.7) < 0.00188`,
checked by `interval`. -/
theorem JU_feedback_lt : JU (203 / 10) (17 / 10) < 188 / 10 ^ 5 := by
  rw [JU, J, aU, bU, cU, epsU]
  interval

/-- **(4.100), p. 46**: `J(a^U, b^U, c^U, ε_U; p, q) < 0.00188` at the two coefficients of the
feedback, which bounds `ε₅ ≤ p ‖U₁‖₂ + q ‖∇U₁‖₂`. -/
theorem JU_pFeedback_qFeedback_lt (hs : s.Certified) (ht : t.Certified) :
    JU (t.pFeedback s) t.qFeedback < 188 / 10 ^ 5 :=
  (JU_le_JU (pFeedback_nonneg hs ht) (pFeedback_lt hs ht).le (qFeedback_nonneg ht)
    (qFeedback_lt ht).le).trans_lt JU_feedback_lt

/-- The linear feedback on the ball: `(M₅ + ε₅ / √η_v) R_v ≤ (15 + 0.00188 / √0.232) · 0.00016 <
0.00241` for every `ε₅ < 0.00188`, the arithmetic of (4.102). -/
theorem feedback_lt (ht : t.Certified) {ε₅ : ℝ} (hε : ε₅ < 188 / 10 ^ 5) :
    (t.M₅ + ε₅ / √etaV) * RV < 241 / 10 ^ 5 := by
  have h1 : (t.M₅ + ε₅ / √etaV) * RV ≤ (15 + 188 / 10 ^ 5 / √etaV) * RV := by
    have := ht.M₅_le
    have := hε.le
    have : (0 : ℝ) ≤ RV := by rw [RV]; interval
    gcongr
  have h2 : (15 + 188 / 10 ^ 5 / √etaV) * RV < 241 / 10 ^ 5 := by
    rw [etaV, RV]
    interval
  exact h1.trans_lt h2

/-- **(4.102), p. 46**: `|λ_lin| ≤ (M₅ + ε₅ / √η_v) R_v < 0.00241`, uniformly on the ball, for
every `ε₅ < 0.00188`. The first inequality is (4.61) and is a hypothesis. -/
theorem abs_lamLin_lt (ht : t.Certified) {llin ε₅ : ℝ} (h61 : |llin| ≤ (t.M₅ + ε₅ / √etaV) * RV)
    (hε : ε₅ < 188 / 10 ^ 5) : |llin| < 241 / 10 ^ 5 :=
  h61.trans_lt (feedback_lt ht hε)

/-- **(4.103), p. 46**: `|λ| ≤ |λ_con| + |λ_lin| ≤ 0.0000142 + 0.00241 < 0.00243`. -/
theorem abs_lamCon_add_lamLin_lt {lcon llin : ℝ} (h1 : |lcon| < 142 / 10 ^ 7)
    (h2 : |llin| < 241 / 10 ^ 5) :
    |lcon + llin| < 243 / 10 ^ 5 :=
  (abs_add_le lcon llin).trans_lt (by linarith)

/-! ## Step 3: coercivity of the eigenpair map -/

/-- **(4.104), p. 46**: `M₁ ≤ 4.47 · 0.1024 + 0.445 / (1 - 2.8·10⁻⁷)² < 0.9028` for the family
`v`. -/
theorem eigenpair_M1_lt (ht : t.Certified) : t.M1 < 9028 / 10000 :=
  (ht.M1_le (by interval)).trans_lt (by interval)

/-- **(4.105), p. 46**: `M₂ ≤ 0.005 · 0.9028 + 2.8·10⁻⁷ · 4.47 + 0.027 < 0.0316` for the family
`v`. -/
theorem eigenpair_M2_lt (ht : t.Certified) : t.M2 < 316 / 10 ^ 4 :=
  (ht.M2_le (eigenpair_M1_lt ht).le).trans_lt (by interval)

/-- `1 / (2π√3) ≤ 0.092`, the rounding that (4.106) and (4.107) use. -/
theorem one_div_two_pi_sqrt_three_le : 1 / (2 * π * √3) ≤ 92 / 1000 := by
  interval

/-- `g / (2π√3) ≤ 0.092 · 0.000445` for `0 ≤ g < 0.000445`. -/
theorem div_two_pi_sqrt_three_le {g : ℝ} (hg₀ : 0 ≤ g) (hg : g < 445 / 10 ^ 6) :
    g / (2 * π * √3) ≤ 92 / 1000 * (445 / 10 ^ 6) :=
  calc g / (2 * π * √3) = 1 / (2 * π * √3) * g := by ring
    _ ≤ 92 / 1000 * (445 / 10 ^ 6) :=
      mul_le_mul one_div_two_pi_sqrt_three_le hg.le hg₀ (by interval)

/-- **(4.106), first line, p. 46**: `1/4 - η₁ - λ̄ - M₂ - ‖∇U‖₂ / (2π√3) - Θ_s |λ_con| ≥
0.25 - 0.1909 + 0.1131 - 0.0316 - 0.092 · 0.000445 - 33.6 · 0.0000142 > 0.14 = a^v`, for every
`g` in the place of `‖∇U‖₂` with `0 ≤ g < 0.000445` and every `λ_con` with
`|λ_con| < 0.0000142`. -/
theorem aV_lt (ht : t.Certified) {g lcon : ℝ} (hg₀ : 0 ≤ g) (hg : g < 445 / 10 ^ 6)
    (hl : |lcon| < 142 / 10 ^ 7) :
    aV < 1 / 4 - eta1 - t.lam - t.M2 - g / (2 * π * √3) - t.Θs * |lcon| := by
  have h1 := eigenpair_M2_lt ht
  have h2 := div_two_pi_sqrt_three_le hg₀ hg
  have h3 : t.Θs * |lcon| ≤ 336 / 10 * (142 / 10 ^ 7) :=
    mul_le_mul ht.Θs_le hl.le (abs_nonneg _) (by interval)
  have h4 := ht.lam_le
  rw [aV, eta1]
  linarith

/-- **(4.106), second line, p. 46**: `ã = a^v - Θ_s (M₅ + ε₅ / √η_v) R_v ≥
0.14 - 33.6 · 0.00241 > 0.059`, for every `ε₅ < 0.00188`. -/
theorem aTilde_gt (ht : t.Certified) {ε₅ : ℝ} (hε : ε₅ < 188 / 10 ^ 5) :
    59 / 1000 < aTilde aV t.Θs t.M₅ ε₅ etaV RV := by
  have h1 : t.Θs * ((t.M₅ + ε₅ / √etaV) * RV) ≤ 336 / 10 * (241 / 10 ^ 5) :=
    (mul_le_mul_of_nonneg_left (feedback_lt ht hε).le ht.Θs_nonneg).trans
      (mul_le_mul_of_nonneg_right ht.Θs_le (by interval))
  rw [aTilde, aV, mul_assoc]
  linarith

/-- **(4.107), p. 47**: `1 - M₁ - ‖∇U‖₂ / (2π√3) ≥ 1 - 0.9028 - 0.092 · 0.000445 > 0.0971 = b^v`,
for every `g` in the place of `‖∇U‖₂` with `0 ≤ g < 0.000445`. -/
theorem bV_lt (ht : t.Certified) {g : ℝ} (hg₀ : 0 ≤ g) (hg : g < 445 / 10 ^ 6) :
    bV < 1 - t.M1 - g / (2 * π * √3) := by
  have h1 := eigenpair_M1_lt ht
  have h2 := div_two_pi_sqrt_three_le hg₀ hg
  rw [bV]
  linarith

/-- **(4.108), p. 47**: `(2 K₄ / √3) ‖∇U‖₂ √(Θ_φ Θ_∇φ) ≤
4 / (3^{5/4} π) · 0.000445 · √(52.1 · 45.6) < 0.007 = c^v`, for every constant `K₄` of Lemma 6
with `0 ≤ K₄ ≤ 2 / (3^{3/4} π)` and every `g` in the place of `‖∇U‖₂` with `0 ≤ g < 0.000445`.
The last comparison is checked by `interval`. -/
theorem lt_cV (ht : t.Certified) {K₄ g : ℝ} (hK₀ : 0 ≤ K₄)
    (hK : K₄ ≤ 2 / (3 ^ (3 / 4 : ℝ) * π)) (hg₀ : 0 ≤ g) (hg : g < 445 / 10 ^ 6) :
    2 / √3 * K₄ * g * √(t.Θφ * t.Θdφ) < cV := by
  have h1 : 2 / √3 * K₄ * g * √(t.Θφ * t.Θdφ) ≤
      2 / √3 * (2 / (3 ^ (3 / 4 : ℝ) * π)) * (445 / 10 ^ 6) * √(521 / 10 * (456 / 10)) := by
    have := ht.Θφ_nonneg
    have := ht.Θφ_le
    have := ht.Θdφ_nonneg
    have := ht.Θdφ_le
    have := hg.le
    have := hK₀
    gcongr
  exact h1.trans_lt (by
    rw [cV, rpow_three_quarters_eq_sqrt_mul (by interval)]
    interval)

/-- **The choice (4.56) is admissible** (p. 46, "(4.56) permits `a^v = 0.14`"): the chosen
`a^v`, `b^v`, `c^v` satisfy (4.56), for every `g` in the place of `‖∇U‖₂` with
`0 ≤ g < 0.000445`, every `λ_con` with `|λ_con| < 0.0000142` and every `K₄ ≤ 2 / (3^{3/4} π)`.
This is (4.106), (4.107) and (4.108) together. -/
theorem coefficients (ht : t.Certified) {K₄ g lcon : ℝ} (hK₀ : 0 ≤ K₄)
    (hK : K₄ ≤ 2 / (3 ^ (3 / 4 : ℝ) * π)) (hg₀ : 0 ≤ g) (hg : g < 445 / 10 ^ 6)
    (hl : |lcon| < 142 / 10 ^ 7) :
    Coefficients K₄ eta1 t.lam t.M1 t.M2 g t.Θs |lcon| t.Θφ t.Θdφ aV bV cV where
  a_le := (aV_lt ht hg₀ hg hl).le
  b_le := (bV_lt ht hg₀ hg).le
  le_c := (lt_cV ht hK₀ hK hg₀ hg).le

/-! ## Step 4: invariance of the eigenpair ball -/

/-- **(4.109), p. 47**: `ã - η_v b^v > 0.0364` and `b^v - c^v / (2√η_v) > 0.0898`, for every
`ã > 0.059`. -/
theorem capacity_factors_gt {ã : ℝ} (hã : 59 / 1000 < ã) :
    364 / 10 ^ 4 < ã - etaV * bV ∧ 898 / 10 ^ 4 < bV - cV / (2 * √etaV) := by
  refine ⟨by rw [etaV, bV]; linarith, ?_⟩
  rw [bV, cV, etaV]
  interval

/-- **(4.110), p. 47**: the capacity of the ball,
`2 R_v √((ã - η_v b^v) (b^v - c^v / (2√η_v))) > 1.82·10⁻⁵`, for every `ã > 0.059`. With
`ε̂ < 1.49·10⁻⁵` from (4.98) this is the whole display. -/
theorem capacity_gt {ã : ℝ} (hã : 59 / 1000 < ã) :
    182 / 10 ^ 7 < 2 * RV * √((ã - etaV * bV) * (bV - cV / (2 * √etaV))) := by
  obtain ⟨h1, h2⟩ := capacity_factors_gt hã
  have h3 : (364 / 10 ^ 4 : ℝ) * (898 / 10 ^ 4) ≤
      (ã - etaV * bV) * (bV - cV / (2 * √etaV)) :=
    mul_le_mul h1.le h2.le (by interval) (by linarith)
  have h4 : (182 / 10 ^ 7 : ℝ) < 2 * RV * √(364 / 10 ^ 4 * (898 / 10 ^ 4)) := by
    rw [RV]
    interval
  exact h4.trans_le (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h3) (by rw [RV]; interval))

/-- **Assumption 7 holds** (p. 47, "This verifies the bounded mapping conditions in
Assumption 7") for the chosen `η_v`, `R_v`, `a^v`, `b^v`, `c^v`, every `ε₅ < 0.00188` and every
`0 ≤ ε̂ < 1.49·10⁻⁵`. The capacity inequality of (4.59) is the square of (4.110). -/
theorem eigenpairBoundedMapping_of_lt (ht : t.Certified) {ε₅ εh : ℝ} (hε₅ : ε₅ < 188 / 10 ^ 5)
    (hεh₀ : 0 ≤ εh)
    (hεh : εh < 149 / 10 ^ 7) : EigenpairBoundedMapping etaV RV aV bV cV t.Θs t.M₅ ε₅ εh where
  η_pos := by rw [etaV]; interval
  R_pos := by rw [RV]; interval
  lt_b := by linarith [(capacity_factors_gt (aTilde_gt ht hε₅)).2]
  capacity := by
    have hã := aTilde_gt ht hε₅
    obtain ⟨h1, h2⟩ := capacity_factors_gt hã
    have h3 := capacity_gt hã
    have hP : 0 ≤ (aTilde aV t.Θs t.M₅ ε₅ etaV RV - etaV * bV) * (bV - cV / (2 * √etaV)) :=
      mul_nonneg (by linarith) (by linarith)
    have hR : (0 : ℝ) < RV := by rw [RV]; interval
    have h4 := pow_lt_pow_left₀ (hεh.trans (lt_trans (by interval) h3)) hεh₀ two_ne_zero
    rw [mul_pow, mul_pow, sq_sqrt hP] at h4
    rw [div_lt_iff₀ (by positivity)]
    linarith

/-- **The output of the map stays inside the ball** (p. 47):
`ε̂ / (2 √((ã - η_v b^v) (b^v - c^v / (2√η_v)))) < 1.49·10⁻⁵ / (2 √(0.0364 · 0.0898)) <
0.000131 < 0.00016 = R_v`, for every `ã > 0.059` and every `ε̂ < 1.49·10⁻⁵`. -/
theorem output_lt {ã εh : ℝ} (hã : 59 / 1000 < ã) (hεh : εh < 149 / 10 ^ 7) :
    εh / (2 * √((ã - etaV * bV) * (bV - cV / (2 * √etaV)))) < 131 / 10 ^ 6 ∧
      131 / 10 ^ 6 < RV := by
  obtain ⟨h1, h2⟩ := capacity_factors_gt hã
  have h3 : (364 / 10 ^ 4 : ℝ) * (898 / 10 ^ 4) ≤
      (ã - etaV * bV) * (bV - cV / (2 * √etaV)) :=
    mul_le_mul h1.le h2.le (by interval) (by linarith)
  have h4 : (0 : ℝ) < 2 * √(364 / 10 ^ 4 * (898 / 10 ^ 4)) := by positivity
  have h5 : 2 * √(364 / 10 ^ 4 * (898 / 10 ^ 4)) ≤
      2 * √((ã - etaV * bV) * (bV - cV / (2 * √etaV))) :=
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt h3) (by interval)
  have h6 : (149 / 10 ^ 7 : ℝ) / (2 * √(364 / 10 ^ 4 * (898 / 10 ^ 4))) < 131 / 10 ^ 6 := by
    interval
  exact ⟨((div_lt_div_of_pos_right hεh (h4.trans_le h5)).trans_le
    (div_le_div_of_nonneg_left (by interval) h4 h5)).trans h6, by rw [RV]; interval⟩

/-- **The margin of the ball** (p. 47): the capacity exceeds the forcing bound `1.49·10⁻⁵` by
more than `3.3·10⁻⁶`, which is more than 22 percent of that bound. -/
theorem margin {ã : ℝ} (hã : 59 / 1000 < ã) :
    33 / 10 ^ 7 < 2 * RV * √((ã - etaV * bV) * (bV - cV / (2 * √etaV))) - 149 / 10 ^ 7 ∧
      (22 / 100 : ℝ) * (149 / 10 ^ 7) < 33 / 10 ^ 7 :=
  ⟨by linarith [capacity_gt hã], by interval⟩

/-! ## Step 6: instability and nontriviality -/

/-- **(4.64) and Step 6, p. 47**: `λ̃ = λ̄ + λ ≤ -0.1131 + 0.00243 < -0.1106 < 0`, for every `λ`
with `|λ| < 0.00243` as in (4.103). The exact eigenvalue is negative. -/
theorem lam_add_lt_and_neg (ht : t.Certified) {l : ℝ} (hl : |l| < 243 / 10 ^ 5) :
    t.lam + l < -(1106 / 10 ^ 4) ∧ t.lam + l < 0 := by
  have h1 := ht.lam_le
  have h2 := (le_abs_self l).trans_lt hl
  constructor <;> linarith

/-- **`⟨v̄ + v, v̄⟩ = 1`** (p. 47, "By (4.10) and Assumption 1"), in every real inner product
space: for a unit vector `v̄` and a `v` orthogonal to it. -/
theorem inner_add_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {vbar v : E}
    (h1 : ‖vbar‖ = 1) (h2 : ⟪v, vbar⟫ = 0) : ⟪vbar + v, vbar⟫ = 1 := by
  rw [inner_add_left, real_inner_self_eq_norm_sq, h1, h2]
  norm_num

/-- **The eigenfunction is nonzero** (p. 47): `v̄ + v ≠ 0` for a unit vector `v̄` and a `v`
orthogonal to it, because `⟨v̄ + v, v̄⟩ = 1`. -/
theorem add_ne_zero_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {vbar v : E} (h1 : ‖vbar‖ = 1) (h2 : ⟪v, vbar⟫ = 0) : vbar + v ≠ 0 := fun h ↦ by
  have h3 := inner_add_eq_one h1 h2
  rw [h, inner_zero_left] at h3
  exact zero_ne_one h3

/-! ## The chain without hypotheses from the analysis -/

/-- **(4.56) from the certified inputs alone**: with the bound `J(…; Θ_∇φ^U, 1)` of (4.96) in the
place of `‖∇U‖₂` and `‖v̄‖_∞` times it in the place of `|λ_con|`, the chosen `a^v`, `b^v`, `c^v`
satisfy (4.56). -/
theorem coefficients_of_certified (hs : s.Certified) (ht : t.Certified) {K₄ : ℝ} (hK₀ : 0 ≤ K₄)
    (hK : K₄ ≤ 2 / (3 ^ (3 / 4 : ℝ) * π)) :
    Coefficients K₄ eta1 t.lam t.M1 t.M2 (JU s.Θdφ 1) t.Θs (t.vSup * JU s.Θdφ 1) t.Θφ t.Θdφ
      aV bV cV := by
  have hg₀ : 0 ≤ JU s.Θdφ 1 := JU_nonneg hs.Θdφ_nonneg zero_le_one
  have hl₀ : 0 ≤ t.vSup * JU s.Θdφ 1 := mul_nonneg ht.vSup_nonneg hg₀
  have hl := abs_lamCon_lt ht (abs_of_nonneg hl₀).le (JU_correction_grad_lt hs)
  have h := coefficients ht hK₀ hK hg₀ (JU_correction_grad_lt hs) hl
  rwa [abs_of_nonneg hl₀] at h

/-- **Assumption 7 from the certified inputs alone**: with the bound `J(…; p, q)` of (4.100) in
the place of `ε₅` and the forcing bound `ε̂` of (4.58), Assumption 7 holds. -/
theorem eigenpairBoundedMapping (hs : s.Certified) (ht : t.Certified) :
    EigenpairBoundedMapping etaV RV aV bV cV t.Θs t.M₅ (JU (t.pFeedback s) t.qFeedback) t.epsHat :=
  eigenpairBoundedMapping_of_lt ht (JU_pFeedback_qFeedback_lt hs ht) (epsHat_nonneg ht)
      (epsHat_lt ht)

end Eigenpair

end NavierStokes.Nonuniqueness.Exact
