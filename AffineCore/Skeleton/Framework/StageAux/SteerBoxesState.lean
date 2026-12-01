/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CosineBound

public import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
public import AffineCore.Skeleton.Framework.StageAux.SteerAlong

/-!
# The steer coefficients at a state in the boxes

The steer model writes `χ' = Γ (c₁ W + d₁)` and `W' = Γ (c₂ (κ - ζ_0)/(κ χ) + d₂)`, and the ratio
`c₃ = κ₀ / κ` converts `ζ_0 / κ₀` into `ζ_0 / κ`. The coefficients at a state are `c1St`, `c2St`,
`c3St`, `d1St` and `d2St`, built from the pieces `chiSt`, `kapSt = χ sin(gap)` and `epsASt`, and
they are bounded at any state in the assumed steer boxes.

The box readers (`vartheta_box`, `rhoDrift_box`, `Aratio_box`, `chiRatio_box`, `phiTop_box`) give
the windows of the steer boxes in these terms. The wedge identity `κ ‖ζ_prev‖ = κ₀ ‖ζ_prev(x0)‖`
turns `κ / κ₀` into `e^{-Δrho}` for the drift `Δrho` of the previous layer (`kapSt_div_eq_exp`).
`coefBoxes_state` then puts `c₁`, `c₂` and `c₃` within `dC1`, `dC2` and `dC3` of `1`, and
`d1St_box`, `d2St_box_relaxed` bound the remainders.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerBoxesState

open BoxesGeneric SteerAlong Protocol Protocol.StageSetup

/-- If `|p - 1| ≤ a` and `|q - 1| ≤ b`, then `|p q - 1| ≤ a + b + a b`. -/
theorem mul_sub_one_abs_le {p q a b : ℝ} (hp : |p - 1| ≤ a) (hq : |q - 1| ≤ b) :
    |p * q - 1| ≤ a + b + a * b := by
  have h : p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) := by ring
  rw [h]
  have ha : 0 ≤ a := (abs_nonneg _).trans hp
  calc |(p - 1) * (q - 1) + (p - 1) + (q - 1)|
      ≤ |(p - 1) * (q - 1)| + |p - 1| + |q - 1| := by grind
    _ ≤ a * b + a + b := by
        rw [abs_mul]
        have := mul_le_mul hp hq (abs_nonneg _) ha
        linarith
    _ = a + b + a * b := by ring

/-- If `|x| ≤ θ`, then `|cos x - 1| ≤ θ^2 / 2`. -/
private theorem cos_sub_one_abs_le_of_abs_le {x θ : ℝ} (h : |x| ≤ θ) :
    |Real.cos x - 1| ≤ θ ^ 2 / 2 := by
  refine (BoussinesqBlowup.Analysis.abs_cos_sub_one_le_sq_div_two x).trans ?_
  have := sq_abs x
  nlinarith [abs_nonneg x, (abs_nonneg x).trans h]

/-- If `|d| ≤ A`, then `|e^d - 1| ≤ e^A - 1`. -/
private theorem exp_window_abs_le {d A : ℝ} (hd : |d| ≤ A) : |Real.exp d - 1| ≤ Real.exp A - 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  rw [abs_le]
  constructor
  · have h3 : Real.exp (-A) ≤ Real.exp d := Real.exp_le_exp.2 h1
    have h6 : 1 ≤ Real.exp A + Real.exp (-A) - 1 := by
      nlinarith [Real.add_one_le_exp A, Real.add_one_le_exp (-A)]
    nlinarith
  · linarith [Real.exp_le_exp.2 h2]

/-- The length `χ = ‖ζ_top‖` of the top covector at a state. -/
@[expose] def chiSt {m : ℕ} (P : Planting (m + 1)) (y : StageState (m + 1)) : ℝ :=
  ‖Readings.zeta P y (Fin.last m)‖

/-- `κ = χ sin(gap)` at a state, with `gap` the tilt gap `relTiltTop`. -/
@[expose] def kapSt {m : ℕ} (hm : 1 ≤ m) (P : Planting (m + 1)) (y : StageState (m + 1)) : ℝ :=
  chiSt P y * Real.sin (relTiltTop hm P y)

/-- The relative deviation `Aamp_{m-1} / σ^2 - 1` of the previous amplitude at a state. -/
@[expose]
def epsASt {m : ℕ} (hm : 1 ≤ m) (P : Planting (m + 1)) (y : StageState (m + 1)) (σ : ℝ) : ℝ :=
  Readings.Aamp P y ⟨m - 1, by omega⟩ / σ ^ 2 - 1

/-- The coefficient `c₁ = ramp_{m-1} κ cos(gap) / κ₀` of `W` in the equation M1 for `χ`. -/
@[expose]
def c1St {m : ℕ} (eta : ℝ → ℝ) (hm : 1 ≤ m) (P : Planting (m + 1)) (t : ℝ) (y : StageState (m + 1))
    (κ₀ : ℝ) : ℝ :=
  Readings.ramp eta P t ⟨m - 1, by omega⟩ * kapSt hm P y * Real.cos (relTiltTop hm P y) / κ₀

/-- The coefficient `c₂ = (1 + epsA) κ / κ₀` in the equation M2 for `W`. -/
@[expose]
def c2St {m : ℕ} (hm : 1 ≤ m) (P : Planting (m + 1)) (y : StageState (m + 1)) (σ κ₀ : ℝ) : ℝ :=
  (1 + epsASt hm P y σ) * kapSt hm P y / κ₀

/-- The coefficient `c₃ = κ₀ / κ`. -/
@[expose]
def c3St {m : ℕ} (hm : 1 ≤ m) (P : Planting (m + 1)) (y : StageState (m + 1)) (κ₀ : ℝ) : ℝ :=
  κ₀ / kapSt hm P y

/-- The remainder `d₁ = χ oldE2 / Γ` in the equation M1, the stretch of the top covector by the old
layers. -/
@[expose] def d1St {m : ℕ} (eta : ℝ → ℝ) (P : Planting (m + 1)) (t : ℝ) (y : StageState (m + 1))
    (Γ : ℝ) : ℝ :=
  chiSt P y * oldE2 eta P t y / Γ

/-- The second-order remainder `(ζ_0 (1 - cos gap) - κ (1 - cos tiltTop)) / χ` of the expansion of
`-sin(tiltPrev)`. -/
@[expose] def RSt {m : ℕ} (hm : 1 ≤ m) (P : Planting (m + 1)) (y : StageState (m + 1)) : ℝ :=
  (Readings.zeta P y (Fin.last m) 0 * (1 - Real.cos (relTiltTop hm P y)) -
    kapSt hm P y * (1 - Real.cos (tiltTop P y))) / chiSt P y

/-- The remainder `d₂ = (1 + epsA) R / κ₀` in the equation M2. -/
@[expose]
def d2St {m : ℕ} (hm : 1 ≤ m) (P : Planting (m + 1)) (y : StageState (m + 1)) (σ κ₀ : ℝ) : ℝ :=
  (1 + epsASt hm P y σ) * RSt hm P y / κ₀

/-- The relative tilt `varthetaIdx` of the top layer is `relTiltTop`. -/
theorem varthetaIdx_last_eq {j : ℕ} (hj : 1 ≤ j) (P : Planting (j + 1)) (y : StageState (j + 1)) :
    varthetaIdx P y (Fin.last j) = relTiltTop hj P y := by
  unfold varthetaIdx
  rw [dite_eq_right (by simp [Fin.val_last]; omega)]
  rfl

/-- In the assumed steer boxes the tilt gap lies in `[vthTopLoA s_j, vthTopHiA s_j]`, with `s_j` the
tilt scale. -/
theorem vartheta_box {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ} {y : StageState (j + 1)}
    (hj : 1 ≤ j) (hIn : (steerBoxes c pd j).InAssumed y) :
    c.vthTopLoA * tiltScaleAt pd j ≤ relTiltTop hj (setupAt pd j).P y ∧
      relTiltTop hj (setupAt pd j).P y ≤ c.vthTopHiA * tiltScaleAt pd j := by
  have h := bound_of_inAssumed_steer hIn (spec_varthetaTopS_mem c pd j)
  rw [← varthetaIdx_last_eq hj]
  exact h

/-- In the assumed steer boxes the log length of the previous covector has drifted by at most
`rhoDriftPrevA` from its value at the start of the stage. -/
theorem rhoDrift_box {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ} {y : StageState (j + 1)}
    (hIn : (steerBoxes c pd j).InAssumed y) :
    -c.carried.rhoDriftPrevA ≤
        Readings.rho (setupAt pd j).P y (prevIdx j) -
          Readings.rho (setupAt pd j).P (setupAt pd j).x0 (prevIdx j) ∧
      Readings.rho (setupAt pd j).P y (prevIdx j) -
          Readings.rho (setupAt pd j).P (setupAt pd j).x0 (prevIdx j) ≤ c.carried.rhoDriftPrevA :=
  bound_of_inAssumed_steer hIn (spec_rhoDriftPrev_mem_steer c pd j)

/-- In the assumed steer boxes the previous amplitude satisfies
`|Aamp_{j-1} / σ_{j-1}^2 - 1| ≤ aPrevTolA`. -/
theorem Aratio_box {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ} {y : StageState (j + 1)}
    (hIn : (steerBoxes c pd j).InAssumed y) :
    1 - c.carried.aPrevTolA ≤ Readings.Aamp (setupAt pd j).P y (prevIdx j) / sigAt pd (j - 1) ^ 2 ∧
      Readings.Aamp (setupAt pd j).P y (prevIdx j) / sigAt pd (j - 1) ^ 2 ≤
        1 + c.carried.aPrevTolA :=
  bound_of_inAssumed_steer hIn (spec_AratioPrev_mem_steer c pd j)

/-- In the assumed steer boxes the top length lies in `[chiRatLoA, chiRatHiA]` times its value
`steerChi1` at the start of the steer. -/
theorem chiRatio_box {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ} {y : StageState (j + 1)}
    (hIn : (steerBoxes c pd j).InAssumed y) :
    c.chiRatLoA ≤ ‖Readings.zeta (setupAt pd j).P y (Fin.last j)‖ / steerChi1 pd j ∧
      ‖Readings.zeta (setupAt pd j).P y (Fin.last j)‖ / steerChi1 pd j ≤ c.chiRatHiA :=
  bound_of_inAssumed_steer hIn (spec_chiRatio_mem c pd j)

/-- In the assumed steer boxes the top tilt satisfies
`|tiltTop| ≤ phiTopVarpiA ϖ_j + phiTopSA s_j`. -/
theorem phiTop_box {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ} {y : StageState (j + 1)}
    (hIn : (steerBoxes c pd j).InAssumed y) :
    |tiltTop (setupAt pd j).P y| ≤ c.phiTopVarpiA * varpiAt pd j + c.phiTopSA * tiltScaleAt pd j :=
        by
  have h := bound_of_inAssumed_steer hIn (spec_phiTopS_mem c pd j)
  exact abs_le.2 h

/-- The tolerance `e^{rhoDriftPrevA} - 1` on `κ / κ₀`. -/
@[expose] def dKap (c : SteerBoxConsts) : ℝ := Real.exp c.carried.rhoDriftPrevA - 1

/-- The bound `(|vthTopLoA| + |vthTopHiA|) |s_j|` on the size of the tilt gap. -/
@[expose] def thetaA (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  (|c.vthTopLoA| + |c.vthTopHiA|) * |tiltScaleAt pd j|

/-- The tolerance on `c₁`: `dKap + θ^2/2 + dKap θ^2/2` with `θ = thetaA`. -/
@[expose] def dC1 (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  dKap c + thetaA c pd j ^ 2 / 2 + dKap c * (thetaA c pd j ^ 2 / 2)

/-- The tolerance on `c₂`: `aPrevTolA + dKap + aPrevTolA dKap`. -/
@[expose] def dC2 (c : SteerBoxConsts) : ℝ :=
  c.carried.aPrevTolA + dKap c + c.carried.aPrevTolA * dKap c

/-- The tolerance on `c₃`, equal to `dKap`. -/
@[expose] def dC3 (c : SteerBoxConsts) : ℝ := dKap c

/-- The floor `(1 - aPrevTolA) e^{-rhoDriftPrevA}` of `c₂`. -/
@[expose] def c2Lo (c : SteerBoxConsts) : ℝ :=
  (1 - c.carried.aPrevTolA) * Real.exp (-c.carried.rhoDriftPrevA)

/-- Under the wedge identity `κ ‖ζ_prev‖ = κ₀ ‖ζ_prev(x0)‖`,
`κ / κ₀ = e^{-(rho_prev - rho_prev(x0))}`. -/
private theorem kapSt_div_eq_exp {j : ℕ} (hj : 1 ≤ j) {P : Planting (j + 1)}
    {y x0 : StageState (j + 1)} {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hζ0 : 0 < ‖Readings.zeta P x0 (prevIdx j)‖)
    (hwedge : kapSt hj P y * ‖Readings.zeta P y (prevIdx j)‖ =
      κ₀ * ‖Readings.zeta P x0 (prevIdx j)‖) :
    kapSt hj P y / κ₀ =
      Real.exp (-(Readings.rho P y (prevIdx j) - Readings.rho P x0 (prevIdx j))) := by
  have hζy : 0 < ‖Readings.zeta P y (prevIdx j)‖ := by aesop
  unfold Readings.rho
  rw [neg_sub, Real.exp_sub, Real.exp_log hζ0, Real.exp_log hζy]
  field_simp
  linarith [hwedge]

/-- The steer coefficients at a state in the assumed boxes. With the wedge identity, the previous
ramp at `1`, `thetaA ≤ π/2` and `aPrevTolA ≤ 1`: `|c₁ - 1| ≤ dC1` with `c₁ ≥ 0`, `|c₂ - 1| ≤ dC2`
with `c₂ ≥ c2Lo`, `|c₃ - 1| ≤ dC3` with `c₃ > 0`, and `κ > 0`. -/
theorem coefBoxes_state {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ} (hj : 1 ≤ j)
    {y : StageState (j + 1)} (hIn : (steerBoxes c pd j).InAssumed y) {eta : ℝ → ℝ} {t κ₀ : ℝ}
    (hκ₀ : 0 < κ₀)
    (hζ0 : 0 < ‖Readings.zeta (setupAt pd j).P (setupAt pd j).x0 (prevIdx j)‖)
    (hwedge : kapSt hj (setupAt pd j).P y * ‖Readings.zeta (setupAt pd j).P y (prevIdx j)‖ =
      κ₀ * ‖Readings.zeta (setupAt pd j).P (setupAt pd j).x0 (prevIdx j)‖)
    (hramp : Readings.ramp eta (setupAt pd j).P t ⟨j - 1, by omega⟩ = 1)
    (hθ : thetaA c pd j ≤ Real.pi / 2) (haA : c.carried.aPrevTolA ≤ 1) :
    |c1St eta hj (setupAt pd j).P t y κ₀ - 1| ≤ dC1 c pd j ∧
      0 ≤ c1St eta hj (setupAt pd j).P t y κ₀ ∧
      |c2St hj (setupAt pd j).P y (sigAt pd (j - 1)) κ₀ - 1| ≤ dC2 c ∧
      c2Lo c ≤ c2St hj (setupAt pd j).P y (sigAt pd (j - 1)) κ₀ ∧
      |c3St hj (setupAt pd j).P y κ₀ - 1| ≤ dC3 c ∧ 0 < c3St hj (setupAt pd j).P y κ₀ ∧
      0 < kapSt hj (setupAt pd j).P y := by
  have hζy : 0 < ‖Readings.zeta (setupAt pd j).P y (prevIdx j)‖ := by aesop
  set P := (setupAt pd j).P
  set A := c.carried.rhoDriftPrevA
  set dr := Readings.rho P y (prevIdx j) - Readings.rho P (setupAt pd j).x0 (prevIdx j)
  obtain ⟨hdr1, hdr2⟩ := rhoDrift_box hIn
  have hdrA : |dr| ≤ A := abs_le.2 ⟨hdr1, hdr2⟩
  have hratio : kapSt hj P y / κ₀ = Real.exp (-dr) := kapSt_div_eq_exp hj hκ₀ hζ0 hwedge
  have hkap : kapSt hj P y = κ₀ * Real.exp (-dr) := by grind
  have hkap0 : 0 < kapSt hj P y := by rw [hkap]; positivity
  have hr : |kapSt hj P y / κ₀ - 1| ≤ dKap c := by
    rw [hratio]; exact exp_window_abs_le (by rwa [abs_neg])
  have hrinv : |κ₀ / kapSt hj P y - 1| ≤ dKap c := by
    have : κ₀ / kapSt hj P y = Real.exp dr := by cas
    rw [this]; exact exp_window_abs_le hdrA
  obtain ⟨hϑ1, hϑ2⟩ := vartheta_box hj hIn
  have hϑ : |relTiltTop hj P y| ≤ thetaA c pd j := by
    unfold thetaA
    rw [abs_le]
    have h1 : |c.vthTopLoA * tiltScaleAt pd j| ≤ |c.vthTopLoA| * |tiltScaleAt pd j| :=
      (abs_mul _ _).le
    have h2 : |c.vthTopHiA * tiltScaleAt pd j| ≤ |c.vthTopHiA| * |tiltScaleAt pd j| :=
      (abs_mul _ _).le
    have h1' := neg_abs_le (c.vthTopLoA * tiltScaleAt pd j)
    have h2' := le_abs_self (c.vthTopHiA * tiltScaleAt pd j)
    constructor <;> nlinarith [abs_nonneg c.vthTopLoA, abs_nonneg c.vthTopHiA,
      abs_nonneg (tiltScaleAt pd j)]
  have hcos : |Real.cos (relTiltTop hj P y) - 1| ≤ thetaA c pd j ^ 2 / 2 :=
    cos_sub_one_abs_le_of_abs_le hϑ
  have hcos0 : 0 ≤ Real.cos (relTiltTop hj P y) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 hϑ).1], by linarith [(abs_le.1 hϑ).2]⟩
  obtain ⟨hA1, hA2⟩ := Aratio_box hIn
  have hεA : |epsASt hj P y (sigAt pd (j - 1))| ≤ c.carried.aPrevTolA := by
    change |Readings.Aamp P y (prevIdx j) / sigAt pd (j - 1) ^ 2 - 1| ≤ _
    rw [abs_le]; constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_, hrinv, ?_, hkap0⟩
  · unfold c1St
    rw [hramp, one_mul, mul_div_right_comm]
    exact mul_sub_one_abs_le hr hcos
  · unfold c1St
    rw [hramp, one_mul]
    exact div_nonneg (mul_nonneg hkap0.le hcos0) hκ₀.le
  · unfold c2St
    rw [mul_div_assoc]
    exact mul_sub_one_abs_le (by simpa using hεA) hr
  · unfold c2St c2Lo
    rw [mul_div_assoc, hratio]
    have h1 : 1 - c.carried.aPrevTolA ≤ 1 + epsASt hj P y (sigAt pd (j - 1)) := by grind
    have h2 : Real.exp (-A) ≤ Real.exp (-dr) := Real.exp_le_exp.2 (by linarith [(abs_le.1 hdrA).2])
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith)
  · unfold c3St; positivity

/-- In the assumed steer boxes, if `|oldE2| ≤ E2hi`, then `|d₁| ≤ chiRatHiA steerChi1 E2hi / Γ`. -/
theorem d1St_box {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ} {y : StageState (j + 1)}
    (hIn : (steerBoxes c pd j).InAssumed y) {eta : ℝ → ℝ} {t Γ E2hi : ℝ} (hΓ : 0 < Γ)
    (hχ₁ : 0 < steerChi1 pd j) (hE : |oldE2 eta (setupAt pd j).P t y| ≤ E2hi) :
    |d1St eta (setupAt pd j).P t y Γ| ≤ c.chiRatHiA * steerChi1 pd j * E2hi / Γ := by
  obtain ⟨-, hχ⟩ := chiRatio_box hIn
  rw [div_le_iff₀ hχ₁] at hχ
  have hχ0 : 0 ≤ chiSt (setupAt pd j).P y := norm_nonneg _
  unfold d1St
  rw [abs_div, abs_mul, abs_of_pos hΓ, abs_of_nonneg hχ0]
  refine div_le_div_of_nonneg_right ?_ hΓ.le
  exact mul_le_mul hχ hE (abs_nonneg _) (hχ0.trans hχ)

/-- In the assumed steer boxes, under the wedge identity, `κ ≤ (1 + dKap) κ₀`, and `dKap ≥ 0`. -/
theorem kapSt_le_of_inAssumed {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ} (hj : 1 ≤ j)
    {y : StageState (j + 1)} (hIn : (steerBoxes c pd j).InAssumed y) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hζ0 : 0 < ‖Readings.zeta (setupAt pd j).P (setupAt pd j).x0 (prevIdx j)‖)
    (hwedge : kapSt hj (setupAt pd j).P y * ‖Readings.zeta (setupAt pd j).P y (prevIdx j)‖ =
      κ₀ * ‖Readings.zeta (setupAt pd j).P (setupAt pd j).x0 (prevIdx j)‖) :
    kapSt hj (setupAt pd j).P y ≤ (1 + dKap c) * κ₀ ∧ 0 ≤ dKap c := by
  have hζy : 0 < ‖Readings.zeta (setupAt pd j).P y (prevIdx j)‖ := by aesop
  obtain ⟨hdr1, hdr2⟩ := rhoDrift_box hIn
  have hdrA : |Readings.rho (setupAt pd j).P y (prevIdx j) -
      Readings.rho (setupAt pd j).P (setupAt pd j).x0 (prevIdx j)| ≤ c.carried.rhoDriftPrevA :=
    abs_le.2 ⟨hdr1, hdr2⟩
  have hratio := kapSt_div_eq_exp hj hκ₀ hζ0 hwedge
  have hr : |kapSt hj (setupAt pd j).P y / κ₀ - 1| ≤ dKap c := by
    rw [hratio]; exact exp_window_abs_le (by rwa [abs_neg])
  refine ⟨?_, (abs_nonneg _).trans hr⟩
  have h := (abs_le.1 hr).2
  rw [div_sub_one (ne_of_gt hκ₀), div_le_iff₀ hκ₀] at h
  linarith

/-- In the assumed steer boxes, with `|ζ_0| ≤ Zhi` for the top covector and `0 ≤ κ ≤ (1 + dKap) κ₀`,
the remainder `d₂` is at most `(1 + aPrevTolA)(Zhi θ^2/2 + (1 + dKap) κ₀ φ^2/2)` divided by
`κ₀ chiRatLoA steerChi1`, where `θ = thetaA` and `φ` is the bound of `phiTop_box`. -/
theorem d2St_box_relaxed {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ} (hj : 1 ≤ j)
    {y : StageState (j + 1)} (hIn : (steerBoxes c pd j).InAssumed y) {κ₀ Zhi : ℝ} (hκ₀ : 0 < κ₀)
    (hχ₁ : 0 < steerChi1 pd j) (hlo : 0 < c.chiRatLoA)
    (hZ : |Readings.zeta (setupAt pd j).P y (Fin.last j) 0| ≤ Zhi)
    (hkap0 : 0 ≤ kapSt hj (setupAt pd j).P y)
    (hkap : kapSt hj (setupAt pd j).P y ≤ (1 + dKap c) * κ₀) (hdK : 0 ≤ dKap c) :
    |d2St hj (setupAt pd j).P y (sigAt pd (j - 1)) κ₀| ≤
      (1 + c.carried.aPrevTolA) *
          (Zhi * (thetaA c pd j ^ 2 / 2) +
            (1 + dKap c) * κ₀ *
                ((c.phiTopVarpiA * varpiAt pd j + c.phiTopSA * tiltScaleAt pd j) ^ 2 / 2)) /
        (κ₀ * (c.chiRatLoA * steerChi1 pd j)) := by
  set P := (setupAt pd j).P
  obtain ⟨hχlo, -⟩ := chiRatio_box hIn
  rw [le_div_iff₀ hχ₁] at hχlo
  have hχpos : 0 < chiSt P y := lt_of_lt_of_le (mul_pos hlo hχ₁) hχlo
  obtain ⟨hϑ1, hϑ2⟩ := vartheta_box hj hIn
  have hϑ : |relTiltTop hj P y| ≤ thetaA c pd j := by
    unfold thetaA
    rw [abs_le]
    have h1 : |c.vthTopLoA * tiltScaleAt pd j| ≤ |c.vthTopLoA| * |tiltScaleAt pd j| :=
      (abs_mul _ _).le
    have h2 : |c.vthTopHiA * tiltScaleAt pd j| ≤ |c.vthTopHiA| * |tiltScaleAt pd j| :=
      (abs_mul _ _).le
    have h1' := neg_abs_le (c.vthTopLoA * tiltScaleAt pd j)
    have h2' := le_abs_self (c.vthTopHiA * tiltScaleAt pd j)
    constructor <;> nlinarith [abs_nonneg c.vthTopLoA, abs_nonneg c.vthTopHiA,
      abs_nonneg (tiltScaleAt pd j)]
  have hφ := phiTop_box hIn
  have hcosϑ : |1 - Real.cos (relTiltTop hj P y)| ≤ thetaA c pd j ^ 2 / 2 := by
    rw [abs_sub_comm]; exact cos_sub_one_abs_le_of_abs_le hϑ
  have hcosφ : |1 - Real.cos (tiltTop P y)| ≤
      (c.phiTopVarpiA * varpiAt pd j + c.phiTopSA * tiltScaleAt pd j) ^ 2 / 2 := by
    rw [abs_sub_comm]; exact cos_sub_one_abs_le_of_abs_le hφ
  obtain ⟨hA1, hA2⟩ := Aratio_box hIn
  have h1 : |1 + epsASt hj P y (sigAt pd (j - 1))| ≤ 1 + c.carried.aPrevTolA := by
    change |1 + (Readings.Aamp P y (prevIdx j) / sigAt pd (j - 1) ^ 2 - 1)| ≤ _
    rw [abs_le]; constructor <;> linarith
  have hnum : |Readings.zeta P y (Fin.last j) 0 * (1 - Real.cos (relTiltTop hj P y)) -
      kapSt hj P y * (1 - Real.cos (tiltTop P y))| ≤
      Zhi * (thetaA c pd j ^ 2 / 2) +
        (1 + dKap c) * κ₀ *
            ((c.phiTopVarpiA * varpiAt pd j + c.phiTopSA * tiltScaleAt pd j) ^ 2 / 2) := by
    have ha := abs_sub (Readings.zeta P y (Fin.last j) 0 * (1 - Real.cos (relTiltTop hj P y)))
      (kapSt hj P y * (1 - Real.cos (tiltTop P y)))
    rw [abs_mul, abs_mul, abs_of_nonneg hkap0] at ha
    have hb : |Readings.zeta P y (Fin.last j) 0| * |1 - Real.cos (relTiltTop hj P y)| ≤
        Zhi * (thetaA c pd j ^ 2 / 2) :=
      mul_le_mul hZ hcosϑ (abs_nonneg _) ((abs_nonneg _).trans hZ)
    have hc : kapSt hj P y * |1 - Real.cos (tiltTop P y)| ≤
        (1 + dKap c) * κ₀ *
            ((c.phiTopVarpiA * varpiAt pd j + c.phiTopSA * tiltScaleAt pd j) ^ 2 / 2) :=
      mul_le_mul hkap hcosφ (abs_nonneg _) (hkap0.trans hkap)
    linarith
  have hRabs : |RSt hj P y| ≤ (Zhi * (thetaA c pd j ^ 2 / 2) +
      (1 + dKap c) * κ₀ *
          ((c.phiTopVarpiA * varpiAt pd j + c.phiTopSA * tiltScaleAt pd j) ^ 2 / 2)) /
      (c.chiRatLoA * steerChi1 pd j) := by
    unfold RSt
    rw [abs_div, abs_of_pos hχpos]
    calc _ ≤ (Zhi * (thetaA c pd j ^ 2 / 2) +
          (1 + dKap c) * κ₀ *
              ((c.phiTopVarpiA * varpiAt pd j + c.phiTopSA * tiltScaleAt pd j) ^ 2 / 2)) /
          chiSt P y := div_le_div_of_nonneg_right hnum hχpos.le
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left _ (mul_pos hlo hχ₁) hχlo
        have : 0 ≤ Zhi := (abs_nonneg _).trans hZ
        positivity
  unfold d2St
  rw [abs_div, abs_mul, abs_of_pos hκ₀]
  have hprod := mul_le_mul h1 hRabs (abs_nonneg _) (by linarith)
  calc |1 + epsASt hj P y (sigAt pd (j - 1))| * |RSt hj P y| / κ₀
      ≤ (1 + c.carried.aPrevTolA) * ((Zhi * (thetaA c pd j ^ 2 / 2) +
          (1 + dKap c) * κ₀ *
              ((c.phiTopVarpiA * varpiAt pd j + c.phiTopSA * tiltScaleAt pd j) ^ 2 / 2)) /
          (c.chiRatLoA * steerChi1 pd j)) / κ₀ := div_le_div_of_nonneg_right hprod hκ₀.le
    _ = _ := by field_simp

end SteerBoxesState
end StageAux
end Skeleton
end AffineCore
