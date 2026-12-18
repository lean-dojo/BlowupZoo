/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Propagator
import AffineCore.Skeleton.Framework.StageAux.RecoverG

import AffineCore.Skeleton.Framework.StageAux.GrowthReadings
public import AffineCore.Skeleton.Framework.StageAux.BlendReadings
import AffineCore.Skeleton.Framework.StageAux.BlendRates
import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.StageAux.OldStrainState
import AffineCore.Skeleton.Framework.StageAux.SteerCharts
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import BoussinesqBlowup.ReducedSystem.Prufer
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Logarithmic rate of the growth coefficient during the blend

`acoef_logRate_blend_sharp`: along a blend trajectory of stage `j` that stays in the assumed blend
bands, the growth coefficient `a = acoef` of the new layer is differentiable and
`|a'| ≤ raBlendSharp · a`. The rate splits into the motion of the gradient below the new layer and
the motion of its covector. The first part is bounded through the amplitudes, vorticities and tilts
of the older layers (`AcapB`, `LfloorB`, `WcapB`, `omegaB`, `gOldCeilB`), the second through the
sums `SigmaIdx` of the strain seen by each layer, with sharp bounds that use the angles between
layers (`abs_rhoSum_below_sharp_le`, `abs_SigmaIdx_prev_sub_top_sharp_le`). The result feeds the
sharp blend rate `BlendParentSharp.rateSharp_of_lines`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.BlendAcoefRate

open AffineCore.Protocol AffineCore.Protocol.StageSetup BoxesGeneric BlendRates GrowthReadings

/-- The unit covector `ehat` has norm at most one. -/
private theorem norm_ehat_le_one {m : ℕ} (P : Planting m) (x : StageState m) (k : Fin m) :
    ‖Readings.ehat P x k‖ ≤ 1 := RecoverG.Mat2.norm_unitVec_le _

/-- Bound on the logarithmic rate `a Ω / Θ` of `Θ` of layer `k`: at most `G W / L` when
`|Gbelow| ≤ G`, `|Ω| ≤ W` and the gradient size `Aamp ≥ L > 0`. -/
private theorem abs_logPrate_of_caps {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (y : StageState m) (k : Fin m)
    {G W L : ℝ} (hN : 0 < P.Nlay k) (hζ : Readings.zeta P y k ≠ 0)
    (hG : ‖Readings.Gbelow eta P t y (k.val + 1)‖ ≤ G) (hW : |y.Omega k| ≤ W) (hL : 0 < L)
    (hA : L ≤ Readings.Aamp P y k) :
    |Readings.acoef eta P t y k * y.Omega k / y.Theta k| ≤ G * W / L := by
  set z := Readings.zeta P y k
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hζ
  have hNz : 0 < P.Nlay k * ‖z‖ := mul_pos hN hzpos
  have hApos : 0 < Readings.Aamp P y k := hL.trans_le hA
  have hPeq : Readings.Pamp y k = Readings.Aamp P y k / (P.Nlay k * ‖z‖) := by
    rw [eq_div_iff hNz.ne']; unfold Readings.Aamp; ring
  have hPpos : 0 < Readings.Pamp y k := by rw [hPeq]; exact div_pos hApos hNz
  have hΘ : |y.Theta k| = Readings.Pamp y k := by
    unfold Readings.Pamp at hPpos ⊢; rw [abs_of_neg (by linarith)]
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG
  have hW0 : 0 ≤ W := (abs_nonneg _).trans hW
  have ha : |Readings.acoef eta P t y k| ≤ G / (P.Nlay k * ‖z‖) := by
    unfold Readings.acoef
    rw [abs_div, abs_neg, abs_of_pos (mul_pos hN (pow_pos hzpos 2))]
    have hinner : |inner ℝ (Mat2.perp z) (Readings.Gbelow eta P t y (k.val + 1))| ≤ ‖z‖ * G := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [Mat2.norm_perp_eq]
      exact mul_le_mul_of_nonneg_left hG (norm_nonneg _)
    rw [div_le_iff₀ (mul_pos hN (pow_pos hzpos 2))]
    calc |inner ℝ (Mat2.perp z) (Readings.Gbelow eta P t y (k.val + 1))| ≤ ‖z‖ * G := hinner
      _ = G / (P.Nlay k * ‖z‖) * (P.Nlay k * ‖z‖ ^ 2) := by field_simp
  rw [abs_div, abs_mul, hΘ, hPeq, div_le_iff₀ (div_pos hApos hNz)]
  calc |Readings.acoef eta P t y k| * |y.Omega k| ≤ G / (P.Nlay k * ‖z‖) * W :=
        mul_le_mul ha hW (abs_nonneg _) (div_nonneg hG0 hNz.le)
    _ = G * W / L * (L / (P.Nlay k * ‖z‖)) := by field_simp
    _ ≤ G * W / L * (Readings.Aamp P y k / (P.Nlay k * ‖z‖)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA hNz.le)
          (div_nonneg (mul_nonneg hG0 hW0) hL.le)

/-- Bound on the derivative of the gradient size `Aamp = N |ζ| Pamp` of layer `k`: if the
logarithmic rate of `|ζ|` is at most `R` and that of `Θ` at most `C`, the derivative is at most
`(R + C) Aamp`. -/
private theorem abs_Aamp_deriv_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (y : StageState m) (k : Fin m)
    {n' R C : ℝ} (hN : 0 < P.Nlay k) (hζ : Readings.zeta P y k ≠ 0) (hA : 0 < Readings.Aamp P y k)
    (hρ : |n' / ‖Readings.zeta P y k‖| ≤ R)
    (hC : |Readings.acoef eta P t y k * y.Omega k / y.Theta k| ≤ C) :
    |P.Nlay k * n' * Readings.Pamp y k + P.Nlay k * ‖Readings.zeta P y k‖ *
        (-(Readings.acoef eta P t y k * y.Omega k))| ≤ (R + C) * Readings.Aamp P y k := by
  set z := Readings.zeta P y k with hz
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hζ
  have hNz : 0 < P.Nlay k * ‖z‖ := mul_pos hN hzpos
  have hPeq : Readings.Pamp y k = Readings.Aamp P y k / (P.Nlay k * ‖z‖) := by
    rw [eq_div_iff hNz.ne']; unfold Readings.Aamp; ring
  have hPpos : 0 < Readings.Pamp y k := by rw [hPeq]; exact div_pos hA hNz
  have hΘ : y.Theta k = -Readings.Pamp y k := by unfold Readings.Pamp; ring
  have h1 : P.Nlay k * n' * Readings.Pamp y k = Readings.Aamp P y k * (n' / ‖z‖) := by grind
  have h2 : P.Nlay k * ‖z‖ * (-(Readings.acoef eta P t y k * y.Omega k)) =
      Readings.Aamp P y k * (Readings.acoef eta P t y k * y.Omega k / y.Theta k) := by grind
  rw [h1, h2, ← mul_add, abs_mul, abs_of_pos hA, mul_comm]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hρ hC)) hA.le

/-- Upper cap on the gradient size of layer `kk` in the blend: `(1 + aPrevTolA) σ_{j-1}²` for the
previous layer and `(1 + aOldTolA) σ_kk²` for older ones. -/
@[expose] def AcapB (cB : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (kk : Fin (j + 1)) : ℝ :=
  if kk = prevIdx j then (1 + cB.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2
  else (1 + cB.carried.aOldTolA) * sigAt pd kk.val ^ 2

/-- Lower floor on the gradient size of layer `kk` in the blend: `(1 - aPrevTolA) σ_{j-1}²` for the
previous layer and `(1 - aOldTolA) σ_kk²` for older ones. -/
@[expose] def LfloorB (cB : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (kk : Fin (j + 1)) : ℝ :=
  if kk = prevIdx j then (1 - cB.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2
  else (1 - cB.carried.aOldTolA) * sigAt pd kk.val ^ 2

/-- Cap on `|Ω_kk|` in the blend: a given `Wp` for the previous layer and `omOldAbsB σ_kk` for older
ones. -/
@[expose]
def WcapB (cB : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (Wp : ℝ) (kk : Fin (j + 1)) : ℝ :=
  if kk = prevIdx j then Wp else omOldAbsB cB * sigAt pd kk.val

/-- Cap on the rate of the ramp of layer `kk`: zero for the previous layer, whose ramp is already
one, and `|Γ_kk| H1'` for older layers. -/
@[expose] def omegaB (P : DesignParams) (pd : ProtocolData) (j : ℕ) (kk : Fin (j + 1)) : ℝ :=
  if kk = prevIdx j then 0 else |(setupAt pd j).P.Gam kk| * P.H1p

/-- Lower bound for the numerator of `acoef` of the new layer in the blend, `acoefLoBlend` times `N`
times the smallest covector length. -/
@[expose]
def GloB (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) : ℝ :=
  RecoverBPampBoxes.acoefLoBlend cG cB pd j *
    ((setupAt pd j).inp.Nlay * (cG.box.chiLoR * Real.exp (-cB.rhoTopDriftA)))

/-- A sum over the layers below the top splits into the sum over the layers below the previous one
plus the previous layer. -/
theorem sum_lt_last_eq {j : ℕ} (hj : 1 ≤ j) (f : Fin (j + 1) → ℝ) :
    (∑ kk : Fin (j + 1), if kk < Fin.last j then f kk else 0) =
      (∑ kk : Fin (j + 1), if kk < prevIdx j then f kk else 0) + f (prevIdx j) := by
  have hsplit : ∀ kk : Fin (j + 1), (if kk < Fin.last j then f kk else 0) =
      (if kk < prevIdx j then f kk else 0) + (if kk = prevIdx j then f kk else 0) := by
    intro kk
    by_cases h1 : kk < prevIdx j
    · have h2 : kk < Fin.last j := lt_of_lt_of_le h1 (Fin.le_last _)
      have h3 : kk ≠ prevIdx j := ne_of_lt h1
      rw [ite_eq_left h2, ite_eq_left h1, ite_eq_right h3, add_zero]
    · by_cases h3 : kk = prevIdx j
      · have h2 : kk < Fin.last j := by rw [h3, Fin.lt_def]; simp [prevIdx]; omega
        rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h3, zero_add]
      · have h2 : ¬ kk < Fin.last j := by
          intro h; apply h3; rw [Fin.lt_def] at h h1; simp only [prevIdx, not_lt] at h1
          exact Fin.ext (by simp [prevIdx]; have := kk.isLt; simp at h; omega)
        rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h3, add_zero]
  rw [Finset.sum_congr rfl fun kk _ ↦ hsplit kk, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- In the assumed blend bands, every layer below the top has `|Ω_kk| ≤ WcapB`, given
`|Ω_prev| ≤ Wp`. -/
private theorem abs_Omega_le_WcapB {P : DesignParams} {W : StageWindows} {N1 : ℝ} {k : ℕ → ℕ}
    (cB : BlendBoxConsts) (j : ℕ)
    (hσ : ∀ kk : Fin (j + 1), kk.val + 1 ≤ j → 0 < sigAt (protocolData W.CS P N1 k) kk)
    {y : StageState (j + 1)} (hA : (blendBoxes cB (protocolData W.CS P N1 k) j).InAssumed y)
    {Wp : ℝ}
    (hWp : |y.Omega (prevIdx j)| ≤ Wp) (kk : Fin (j + 1)) (hk : kk < Fin.last j) :
    |y.Omega kk| ≤ WcapB cB (protocolData W.CS P N1 k) j Wp kk := by
  unfold WcapB
  by_cases hp : kk = prevIdx j
  · rw [ite_eq_left hp, hp]; exact hWp
  · rw [ite_eq_right hp]
    have hq2 : kk.val + 2 ≤ j := by
      rw [Fin.lt_def] at hk; simp at hk
      have : kk.val ≠ j - 1 := fun h ↦ hp (Fin.ext (by simp only [prevIdx]; exact h))
      omega
    have hb := bound_of_inAssumed_blend hA
      (spec_OmegaOld_mem_blend cB (protocolData W.CS P N1 k) j ⟨kk.val, by omega⟩)
    simp only [spec_OmegaOld] at hb
    have hqq : (⟨kk.val, by omega⟩ : Fin (j + 1)) = kk := Fin.eta kk _
    rw [hqq] at hb
    have hσk : 0 ≤ sigAt (protocolData W.CS P N1 k) kk.val := (hσ kk (by omega)).le
    unfold omOldAbsB
    rw [abs_le]
    constructor
    · have h1 : -(max |cB.carried.omOldLoA| |cB.carried.omOldHiA|) ≤ cB.carried.omOldLoA := by grind
      calc -(max |cB.carried.omOldLoA| |cB.carried.omOldHiA| *
            sigAt (protocolData W.CS P N1 k) kk.val) =
          -(max |cB.carried.omOldLoA| |cB.carried.omOldHiA|) * sigAt (protocolData W.CS P N1 k)
            kk.val := by ring
        _ ≤ cB.carried.omOldLoA * sigAt (protocolData W.CS P N1 k) kk.val :=
          mul_le_mul_of_nonneg_right h1 hσk
        _ ≤ y.Omega kk := hb.1
    · have h2 : cB.carried.omOldHiA ≤ max |cB.carried.omOldLoA| |cB.carried.omOldHiA| :=
        (le_abs_self _).trans (le_max_right _ _)
      exact hb.2.trans (mul_le_mul_of_nonneg_right h2 hσk)

/-- In the assumed blend bands, every layer below the top has its gradient size between the positive
floor `LfloorB` and the cap `AcapB`. -/
private theorem Aamp_window_B {P : DesignParams} {W : StageWindows} {N1 : ℝ} {k : ℕ → ℕ}
    (cB : BlendBoxConsts) (j : ℕ) (haP : cB.carried.aPrevTolA < 1) (haO : cB.carried.aOldTolA < 1)
    (hσ : ∀ kk : Fin (j + 1), kk.val + 1 ≤ j → 0 < sigAt (protocolData W.CS P N1 k) kk)
    {y : StageState (j + 1)} (hA : (blendBoxes cB (protocolData W.CS P N1 k) j).InAssumed y)
    (kk : Fin (j + 1)) (hk : kk < Fin.last j) :
    0 < LfloorB cB (protocolData W.CS P N1 k) j kk ∧
      LfloorB cB (protocolData W.CS P N1 k) j kk ≤
        Readings.Aamp (setupAt (protocolData W.CS P N1 k) j).P y kk ∧
      Readings.Aamp (setupAt (protocolData W.CS P N1 k) j).P y kk ≤
        AcapB cB (protocolData W.CS P N1 k) j kk := by
  unfold LfloorB AcapB
  have hkj : kk.val + 1 ≤ j := by rw [Fin.lt_def] at hk; simp at hk; omega
  by_cases hp : kk = prevIdx j
  · rw [ite_eq_left hp, ite_eq_left hp]
    have hb :=
      bound_of_inAssumed_blend hA (spec_AratioPrev_mem_blend cB (protocolData W.CS P N1 k) j)
    simp only [specAratioPrev] at hb
    have hσp : 0 < sigAt (protocolData W.CS P N1 k) (j - 1) := by
      have := hσ (prevIdx j) (by simp [prevIdx]; omega); simpa [prevIdx] using this
    have hσ2 : 0 < sigAt (protocolData W.CS P N1 k) (j - 1) ^ 2 := pow_pos hσp 2
    rw [hp]
    refine ⟨mul_pos (by linarith) hσ2, (le_div_iff₀ hσ2).1 hb.1, (div_le_iff₀ hσ2).1 hb.2⟩
  · rw [ite_eq_right hp, ite_eq_right hp]
    have hq2 : kk.val + 2 ≤ j := by
      have : kk.val ≠ j - 1 := fun h ↦ hp (Fin.ext (by simp only [prevIdx]; exact h))
      omega
    have hb := bound_of_inAssumed_blend hA
      (spec_AratioOld_mem_blend cB (protocolData W.CS P N1 k) j ⟨kk.val, by omega⟩)
    simp only [spec_AratioOld] at hb
    have hqq : (⟨kk.val, by omega⟩ : Fin (j + 1)) = kk := Fin.eta kk _
    rw [hqq] at hb
    have hσ2 : 0 < sigAt (protocolData W.CS P N1 k) kk.val ^ 2 := pow_pos (hσ kk hkj) 2
    exact ⟨mul_pos (by linarith) hσ2, (le_div_iff₀ hσ2).1 hb.1, (div_le_iff₀ hσ2).1 hb.2⟩

/-- In the assumed blend bands, the gradient below any layer up to the previous one is at most
`gOldCeilB`. -/
private theorem norm_Gbelow_le_gOldCeilB {P : DesignParams} (hP : P.Admissible) {W : StageWindows}
    {N1 : ℝ} {k : ℕ → ℕ} (cB : BlendBoxConsts) (j : ℕ) (haP : cB.carried.aPrevTolA < 1)
    (haO : cB.carried.aOldTolA < 1)
    (hσ : ∀ kk : Fin (j + 1), kk.val + 1 ≤ j → 0 < sigAt (protocolData W.CS P N1 k) kk)
    (t : ℝ) {y : StageState (j + 1)} (hA : (blendBoxes cB (protocolData W.CS P N1 k) j).InAssumed y)
    (kk : Fin (j + 1)) (hk : kk ≤ prevIdx j) :
    ‖Readings.Gbelow P.eta (setupAt (protocolData W.CS P N1 k) j).P t y (kk.val + 1)‖ ≤
      gOldCeilB cB (protocolData W.CS P N1 k) j := by
  set pd := protocolData W.CS P N1 k
  set Pl := (setupAt pd j).P
  have hgen : ‖Readings.Gbelow P.eta Pl t y (kk.val + 1)‖ ≤
      |Pl.A0| + ∑ i : Fin (j + 1), if i.val + 1 <
          kk.val + 1 then |Readings.Aamp Pl y i| else 0 := by
    unfold Readings.Gbelow
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg, norm_smul, Real.norm_eq_abs, Readings.baseDir_eq,
          Stage1Basics.norm_unitAt, mul_one]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      split_ifs with hi
      · rw [norm_smul, Real.norm_eq_abs]
        unfold Readings.Aamp Readings.Pamp Readings.ramp
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (norm_nonneg _)]
        obtain ⟨h0, h1⟩ := RecoverGParentCore.eta_mem_unit hP (Pl.Gam i * (t - Pl.tin i))
        have hw : |P.eta (Pl.Gam i * (t - Pl.tin i))| ≤ 1 := abs_le.2 ⟨by linarith, h1⟩
        have hrest : 0 ≤ |y.Theta i| * |Pl.Nlay i| * ‖Readings.zeta Pl y i‖ := by positivity
        calc |P.eta (Pl.Gam i * (t - Pl.tin i))| * |y.Theta i| * |Pl.Nlay i| *
              ‖Readings.zeta Pl y i‖
            = |P.eta (Pl.Gam i * (t - Pl.tin i))| *
              (|y.Theta i| * |Pl.Nlay i| * ‖Readings.zeta Pl y i‖) := by ring
          _ ≤ 1 * (|y.Theta i| * |Pl.Nlay i| * ‖Readings.zeta Pl y i‖) :=
            mul_le_mul_of_nonneg_right hw hrest
          _ = |Pl.Nlay i| * ‖Readings.zeta Pl y i‖ * |y.Theta i| := by ring
      · rw [norm_zero]
  refine hgen.trans ?_
  unfold gOldCeilB
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  by_cases hi : i.val + 1 < kk.val + 1
  · have hip : i < prevIdx j := lt_of_lt_of_le (by rw [Fin.lt_def]; omega) hk
    rw [ite_eq_left hi, ite_eq_left hip]
    obtain ⟨hL, hLA, hAc⟩ := Aamp_window_B cB j haP haO hσ hA i (lt_of_lt_of_le hip (Fin.le_last _))
    have hne : i ≠ prevIdx j := ne_of_lt hip
    unfold AcapB at hAc; unfold LfloorB at hL hLA
    rw [ite_eq_right hne] at hAc hL hLA
    rw [abs_of_nonneg (hL.le.trans hLA)]
    exact hAc
  · rw [ite_eq_right hi]
    split_ifs with hip
    · obtain ⟨hL, hLA, hAc⟩ := Aamp_window_B cB j haP haO hσ hA i
          (lt_of_lt_of_le hip (Fin.le_last _))
      unfold LfloorB at hL hLA; unfold AcapB at hAc
      rw [ite_eq_right (ne_of_lt hip)] at hL hLA hAc
      exact hL.le.trans (hLA.trans hAc)
    · exact le_rfl

/-- Each term `vthOldHiA s_l` of `oldTiltSumB` is nonnegative in the assumed blend bands. -/
private theorem oldTiltSum_term_nonneg {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hlo : 0 ≤ c.carried.vthOldLoA) (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l)
    {y : StageState (j + 1)} (hass : (blendBoxes c pd j).InAssumed y) (l : Fin (j + 1))
    (hl : l ≤ prevIdx j) (hl0 : 0 < l.val) : 0 ≤ c.carried.vthOldHiA * tiltScaleAt pd l := by
  have hlj : l.val < j := by
    have := hl; simp only [Fin.le_def, prevIdx] at this; omega
  have hb2 := bound_of_inAssumed_blend hass (spec_varthetaAll_mem_blend c pd j ⟨l.val, hlj⟩)
  have hcast : (⟨l.val, hlj⟩ : Fin j).castSucc = l := Fin.ext rfl
  simp only [specVarthetaAll, hcast] at hb2
  exact (mul_nonneg hlo (hsc l.val (by omega))).trans (hb2.1.trans hb2.2)

/-- `oldTiltSumB` is nonnegative in the assumed blend bands. -/
private theorem oldTiltSumB_nonneg_of_inAssumed {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hlo : 0 ≤ c.carried.vthOldLoA) (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l)
    {y : StageState (j + 1)} (hass : (blendBoxes c pd j).InAssumed y) (k : Fin (j + 1)) :
    0 ≤ oldTiltSumB c pd j k := by
  unfold oldTiltSumB
  refine Finset.sum_nonneg fun l _ ↦ ?_
  split_ifs with h
  · exact oldTiltSum_term_nonneg hlo hsc hass l h.2 (lt_of_le_of_lt (Nat.zero_le _) h.1)
  · exact le_rfl

/-- In the assumed blend bands, the angle between layers `k ≤ i ≤ prev` is at most
`oldTiltSumB k`. -/
private theorem abs_thetaIdx_old_le {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hlo : 0 ≤ c.carried.vthOldLoA) (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l)
    {y : StageState (j + 1)} (hass : (blendBoxes c pd j).InAssumed y) (k i : Fin (j + 1))
    (hki : k ≤ i) (hip : i ≤ prevIdx j) :
    |OldStrainState.thetaIdx (setupAt pd j).P y k i| ≤ oldTiltSumB c pd j k := by
  set P := (setupAt pd j).P
  have hwin : ∀ l : Fin (j + 1), k < l → l ≤ i →
      0 ≤ BoxesGrowth.relTilt P y l ∧ BoxesGrowth.relTilt P y l ≤
        c.carried.vthOldHiA * tiltScaleAt pd l := by
    intro l hkl hli
    have hlp : l ≤ prevIdx j := hli.trans hip
    have hl0 : 0 < l.val := lt_of_le_of_lt (Nat.zero_le _) hkl
    have hlj : l.val < j := by
      have := hlp; simp only [Fin.le_def, prevIdx] at this; omega
    have hb2 := bound_of_inAssumed_blend hass (spec_varthetaAll_mem_blend c pd j ⟨l.val, hlj⟩)
    have hcast : (⟨l.val, hlj⟩ : Fin j).castSucc = l := Fin.ext rfl
    simp only [specVarthetaAll, hcast] at hb2
    rw [SteerCharts.relTilt_eq_varthetaIdx P y l hl0]
    exact ⟨le_trans (mul_nonneg hlo (hsc l.val (by omega))) hb2.1, hb2.2⟩
  have h :=
    (OldStrainState.abs_thetaIdx_le P y k i hki (hi := fun l ↦
        c.carried.vthOldHiA * tiltScaleAt pd l) hwin).2
  refine h.trans ?_
  unfold oldTiltSumB
  refine Finset.sum_le_sum fun l _ ↦ ?_
  by_cases h1 : k < l ∧ l ≤ i
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.trans hip⟩]
  · rw [ite_eq_right h1]
    split_ifs with h2
    · exact oldTiltSum_term_nonneg hlo hsc hass l h2.2 (lt_of_le_of_lt (Nat.zero_le _) h2.1)
    · exact le_rfl

/-- In the assumed blend bands, the angle between an older layer `k` and the top layer is at most
`oldTiltSumB k + V`, where `V` bounds the angle between the top two layers. -/
private theorem abs_thetaIdx_old_top_le {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    (hlo : 0 ≤ c.carried.vthOldLoA) (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l)
    {y : StageState (j + 1)} (hass : (blendBoxes c pd j).InAssumed y) (k : Fin (j + 1))
    (hk : k ≤ prevIdx j) {V : ℝ}
    (hV : |OldStrainState.thetaIdx (setupAt pd j).P y (prevIdx j) (Fin.last j)| ≤ V) :
    |OldStrainState.thetaIdx (setupAt pd j).P y k (Fin.last j)| ≤ oldTiltSumB c pd j k + V := by
  rw [← OldStrainState.thetaIdx_add (setupAt pd j).P y k (prevIdx j) (Fin.last j)]
  exact (abs_add_le _ _).trans
      (add_le_add (abs_thetaIdx_old_le hlo hsc hass k (prevIdx j) hk le_rfl) hV)

/-- A sum over the layers below `kk` of ramp times vorticity times a weight bounded by the old
tilt sum plus `V` is at most the sharp old rho rate. -/
private theorem abs_sum_ramp_Omega_below_sharp_le {P : DesignParams} (hP : P.Admissible)
    {W : StageWindows} {N1 : ℝ} {k : ℕ → ℕ} (cB : BlendBoxConsts) (j : ℕ)
    (hσ : ∀ kk : Fin (j + 1), kk.val + 1 ≤ j → 0 < sigAt (protocolData W.CS P N1 k) kk)
    (hlo : 0 ≤ cB.carried.vthOldLoA)
    (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt (protocolData W.CS P N1 k) l) (t : ℝ)
    {y : StageState (j + 1)} (hA : (blendBoxes cB (protocolData W.CS P N1 k) j).InAssumed y)
    {Wp V : ℝ}
    (hWp : |y.Omega (prevIdx j)| ≤ Wp) (hV0 : 0 ≤ V) (kk : Fin (j + 1)) (hk : kk ≤ prevIdx j)
    (g : Fin (j + 1) → ℝ) (hg : ∀ q, q < kk →
      |g q| ≤ oldTiltSumB cB (protocolData W.CS P N1 k) j q + V) :
    |∑ q : Fin (j + 1), if q < kk then
        Readings.ramp (protocolData W.CS P N1 k).pr.eta
            (setupAt (protocolData W.CS P N1 k) j).P t q *
          y.Omega q * g q
        else 0| ≤ rhoOldRateSharpB cB (protocolData W.CS P N1 k) j V := by
  set pd := protocolData W.CS P N1 k
  set Pl := (setupAt pd j).P
  unfold rhoOldRateSharpB
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  by_cases hq : q < kk
  · have hqp : q < prevIdx j := lt_of_lt_of_le hq hk
    rw [ite_eq_left hq, ite_eq_left hqp]
    have hw : |Readings.ramp pd.pr.eta Pl t q| ≤ 1 := by
      unfold Readings.ramp
      obtain ⟨h0, h1⟩ := RecoverGParentCore.eta_mem_unit hP (Pl.Gam q * (t - Pl.tin q))
      exact abs_le.2 ⟨by change -1 ≤ P.eta _; linarith, h1⟩
    have hΩ := abs_Omega_le_WcapB cB j hσ hA hWp q (lt_of_lt_of_le hqp (Fin.le_last _))
    unfold WcapB at hΩ; rw [ite_eq_right (ne_of_lt hqp)] at hΩ
    rw [abs_mul, abs_mul]
    calc |Readings.ramp pd.pr.eta Pl t q| * |y.Omega q| * |g q|
        ≤ 1 * (omOldAbsB cB * sigAt pd q.val) * (oldTiltSumB cB pd j q + V) :=
          mul_le_mul (mul_le_mul hw hΩ (abs_nonneg _) zero_le_one) (hg q hq) (abs_nonneg _)
            (mul_nonneg zero_le_one ((abs_nonneg _).trans hΩ))
      _ = omOldAbsB cB * sigAt pd q.val * (oldTiltSumB cB pd j q + V) := by ring
  · rw [ite_eq_right hq, abs_zero]
    split_ifs with hqp
    · exact mul_nonneg (mul_nonneg (omOldAbsB_nonneg cB)
        (hσ q (by rw [Fin.lt_def] at hqp; simp [prevIdx] at hqp; omega)).le)
        (add_nonneg (oldTiltSumB_nonneg_of_inAssumed hlo hsc hA q) hV0)
    · exact le_rfl

/-- The strain sum that drives `ρ` of a layer `i`, `Σ ramp Ω ⟨ehat_q, ehat_i⟩ ⟨ehat_q^⊥, ehat_i⟩`
over the layers below, is at most `rhoOldRateSharpB V` in the assumed blend bands. -/
private theorem abs_rhoSum_below_sharp_le {P : DesignParams} (hP : P.Admissible) {W : StageWindows}
    {N1 : ℝ} {k : ℕ → ℕ} (cB : BlendBoxConsts) (j : ℕ)
    (hσ : ∀ kk : Fin (j + 1), kk.val + 1 ≤ j → 0 < sigAt (protocolData W.CS P N1 k) kk)
    (hlo : 0 ≤ cB.carried.vthOldLoA)
    (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt (protocolData W.CS P N1 k) l) (t : ℝ)
    {y : StageState (j + 1)} (hA : (blendBoxes cB (protocolData W.CS P N1 k) j).InAssumed y)
    {Wp V : ℝ}
    (hWp : |y.Omega (prevIdx j)| ≤ Wp) (hV0 : 0 ≤ V)
    (hch : ∀ q : Fin (j + 1), 0 < Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P y q 1)
    (kk i : Fin (j + 1)) (hk : kk ≤ prevIdx j)
    (hΘ : ∀ q : Fin (j + 1), q < kk →
      |OldStrainState.thetaIdx (setupAt (protocolData W.CS P N1 k) j).P y q i| ≤
        oldTiltSumB cB (protocolData W.CS P N1 k) j q + V) :
    |∑ q : Fin (j + 1), if q < kk then
        Readings.ramp (protocolData W.CS P N1 k).pr.eta
            (setupAt (protocolData W.CS P N1 k) j).P t q *
          y.Omega q *
          (inner ℝ (Readings.ehat (setupAt (protocolData W.CS P N1 k) j).P y q)
              (Readings.ehat (setupAt (protocolData W.CS P N1 k) j).P y i) *
            inner ℝ (Mat2.perp (Readings.ehat (setupAt (protocolData W.CS P N1 k) j).P y q))
              (Readings.ehat (setupAt (protocolData W.CS P N1 k) j).P y i))
        else 0| ≤ rhoOldRateSharpB cB (protocolData W.CS P N1 k) j V := by
  refine abs_sum_ramp_Omega_below_sharp_le hP cB j hσ hlo hsc t hA hWp hV0 kk hk _ fun q hq ↦
    le_trans ?_
      ((OldStrainState.abs_inner_perp_ehat_ehat_le _ y q i (hch q) (hch i)).trans (hΘ q hq))
  rw [abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_)
  exact (mul_le_mul (norm_ehat_le_one _ y q) (norm_ehat_le_one _ y i)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The sum `Σ ramp Ω ⟨ehat_q^⊥, ehat_i⟩²` over the layers below `i` is at most `rhoOldRateSharpB V`
in the assumed blend bands. -/
private theorem abs_sigmaSum_below_sharp_le {P : DesignParams} (hP : P.Admissible)
    {W : StageWindows} {N1 : ℝ} {k : ℕ → ℕ} (cB : BlendBoxConsts) (j : ℕ)
    (hσ : ∀ kk : Fin (j + 1), kk.val + 1 ≤ j → 0 < sigAt (protocolData W.CS P N1 k) kk)
    (hlo : 0 ≤ cB.carried.vthOldLoA)
    (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt (protocolData W.CS P N1 k) l) (t : ℝ)
    {y : StageState (j + 1)} (hA : (blendBoxes cB (protocolData W.CS P N1 k) j).InAssumed y)
    {Wp V : ℝ}
    (hWp : |y.Omega (prevIdx j)| ≤ Wp) (hV0 : 0 ≤ V)
    (hch : ∀ q : Fin (j + 1), 0 < Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P y q 1)
    (kk i : Fin (j + 1)) (hk : kk ≤ prevIdx j)
    (hΘ : ∀ q : Fin (j + 1), q < kk →
      |OldStrainState.thetaIdx (setupAt (protocolData W.CS P N1 k) j).P y q i| ≤
        oldTiltSumB cB (protocolData W.CS P N1 k) j q + V) :
    |∑ q : Fin (j + 1), if q < kk then
        Readings.ramp (protocolData W.CS P N1 k).pr.eta
            (setupAt (protocolData W.CS P N1 k) j).P t q *
          y.Omega q *
          (inner ℝ (Mat2.perp (Readings.ehat (setupAt (protocolData W.CS P N1 k) j).P y q))
            (Readings.ehat (setupAt (protocolData W.CS P N1 k) j).P y i)) ^ 2
        else 0| ≤ rhoOldRateSharpB cB (protocolData W.CS P N1 k) j V := by
  refine abs_sum_ramp_Omega_below_sharp_le hP cB j hσ hlo hsc t hA hWp hV0 kk hk _ fun q hq ↦
    le_trans ?_
      ((OldStrainState.abs_inner_perp_ehat_ehat_le _ y q i (hch q) (hch i)).trans (hΘ q hq))
  rw [abs_pow, pow_two, OldStrainState.inner_perp_ehat_ehat _ y q i (hch q) (hch i), abs_neg]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
/-- Sharp cap on `SigmaIdx` of the top layer in the blend: the old layers through `rhoOldRateSharpB`
and the previous layer through `Wp vthTopCap²`. -/
@[expose] def SigCapSharpB (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ)
    (Wp : ℝ) : ℝ :=
  rhoOldRateSharpB cB pd j (BlendCaps.vthTopCap cG cB pd j) +
    Wp * BlendCaps.vthTopCap cG cB pd j ^ 2

/-- Sharp cap on the rate of `ρ` of the top layer in the blend. -/
@[expose] def RhoCapSharpB (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ)
    (Wp : ℝ) : ℝ :=
  rhoOldRateSharpB cB pd j (BlendCaps.vthTopCap cG cB pd j) + Wp * BlendCaps.vthTopCap cG cB pd j

/-- Sharp cap on the difference of `SigmaIdx` between the top two layers in the blend. -/
@[expose] def SigDiffSharpB (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ)
    (Wp : ℝ) : ℝ :=
  Wp * BlendCaps.vthTopCap cG cB pd j ^ 2 +
    ∑ k : Fin (j + 1), if k < prevIdx j then
      omOldAbsB cB * sigAt pd k.val *
        (BlendCaps.vthTopCap cG cB pd j *
          (2 * oldTiltSumB cB pd j k + BlendCaps.vthTopCap cG cB pd j)) else 0

/-- Cap on the logarithmic rate of the gradient size of layer `kk` in the blend. -/
@[expose]
def alphaSharpB (cB : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (Wp : ℝ) (kk : Fin (j + 1)) : ℝ :=
  rhoOldRateSharpB cB pd j 0 + gOldCeilB cB pd j * WcapB cB pd j Wp kk / LfloorB cB pd j kk

/-- Cap on the angle between layer `kk` and the top layer: `oldTiltSumB kk + vthTopCap`. -/
@[expose]
def thetaCapB (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    (kk : Fin (j + 1)) : ℝ :=
  oldTiltSumB cB pd j kk + BlendCaps.vthTopCap cG cB pd j

/-- Cap on the difference of `SigmaIdx` between layer `kk` and the top layer. -/
@[expose]
def sigDiffCapB (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    (Wp : ℝ) (kk : Fin (j + 1)) : ℝ :=
  if kk = prevIdx j then SigDiffSharpB cG cB pd j Wp
  else rhoOldRateSharpB cB pd j 0 + SigCapSharpB cG cB pd j Wp

/-- Sharp cap on the rate of the numerator `-⟨ζ^⊥, Gbelow⟩` of `acoef` of the top layer in the
blend. -/
@[expose] def GhiSharpB (P : DesignParams) (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData)
    (j : ℕ) (Wp : ℝ) : ℝ :=
  |(setupAt pd j).P.A0| * SigCapSharpB cG cB pd j Wp +
    ∑ kk : Fin (j + 1), if kk < Fin.last j then
      AcapB cB pd j kk * (omegaB P pd j kk * thetaCapB cG cB pd j kk + alphaSharpB cB pd j Wp kk *
          thetaCapB cG cB pd j kk +
        sigDiffCapB cG cB pd j Wp kk) else 0

/-- The sharp logarithmic rate cap of `acoef` of the new layer in the blend:
`GhiSharpB / GloB + RhoCapSharpB`. -/
@[expose]
def raBlendSharp (P : DesignParams) (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData)
    (j : ℕ) (Wp : ℝ) : ℝ :=
  GhiSharpB P cG cB pd j Wp / GloB cG cB pd j + RhoCapSharpB cG cB pd j Wp

/-- In the assumed blend bands, `|SigmaIdx prev - SigmaIdx top| ≤ SigDiffSharpB`, given that the
angle between the top two layers is at most `vthTopCap`. -/
private theorem abs_SigmaIdx_prev_sub_top_sharp_le {P : DesignParams} (hP : P.Admissible)
    {W : StageWindows}
    {N1 : ℝ} {k : ℕ → ℕ} (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (j : ℕ) (hj : 1 ≤ j)
    (hσ : ∀ kk : Fin (j + 1), kk.val + 1 ≤ j → 0 < sigAt (protocolData W.CS P N1 k) kk)
    (hlo : 0 ≤ cB.carried.vthOldLoA)
    (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt (protocolData W.CS P N1 k) l) (t : ℝ)
    {y : StageState (j + 1)} (hA : (blendBoxes cB (protocolData W.CS P N1 k) j).InAssumed y)
    {Wp : ℝ}
    (hWp : |y.Omega (prevIdx j)| ≤ Wp)
    (hch : ∀ q : Fin (j + 1), 0 < Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P y q 1)
    (hθ : |OldStrainState.thetaIdx (setupAt (protocolData W.CS P N1 k) j).P y (prevIdx j)
      (Fin.last j)| ≤
      BlendCaps.vthTopCap cG cB (protocolData W.CS P N1 k) j) :
    |Readings.SigmaIdx (protocolData W.CS P N1 k).pr.eta (setupAt (protocolData W.CS P N1 k) j).P t
        y (prevIdx j) -
        Readings.SigmaIdx (protocolData W.CS P N1 k).pr.eta (setupAt (protocolData W.CS P N1 k) j).P
          t y (Fin.last j)| ≤
      SigDiffSharpB cG cB (protocolData W.CS P N1 k) j Wp := by
  set pd := protocolData W.CS P N1 k
  set Pl := (setupAt pd j).P
  set V := BlendCaps.vthTopCap cG cB pd j
  have htop : Readings.SigmaIdx pd.pr.eta Pl t y (Fin.last j) =
      (∑ q : Fin (j + 1), if q < prevIdx j then
        Readings.ramp pd.pr.eta Pl t q * y.Omega q *
            (inner ℝ (Mat2.perp (Readings.ehat Pl y q)) (Readings.ehat Pl y (Fin.last j))) ^ 2
        else 0) +
      Readings.ramp pd.pr.eta Pl t (prevIdx j) * y.Omega (prevIdx j) *
        (inner ℝ (Mat2.perp (Readings.ehat Pl y (prevIdx j)))
            (Readings.ehat Pl y (Fin.last j))) ^ 2 := by
    unfold Readings.SigmaIdx; rw [sum_lt_last_eq hj]
  have hprev : Readings.SigmaIdx pd.pr.eta Pl t y (prevIdx j) =
      ∑ q : Fin (j + 1), if q < prevIdx j then
        Readings.ramp pd.pr.eta Pl t q * y.Omega q *
            (inner ℝ (Mat2.perp (Readings.ehat Pl y q)) (Readings.ehat Pl y (prevIdx j))) ^ 2
        else 0 := rfl
  rw [htop, hprev, ← sub_sub, ← Finset.sum_sub_distrib]
  unfold SigDiffSharpB
  rw [add_comm (Wp * V ^ 2)]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    by_cases hq : q < prevIdx j
    · rw [ite_eq_left hq, ite_eq_left hq, ite_eq_left hq, ← mul_sub]
      have hw : |Readings.ramp pd.pr.eta Pl t q| ≤ 1 := by
        unfold Readings.ramp
        obtain ⟨h0, h1⟩ := RecoverGParentCore.eta_mem_unit hP (Pl.Gam q * (t - Pl.tin q))
        exact abs_le.2 ⟨by change -1 ≤ P.eta _; linarith, h1⟩
      have hΩ := abs_Omega_le_WcapB cB j hσ hA hWp q (lt_of_lt_of_le hq (Fin.le_last _))
      unfold WcapB at hΩ; rw [ite_eq_right (ne_of_lt hq)] at hΩ
      have hp_ : inner ℝ (Mat2.perp (Readings.ehat Pl y q)) (Readings.ehat Pl y (prevIdx j)) =
          -Real.sin (OldStrainState.thetaIdx Pl y q (prevIdx j)) :=
        OldStrainState.inner_perp_ehat_ehat Pl y q (prevIdx j) (hch q) (hch _)
      have ht_ : inner ℝ (Mat2.perp (Readings.ehat Pl y q)) (Readings.ehat Pl y (Fin.last j)) =
          -Real.sin (OldStrainState.thetaIdx Pl y q (Fin.last j)) :=
        OldStrainState.inner_perp_ehat_ehat Pl y q (Fin.last j) (hch q) (hch _)
      rw [hp_, ht_, neg_sq, neg_sq]
      set a := OldStrainState.thetaIdx Pl y q (prevIdx j) with ha
      set b := OldStrainState.thetaIdx Pl y q (Fin.last j) with hb
      have hab : b = a + OldStrainState.thetaIdx Pl y (prevIdx j) (Fin.last j) := by
        rw [ha, hb]; exact (OldStrainState.thetaIdx_add Pl y q (prevIdx j) (Fin.last j)).symm
      have ha_le : |a| ≤ oldTiltSumB cB pd j q :=
        abs_thetaIdx_old_le hlo hsc hA q (prevIdx j) hq.le le_rfl
      have hdiff : |Real.sin a ^ 2 - Real.sin b ^ 2| ≤ V * (2 * oldTiltSumB cB pd j q + V) := by
        rw [BoussinesqBlowup.ReducedSystem.prufer_unique_aux2, abs_mul]
        have h1 : |Real.sin (a + b)| ≤ 2 * oldTiltSumB cB pd j q + V := by
          refine Real.abs_sin_le_abs.trans ?_
          rw [hab]
          calc |a + (a + OldStrainState.thetaIdx Pl y (prevIdx j) (Fin.last j))|
              ≤ |a| + (|a| + |OldStrainState.thetaIdx Pl y (prevIdx j) (Fin.last j)|) :=
                (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
            _ ≤ oldTiltSumB cB pd j q + (oldTiltSumB cB pd j q + V) :=
              add_le_add ha_le (add_le_add ha_le hθ)
            _ = 2 * oldTiltSumB cB pd j q + V := by ring
        have h2 : |Real.sin (a - b)| ≤ V := by
          refine Real.abs_sin_le_abs.trans ?_
          rw [hab, show a - (a + OldStrainState.thetaIdx Pl y (prevIdx j) (Fin.last j)) =
            -OldStrainState.thetaIdx Pl y (prevIdx j) (Fin.last j) by ring, abs_neg]
          exact hθ
        calc |Real.sin (a + b)| * |Real.sin (a - b)| ≤ (2 * oldTiltSumB cB pd j q + V) * V :=
            mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
          _ = V * (2 * oldTiltSumB cB pd j q + V) := by ring
      rw [abs_mul, abs_mul]
      calc |Readings.ramp pd.pr.eta Pl t q| * |y.Omega q| * |Real.sin a ^ 2 - Real.sin b ^ 2|
          ≤ 1 * (omOldAbsB cB * sigAt pd q.val) * (V * (2 * oldTiltSumB cB pd j q + V)) :=
            mul_le_mul (mul_le_mul hw hΩ (abs_nonneg _) zero_le_one) hdiff (abs_nonneg _) (by grind)
        _ = omOldAbsB cB * sigAt pd q.val * (V * (2 * oldTiltSumB cB pd j q + V)) := by ring
    · rw [ite_eq_right hq, ite_eq_right hq, ite_eq_right hq, sub_zero, abs_zero]
  · have hw : |Readings.ramp pd.pr.eta Pl t (prevIdx j)| ≤ 1 := by
      unfold Readings.ramp
      obtain ⟨h0, h1⟩ :=
        RecoverGParentCore.eta_mem_unit hP (Pl.Gam (prevIdx j) * (t - Pl.tin (prevIdx j)))
      exact abs_le.2 ⟨by change -1 ≤ P.eta _; linarith, h1⟩
    have h2 : |inner ℝ (Mat2.perp (Readings.ehat Pl y (prevIdx j)))
        (Readings.ehat Pl y (Fin.last j))| ≤ V :=
      (OldStrainState.abs_inner_perp_ehat_ehat_le Pl y (prevIdx j)
        (Fin.last j) (hch _) (hch _)).trans hθ
    have hsq : |inner ℝ (Mat2.perp (Readings.ehat Pl y (prevIdx j)))
        (Readings.ehat Pl y (Fin.last j))| ^ 2 ≤ V ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hW0 : 0 ≤ Wp := (abs_nonneg _).trans hWp
    rw [abs_mul, abs_mul, abs_pow]
    calc |Readings.ramp pd.pr.eta Pl t (prevIdx j)| * |y.Omega (prevIdx j)| *
          |inner ℝ (Mat2.perp (Readings.ehat Pl y (prevIdx j)))
              (Readings.ehat Pl y (Fin.last j))| ^ 2
        ≤ 1 * Wp * V ^ 2 := mul_le_mul (mul_le_mul hw hWp (abs_nonneg _) zero_le_one) hsq
              (by positivity) (by positivity)
      _ = Wp * V ^ 2 := by ring

/-- In the assumed blend bands, the strain sum on the newest layer is at most `SigCapSharpB`. -/
private theorem acoef_logRate_blend_sharp_sigTop {P : DesignParams} (hP : P.Admissible)
    {W : StageWindows} {N1 : ℝ} {k : ℕ → ℕ} (cG : BoxesGrowth.GrowthBoxConsts)
    (cB : BlendBoxConsts) (j : ℕ) (hj : 1 ≤ j)
    (hσ : ∀ kk : Fin (j + 1), kk.val + 1 ≤ j → 0 < sigAt (protocolData W.CS P N1 k) kk)
    (hlo : 0 ≤ cB.carried.vthOldLoA)
    (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt (protocolData W.CS P N1 k) l)
    {y : StageState (j + 1)} (t : ℝ)
    (hAt : (blendBoxes cB (protocolData W.CS P N1 k) j).InAssumed y)
    (hcht : ∀ kk : Fin (j + 1), 0 < Readings.zeta
      (setupAt (protocolData W.CS P N1 k) j).P y kk 1)
    {Wp : ℝ} (hWpt : |y.Omega (prevIdx j)| ≤ Wp)
    (hθV : |OldStrainState.thetaIdx (setupAt (protocolData W.CS P N1 k) j).P y (prevIdx j)
      (Fin.last j)| ≤
      BlendCaps.vthTopCap cG cB (protocolData W.CS P N1 k) j) :
    |Readings.SigmaIdx (protocolData W.CS P N1 k).pr.eta
      (setupAt (protocolData W.CS P N1 k) j).P t y (Fin.last j)| ≤
      SigCapSharpB cG cB (protocolData W.CS P N1 k) j Wp := by
  set pd := protocolData W.CS P N1 k
  set Pl := (setupAt pd j).P
  set V := BlendCaps.vthTopCap cG cB pd j
  have hV0 : 0 ≤ V := (abs_nonneg _).trans hθV
  have hzp := hcht (prevIdx j)
  have hi2 := hcht (Fin.last j)
  unfold SigCapSharpB Readings.SigmaIdx
  rw [sum_lt_last_eq hj]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact abs_sigmaSum_below_sharp_le hP cB j hσ hlo hsc t hAt hWpt hV0 hcht
        (prevIdx j) (Fin.last j)
      le_rfl (fun q hq ↦ abs_thetaIdx_old_top_le hlo hsc hAt q hq.le hθV)
  · have hw1 : |Readings.ramp pd.pr.eta Pl t (prevIdx j)| ≤ 1 := by
      unfold Readings.ramp
      obtain ⟨h0, h1⟩ :=
        RecoverGParentCore.eta_mem_unit hP (Pl.Gam (prevIdx j) * (t - Pl.tin (prevIdx j)))
      exact abs_le.2 ⟨by change -1 ≤ P.eta _; linarith, h1⟩
    have h2 : |inner ℝ (Mat2.perp (Readings.ehat Pl y (prevIdx j)))
        (Readings.ehat Pl y (Fin.last j))| ≤ V :=
      (OldStrainState.abs_inner_perp_ehat_ehat_le Pl y (prevIdx j)
        (Fin.last j) hzp hi2).trans hθV
    have hsq : |inner ℝ (Mat2.perp (Readings.ehat Pl y (prevIdx j)))
        (Readings.ehat Pl y (Fin.last j))| ^ 2 ≤ V ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hW0 : 0 ≤ Wp := (abs_nonneg _).trans hWpt
    rw [abs_mul, abs_mul, abs_pow]
    calc |Readings.ramp pd.pr.eta Pl t (prevIdx j)| * |y.Omega (prevIdx j)| *
          |inner ℝ (Mat2.perp (Readings.ehat Pl y (prevIdx j)))
              (Readings.ehat Pl y (Fin.last j))| ^ 2
        ≤ 1 * Wp * V ^ 2 := mul_le_mul (mul_le_mul hw1 hWpt (abs_nonneg _) zero_le_one) hsq
              (by positivity) (by positivity)
      _ = Wp * V ^ 2 := by ring

/-- In the assumed blend bands, the log rate of the newest covector norm is at most
`RhoCapSharpB`. -/
private theorem acoef_logRate_blend_sharp_rho {P : DesignParams} (hP : P.Admissible)
    {W : StageWindows} {N1 : ℝ} {k : ℕ → ℕ} (cG : BoxesGrowth.GrowthBoxConsts)
    (cB : BlendBoxConsts) (j : ℕ) (hj : 1 ≤ j)
    (hσ : ∀ kk : Fin (j + 1), kk.val + 1 ≤ j → 0 < sigAt (protocolData W.CS P N1 k) kk)
    (hlo : 0 ≤ cB.carried.vthOldLoA)
    (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt (protocolData W.CS P N1 k) l)
    {u : ℝ → StageState (j + 1) → ℝ} {ta c : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith (protocolData W.CS P N1 k).pr.eta
      (setupAt (protocolData W.CS P N1 k) j).P u)
      ((setupAt (protocolData W.CS P N1 k) j).U (protocolData W.CS P N1 k).th) ta c x)
    {t : ℝ} (ht : t ∈ Ioo ta c)
    (hAt : (blendBoxes cB (protocolData W.CS P N1 k) j).InAssumed (x t))
    (hcht : ∀ kk : Fin (j + 1), 0 < Readings.zeta
      (setupAt (protocolData W.CS P N1 k) j).P (x t) kk 1)
    (hζt : Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P (x t) (Fin.last j) ≠ 0)
    {Wp : ℝ} (hWpt : |(x t).Omega (prevIdx j)| ≤ Wp)
    (hθV : |OldStrainState.thetaIdx (setupAt (protocolData W.CS P N1 k) j).P (x t) (prevIdx j)
      (Fin.last j)| ≤
      BlendCaps.vthTopCap cG cB (protocolData W.CS P N1 k) j) :
    |(-(inner ℝ (Readings.Dbelow (protocolData W.CS P N1 k).pr.eta
          (setupAt (protocolData W.CS P N1 k) j).P t (x t) (u t (x t)) ((Fin.last j).val + 1)
          (Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P (x t) (Fin.last j)))
        (Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P (x t) (Fin.last j))) /
        ‖Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P (x t) (Fin.last j)‖) /
        ‖Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P (x t) (Fin.last j)‖| ≤
          RhoCapSharpB cG cB (protocolData W.CS P N1 k) j Wp := by
  set pd := protocolData W.CS P N1 k
  set Pl := (setupAt pd j).P
  set V := BlendCaps.vthTopCap cG cB pd j
  have hV0 : 0 ≤ V := (abs_nonneg _).trans hθV
  have hzp := hcht (prevIdx j)
  have hi2 := hcht (Fin.last j)
  rw [GrowthReadings.norm_logDeriv_eq_rhoSum hx ht (Fin.last j) hζt,
      abs_neg, sum_lt_last_eq hj]
  unfold RhoCapSharpB
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact abs_rhoSum_below_sharp_le hP cB j hσ hlo hsc t hAt hWpt hV0 hcht
        (prevIdx j) (Fin.last j)
      le_rfl (fun q hq ↦ abs_thetaIdx_old_top_le hlo hsc hAt q hq.le hθV)
  · have hw1 : |Readings.ramp pd.pr.eta Pl t (prevIdx j)| ≤ 1 := by
      unfold Readings.ramp
      obtain ⟨h0, h1⟩ :=
        RecoverGParentCore.eta_mem_unit hP (Pl.Gam (prevIdx j) * (t - Pl.tin (prevIdx j)))
      exact abs_le.2 ⟨by change -1 ≤ P.eta _; linarith, h1⟩
    have hk1 := norm_ehat_le_one Pl (x t) (prevIdx j)
    have hi1 := norm_ehat_le_one Pl (x t) (Fin.last j)
    have h11 : ‖Readings.ehat Pl (x t) (prevIdx j)‖ * ‖Readings.ehat Pl (x t) (Fin.last j)‖ ≤
        1 * 1 :=
      mul_le_mul hk1 hi1 (norm_nonneg _) zero_le_one
    have h1 : |inner ℝ (Readings.ehat Pl (x t) (prevIdx j))
        (Readings.ehat Pl (x t) (Fin.last j))| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans (by rw [one_mul] at h11; exact h11)
    have h2 : |inner ℝ (Mat2.perp (Readings.ehat Pl (x t) (prevIdx j)))
        (Readings.ehat Pl (x t) (Fin.last j))| ≤ V :=
      (OldStrainState.abs_inner_perp_ehat_ehat_le Pl (x t) (prevIdx j)
        (Fin.last j) hzp hi2).trans hθV
    have hW0 : 0 ≤ Wp := (abs_nonneg _).trans hWpt
    rw [abs_mul, abs_mul, abs_mul]
    calc |Readings.ramp pd.pr.eta Pl t (prevIdx j)| * |(x t).Omega (prevIdx j)| *
          (|inner ℝ (Readings.ehat Pl (x t) (prevIdx j)) (Readings.ehat Pl (x t) (Fin.last j))| *
            |inner ℝ (Mat2.perp (Readings.ehat Pl (x t) (prevIdx j)))
                (Readings.ehat Pl (x t) (Fin.last j))|)
        ≤ 1 * Wp * (1 * V) :=
          mul_le_mul (mul_le_mul hw1 hWpt (abs_nonneg _) zero_le_one)
                (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = Wp * V := by ring

/-- Along a blend trajectory in the assumed blend bands with `|Ω_prev| ≤ Wp`, `acoef` of the new
layer has a derivative `a'` with `|a'| ≤ raBlendSharp · acoef` at every interior time. -/
theorem acoef_logRate_blend_sharp {P : DesignParams} (hP : P.Admissible)
    {W : StageWindows} {N1 : ℝ}
    {k : ℕ → ℕ} (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (j : ℕ) (hj : 1 ≤ j)
    (hthl : 0 ≤ (protocolData W.CS P N1 k).th.lenLo) (hthz : 0 ≤ (protocolData W.CS P N1 k).th.z2Lo)
    (hthd : 0 ≤ (protocolData W.CS P N1 k).th.detLo)
    (hL : BlendReadings.TrackLetters cG cB (protocolData W.CS P N1 k) j)
    (haP : cB.carried.aPrevTolA < 1) (haO : cB.carried.aOldTolA < 1)
    (hσ : ∀ kk : Fin (j + 1), kk.val + 1 ≤ j → 0 < sigAt (protocolData W.CS P N1 k) kk)
    (hlo : 0 ≤ cB.carried.vthOldLoA)
    (hsc : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt (protocolData W.CS P N1 k) l)
    {u : ℝ → StageState (j + 1) → ℝ} {ta c : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith (protocolData W.CS P N1 k).pr.eta
      (setupAt (protocolData W.CS P N1 k) j).P u)
      ((setupAt (protocolData W.CS P N1 k) j).U (protocolData W.CS P N1 k).th) ta c x)
    (hA : ∀ s ∈ Icc ta c, (blendBoxes cB (protocolData W.CS P N1 k) j).InAssumed (x s))
    (hch : ∀ s ∈ Icc ta c, ∀ kk : Fin (j + 1), 0 <
      Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P (x s) kk 1)
    (hw : ∀ s ∈ Ioo ta c, Readings.ramp (protocolData W.CS P N1 k).pr.eta
      (setupAt (protocolData W.CS P N1 k) j).P s (prevIdx j) = 1)
    (hUta : blendStart (protocolData W.CS P N1 k) j ∈ StageField.Uopen (protocolData W.CS P N1 k).th
      (setupAt (protocolData W.CS P N1 k) j).P)
    (hG : (BoxesGrowth.growthBoxes cG.box (setupAt (protocolData W.CS P N1 k) j).P
      (BoxesGrowth.Frozen.ofStage cG.cap (protocolData W.CS P N1 k) j)).InRecovered (blendStart
        (protocolData W.CS P N1 k) j))
    (hNall : ∀ kk : Fin (j + 1), 0 < (setupAt (protocolData W.CS P N1 k) j).P.Nlay kk)
    {Wp : ℝ} (hWp : ∀ s ∈ Icc ta c, |(x s).Omega (prevIdx j)| ≤ Wp) :
    ∀ t ∈ Ioo ta c, ∃ a' : ℝ,
      HasDerivAt (fun s ↦ Readings.acoef (protocolData W.CS P N1 k).pr.eta
        (setupAt (protocolData W.CS P N1 k) j).P s (x s)
        (Fin.last j)) a' t ∧
      |a'| ≤ raBlendSharp P cG cB (protocolData W.CS P N1 k) j Wp *
        Readings.acoef (protocolData W.CS P N1 k).pr.eta (setupAt (protocolData W.CS P N1 k) j).P t
          (x t) (Fin.last j) := by
  set pd := protocolData W.CS P N1 k
  set Pl := (setupAt pd j).P with hPl
  intro t ht
  have htI : t ∈ Icc ta c := Ioo_subset_Icc_self ht
  have hU : x t ∈ StageField.Uopen pd.th Pl := hx.mem t htI
  have hAt := hA t htI
  have hζ : ∀ kk : Fin (j + 1), Readings.zeta Pl (x t) kk ≠ 0 := fun kk ↦
    Along.zeta_ne_zero_of_mem_Uopen hthl hU kk
  have hdet : ∀ kk : Fin (j + 1), kk ≤ Fin.last j → ∀ s ∈ Icc ta c, Mat2.det ((x s).M kk) ≠ 0 :=
    fun kk _ s hs ↦ Along.det_ne_zero_of_mem_Uopen hthd (hx.mem s hs) kk
  have hi2 : 0 < Readings.zeta Pl (x t) (Fin.last j) 1 := hch t htI (Fin.last j)
  have hchart : ∀ kk : Fin (j + 1), kk < Fin.last j → 0 < Readings.zeta Pl (x t) kk 1 :=
    fun kk _ ↦ hch t htI kk
  have hN : 0 < Pl.Nlay (Fin.last j) := by rw [hPl, hL.Nlay_eq]; exact hL.Nlay_pos
  set V := BlendCaps.vthTopCap cG cB pd j
  have hstart := BlendCaps.vthTop_window_of_growthRecovered (cG := cG) hj hG
  have hVcap : |varthetaIdx Pl (x t) (Fin.last j)| ≤ V :=
    BlendCaps.abs_vthTop_le_vthTopCap hAt hL.scale_nonneg hstart
  have hθV : |OldStrainState.thetaIdx Pl (x t) (prevIdx j) (Fin.last j)| ≤ V := by
    have h : OldStrainState.thetaIdx Pl (x t) (prevIdx j) (Fin.last j) =
        varthetaIdx Pl (x t) (Fin.last j) := by
      unfold OldStrainState.thetaIdx varthetaIdx BoxesGrowth.tiltChart tiltIdx Readings.ehat
      rw [dite_eq_right (by simp; omega)]
      rfl
    rw [h]; exact hVcap
  have heta : ∀ yy : ℝ, HasDerivAt pd.pr.eta (deriv P.eta yy) yy := fun yy ↦
    ((hP.eta_smooth.differentiable (by simp)) yy).hasDerivAt
  have hA' := fun kk (_ : kk < Fin.last j) ↦ Along.hasDerivAt_Aamp hx ht kk (hζ kk)
  have hwprev : HasDerivAt (fun s ↦ Readings.ramp pd.pr.eta Pl s (prevIdx j)) 0 t := by
    refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hw s hs
  have hw' : ∀ kk : Fin (j + 1), kk < Fin.last j →
      HasDerivAt (fun s ↦ Readings.ramp pd.pr.eta Pl s kk)
      (if kk = prevIdx j then 0 else Pl.Gam kk * deriv P.eta (Pl.Gam kk * (t - Pl.tin kk))) t := by
    intro kk _
    by_cases hp : kk = prevIdx j
    · rw [ite_eq_left hp, hp]; exact hwprev
    · rw [ite_eq_right hp]; exact Along.hasDerivAt_ramp heta Pl t kk
  have hG' := GrowthReadings.hasDerivAt_calGState hx ht (Fin.last j) hi2 hchart hA' hw'
  have hder := GrowthReadings.hasDerivAt_acoef_via_calG hx ht (Fin.last j) hdet hi2
      hchart hN.ne' hG'
  refine ⟨_, hder, ?_⟩
  have hWpt := hWp t htI
  have hwt := hw t ht
  have hη : ∀ τ : ℝ, 0 ≤ pd.pr.eta τ ∧ pd.pr.eta τ ≤ 1 :=
    fun τ ↦ RecoverGParentCore.eta_mem_unit hP τ
  have halo := RecoverBPampBoxes.acoef_top_ge_blend cG cB pd j hj t (x t) hthz hthl hU hUta hη
      hwt hL.Nlay_pos
    hL.Nlay_eq hL.aPrev_le_one hL.chiHi_pos hL.ang_lo hL.ang_hi hσ hL.num_nonneg hG hAt
  have hzwin := BlendReadings.norm_zeta_top_window_blend cG cB pd j (x t) hthl
      hL.chiLo_pos hU hUta hG hAt
  have hcalG := GrowthReadings.acoef_eq_calGState_div pd.pr.eta Pl t (x t) (Fin.last j) hi2 hchart
  have hζlo : 0 < cG.box.chiLoR * Real.exp (-cB.rhoTopDriftA) :=
    mul_pos hL.chiLo_pos (Real.exp_pos _)
  have hGlo0 : 0 < GloB cG cB pd j := by
    unfold GloB; exact mul_pos hL.aLo_pos (mul_pos hL.Nlay_pos hζlo)
  have hGlo : GloB cG cB pd j ≤ calGState pd.pr.eta Pl t (x t) (Fin.last j) := by
    have heq : calGState pd.pr.eta Pl t (x t) (Fin.last j) =
        Readings.acoef pd.pr.eta Pl t (x t) (Fin.last j) *
          (Pl.Nlay (Fin.last j) * ‖Readings.zeta Pl (x t) (Fin.last j)‖) := by
      have hz0 : ‖Readings.zeta Pl (x t) (Fin.last j)‖ ≠ 0 := (norm_pos_iff.2 (hζ _)).ne'
      rw [hcalG]; field_simp [hz0, hN.ne']
    rw [heq]
    unfold GloB
    have h1 : (setupAt pd j).inp.Nlay * (cG.box.chiLoR * Real.exp (-cB.rhoTopDriftA)) ≤
        Pl.Nlay (Fin.last j) * ‖Readings.zeta Pl (x t) (Fin.last j)‖ := by
      rw [hPl, hL.Nlay_eq]
      exact mul_le_mul_of_nonneg_left hzwin.1 hL.Nlay_pos.le
    exact mul_le_mul halo h1 (mul_pos hL.Nlay_pos hζlo).le ((hL.aLo_pos.le).trans halo)
  have hΘtop : ∀ kk : Fin (j + 1), kk < Fin.last j →
      |OldStrainState.thetaIdx Pl (x t) kk (Fin.last j)| ≤ thetaCapB cG cB pd j kk := by
    intro kk hk
    have hkp : kk ≤ prevIdx j := by
      rw [Fin.lt_def] at hk; rw [Fin.le_def]; simp [prevIdx] at hk ⊢; omega
    unfold thetaCapB
    exact abs_thetaIdx_old_top_le hlo hsc hAt kk hkp hθV
  have hSi := acoef_logRate_blend_sharp_sigTop hP cG cB j hj hσ hlo hsc t hAt (hch t htI) hWpt
    hθV
  have hGhi := GrowthReadings.abs_calGState_deriv_le' pd.pr.eta Pl t (x t) (Fin.last j)
    (A' := fun kk ↦ Pl.Nlay kk *
      (-(inner ℝ (Readings.Dbelow pd.pr.eta Pl t (x t) (u t (x t)) (kk.val + 1)
        (Readings.zeta Pl (x t) kk)) (Readings.zeta Pl (x t) kk)) / ‖Readings.zeta Pl (x t) kk‖) *
        Readings.Pamp (x t) kk + Pl.Nlay kk * ‖Readings.zeta Pl (x t) kk‖ *
        (-(Readings.acoef pd.pr.eta Pl t (x t) kk * (x t).Omega kk)))
    (w' := fun kk ↦ if kk = prevIdx j then
      0 else Pl.Gam kk * deriv P.eta (Pl.Gam kk * (t - Pl.tin kk)))
    (ω := omegaB P pd j) (α := alphaSharpB cB pd j Wp) (Acap := AcapB cB pd j)
      (Θc := thetaCapB cG cB pd j)
    (Dcap := sigDiffCapB cG cB pd j Wp) (Si := SigCapSharpB cG cB pd j Wp)
    hSi
    (fun kk hk ↦ by
      have hkp : kk ≤ prevIdx j := by
        rw [Fin.lt_def] at hk; rw [Fin.le_def]; simp [prevIdx] at hk ⊢; omega
      unfold sigDiffCapB
      by_cases hp : kk = prevIdx j
      · rw [ite_eq_left hp, hp]
        exact abs_SigmaIdx_prev_sub_top_sharp_le hP cG cB j hj hσ hlo hsc t hAt hWpt (hch t htI) hθV
      · rw [ite_eq_right hp]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · unfold Readings.SigmaIdx
          exact abs_sigmaSum_below_sharp_le hP cB j hσ hlo hsc t hAt hWpt le_rfl
              (hch t htI) kk kk hkp
            (fun q hq ↦ by rw [add_zero]; exact abs_thetaIdx_old_le hlo hsc hAt q kk hq.le hkp)
        · exact hSi)
    (fun kk hk ↦ by
      refine le_trans Real.abs_sin_le_abs ?_
      have he : Real.arcsin (Readings.ehat Pl (x t) (Fin.last j) 0) -
          Real.arcsin (Readings.ehat Pl (x t) kk 0) =
          OldStrainState.thetaIdx Pl (x t) kk (Fin.last j) := by
        unfold OldStrainState.thetaIdx BoxesGrowth.tiltChart; rfl
      rw [he]; exact hΘtop kk hk)
    (fun kk hk ↦ by
      obtain ⟨hLf, hLA, hAc⟩ := Aamp_window_B cB j haP haO hσ hAt kk hk
      exact ⟨hLf.le.trans hLA, hAc⟩)
    (fun kk hk ↦ by
      obtain ⟨hLf, -, -⟩ := Aamp_window_B cB j haP haO hσ hAt kk hk
      unfold alphaSharpB
      refine add_nonneg ?_ ?_
      · unfold rhoOldRateSharpB
        refine Finset.sum_nonneg fun q _ ↦ ?_
        split_ifs with hq
        · exact mul_nonneg (mul_nonneg (omOldAbsB_nonneg cB)
              (hσ q (by rw [Fin.lt_def] at hq; simp [prevIdx] at hq; omega)).le)
            (by rw [add_zero]; exact oldTiltSumB_nonneg_of_inAssumed hlo hsc hAt q)
        · exact le_rfl
      refine div_nonneg (mul_nonneg ?_
          ((abs_nonneg _).trans (abs_Omega_le_WcapB cB j hσ hAt hWpt kk hk))) hLf.le
      exact (norm_nonneg _).trans
          (norm_Gbelow_le_gOldCeilB hP cB j haP haO hσ t hAt (prevIdx j) le_rfl))
    (fun kk hk ↦ by
      have hkp : kk ≤ prevIdx j := by
        rw [Fin.lt_def] at hk; rw [Fin.le_def]; simp [prevIdx] at hk ⊢; omega
      obtain ⟨hLf, hLA, _⟩ := Aamp_window_B cB j haP haO hσ hAt kk hk
      have hNk : 0 < Pl.Nlay kk := hNall kk
      unfold alphaSharpB
      refine abs_Aamp_deriv_le pd.pr.eta Pl t (x t) kk hNk (hζ kk) (hLf.trans_le hLA) ?_ ?_
      · rw [GrowthReadings.norm_logDeriv_eq_rhoSum hx ht kk (hζ kk), abs_neg]
        exact abs_rhoSum_below_sharp_le hP cB j hσ hlo hsc t hAt hWpt le_rfl (hch t htI) kk kk hkp
          (fun q hq ↦ by rw [add_zero]; exact abs_thetaIdx_old_le hlo hsc hAt q kk hq.le hkp)
      · exact abs_logPrate_of_caps pd.pr.eta Pl t (x t) kk hNk (hζ kk)
          (norm_Gbelow_le_gOldCeilB hP cB j haP haO hσ t hAt kk hkp)
          (abs_Omega_le_WcapB cB j hσ hAt hWpt kk hk) hLf hLA)
    (fun kk _ ↦ by
      unfold Readings.ramp
      exact RecoverGParentCore.eta_mem_unit hP _)
    (fun kk _ ↦ by
      unfold omegaB
      by_cases hp : kk = prevIdx j
      · simp only [hp, ite_true, abs_zero, le_refl]
      · rw [ite_eq_right hp, ite_eq_right hp, abs_mul]
        exact mul_le_mul_of_nonneg_left (hP.eta_deriv_bound _) (abs_nonneg _))
  have hρ := acoef_logRate_blend_sharp_rho hP cG cB j hj hσ hlo hsc hx ht hAt (hch t htI)
    (hζ _) hWpt hθV
  have hfin := GrowthReadings.abs_acoef_deriv_le pd.pr.eta Pl t (x t) (Fin.last j) hN (hζ _) hcalG
      hGlo0 hGlo hGhi hρ
  unfold raBlendSharp GhiSharpB
  exact hfin

end AffineCore.Skeleton.StageAux.BlendAcoefRate

end
