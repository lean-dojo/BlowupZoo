/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Fan.Gap
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Core.Elab
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Core.Init
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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

/-!
# Theorem 3.1 with perturbed feeding and torque

The perturbed gap system `z' = ω`, `Θ' = p W`, `W' = q Θ` (`SolvesGapPert`) on a window where the
turn `z` sweeps from `-X` to `X` at a rate in `[Ωm, Ωp]`, the feeding `p (1 + z^2)` stays in
`[1 - μm, 1 + μp]` and the torque `q` in `[1 - νm, 1 + νp]` (`GapWindowPert`). In the tower the
feeding and torque coefficients of a new layer are only close to their model values
`1 / (1 + z^2)` and `1`, and this is the form in which the manuscript's Theorem 3.1 keeps the layer
on its growing mode `W / Θ ≈ sqrt(1 + z^2)` between stages.

`pert_trap` says that a ratio once within `η` of the growing mode stays within `η` when the push
`pertPush` is below `(1 - μm) η (2 - η) / sqrt(1 + X^2)`. `pert_capture` adds that a ratio starting
at most `η` above the mode is captured after the time `sqrt(1 + X^2) / pertClimb`.
`gapWindowPert_capture_growth` collects positivity, the sweep bounds of `pert_sweep`, capture, the
value at the exit and a lower bound on the growth of `log Θ` across the window. `pert_constants`
checks the trap and climb conditions for the constants the tower uses at `X = 1` and `η = 1/50`.

## How it works

Where `Θ > 0` the ratio `r = W / Θ` solves the Riccati equation `r' = q - p r^2`, and
`(log Θ)' = p r` (`pert_riccati`). For the model coefficients the right side is
`1 - r^2 / (1 + z^2)`, which vanishes on the growing mode `r = sqrt(1 + z^2)` and pulls `r` towards
it from both sides. The errors of feeding and torque and the motion of the mode, whose slope changes
at a rate at most `Ωp` (`eigenSlope_deriv`), push by at most `pertPush`, while at a distance between
`η` and `1` from the mode the pull is at least `(1 - μm) η (2 - η) / sqrt(1 + X^2)`
(`trap_boundary_le`). Under the trap condition the distance therefore cannot grow there, and
`Kit.abs_le_of_trap` keeps the ratio in the band `|W / Θ - sqrt(1 + z^2)| ≤ η` once it is there
(`pert_trap_of`). The same estimate shows that a ratio starting at most `η` above the mode never
rises more than `η` above it. Below the band the ratio climbs at least at the rate `pertClimb`; from
`r ≥ 0` it would reach `sqrt(1 + X^2)`, the largest value of the mode on the window, by the time
`sqrt(1 + X^2) / pertClimb`, so it enters the band before then (`pert_capture_of`). Inside the band
`p r` is at least `(1 - μm) (1 - η) gapRate z`, and integrating `(log Θ)' = p r` from the capture
time on gives the growth bound of `gapWindowPert_capture_growth`.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Fan

/-- `(z, Θ, W)` is continuous on `[0, T]` and solves `z' = ω`, `Θ' = p W`, `W' = q Θ` on `(0, T)`,
the gap system with feeding coefficient `p` and torque coefficient `q`. -/
structure SolvesGapPert (ω p q z Θ W : ℝ → ℝ) (T : ℝ) : Prop where
  /-- The turn `z` is continuous on `[0, T]`. -/
  cont_z : ContinuousOn z (Icc 0 T)
  /-- The temperature amplitude `Θ` is continuous on `[0, T]`. -/
  cont_Θ : ContinuousOn Θ (Icc 0 T)
  /-- The vorticity amplitude `W` is continuous on `[0, T]`. -/
  cont_W : ContinuousOn W (Icc 0 T)
  /-- The turn moves at the shear rate, `z' = ω`. -/
  dz : ∀ t ∈ Ioo 0 T, HasDerivAt z (ω t) t
  /-- Feeding, `Θ' = p W`. -/
  dΘ : ∀ t ∈ Ioo 0 T, HasDerivAt Θ (p t * W t) t
  /-- Torque, `W' = q Θ`. -/
  dW : ∀ t ∈ Ioo 0 T, HasDerivAt W (q t * Θ t) t

/-- A window of the perturbed gap system: a solution on `[0, T]` whose turn sweeps from `z(0) = -X`
to `z(T) = X` at a rate in `[Ωm, Ωp]` with `Ωm > 0`, with feeding `p (1 + z^2)` in
`[1 - μm, 1 + μp]` and torque `q` in `[1 - νm, 1 + νp]`, all error sizes nonnegative and
`μm < 1`. -/
structure GapWindowPert (ω p q z Θ W : ℝ → ℝ) (X Ωm Ωp μm μp νm νp T : ℝ) : Prop where
  /-- The half-width `X` of the sweep is positive. -/
  X_pos : 0 < X
  /-- The window has positive length. -/
  T_pos : 0 < T
  /-- The functions solve the perturbed gap system on `[0, T]`. -/
  solves : SolvesGapPert ω p q z Θ W T
  /-- The lower shear rate is positive. -/
  Ωm_pos : 0 < Ωm
  /-- The shear rate stays in `[Ωm, Ωp]`. -/
  band : ∀ t ∈ Ioo 0 T, Ωm ≤ ω t ∧ ω t ≤ Ωp
  /-- The scaled feeding `p (1 + z^2)` stays in `[1 - μm, 1 + μp]`. -/
  feed : ∀ t ∈ Ioo 0 T, 1 - μm ≤ p t * (1 + z t ^ 2) ∧ p t * (1 + z t ^ 2) ≤ 1 + μp
  /-- The torque coefficient stays in `[1 - νm, 1 + νp]`. -/
  torque : ∀ t ∈ Ioo 0 T, 1 - νm ≤ q t ∧ q t ≤ 1 + νp
  /-- The lower feeding error is nonnegative. -/
  μm_nonneg : 0 ≤ μm
  /-- The lower feeding error is below one, so the feeding stays positive. -/
  μm_lt_one : μm < 1
  /-- The upper feeding error is nonnegative. -/
  μp_nonneg : 0 ≤ μp
  /-- The lower torque error is nonnegative. -/
  νm_nonneg : 0 ≤ νm
  /-- The upper torque error is nonnegative. -/
  νp_nonneg : 0 ≤ νp
  /-- The turn enters the window at `-X`. -/
  entry : z 0 = -X
  /-- The turn leaves the window at `X`. -/
  exit : z T = X

/-- The push `Ωp + max(νp + μm, νm + μp)` on the deviation of `W / Θ` from the growing mode, from
the shear and the errors of feeding and torque. -/
def pertPush (Ωp μm μp νm νp : ℝ) : ℝ := Ωp + max (νp + μm) (νm + μp)

/-- The climb rate `1 - νm - (1 + μp) (1 - η / sqrt(1 + X^2))^2`, a lower bound for the rate of
`W / Θ` while it sits more than `η` below the growing mode. -/
def pertClimb (X μp νm η : ℝ) : ℝ := 1 - νm - (1 + μp) * (1 - gapRate X * η) ^ 2

/-- If `p, q > 0`, `W(0) ≥ 0` and `Θ > 0` on `[0, τ)`, then `W > 0` on `(0, τ]` and `Θ` is strictly
increasing on `[0, τ]`. It is the step of `pert_pos` up to the first zero of `Θ`. -/
private theorem pert_pos_aux (ω p q z Θ W : ℝ → ℝ) (T τ : ℝ) (hs : SolvesGapPert ω p q z Θ W T)
    (hp : ∀ t ∈ Ioo 0 T, 0 < p t) (hq : ∀ t ∈ Ioo 0 T, 0 < q t)
    (hW : 0 ≤ W 0) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hpos : ∀ t ∈ Ico 0 τ, 0 < Θ t) :
    (∀ t ∈ Ioc 0 τ, 0 < W t) ∧ StrictMonoOn Θ (Icc 0 τ) := by
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτT
  have hWmono : StrictMonoOn W (Icc 0 τ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 τ) (hs.cont_W.mono hsub)
    rw [interior_Icc]
    intro t ht
    have htT : t ∈ Ioo 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 hτT⟩
    rw [(hs.dW t htT).deriv]
    exact mul_pos (hq t htT) (hpos t ⟨ht.1.le, ht.2⟩)
  have hWpos : ∀ t ∈ Ioc 0 τ, 0 < W t := by
    intro t ht
    exact lt_of_le_of_lt hW (hWmono (left_mem_Icc.mpr hτ0) ⟨ht.1.le, ht.2⟩ ht.1)
  refine ⟨hWpos, ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 τ) (hs.cont_Θ.mono hsub)
  rw [interior_Icc]
  intro t ht
  have htT : t ∈ Ioo 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 hτT⟩
  rw [(hs.dΘ t htT).deriv]
  exact mul_pos (hp t htT) (hWpos t ⟨ht.1, ht.2.le⟩)

/-- With positive feeding and torque, `Θ(0) > 0` and `W(0) ≥ 0`, the temperature amplitude stays
positive and the vorticity amplitude nonnegative on `[0, T]`, and `W > 0` on `(0, T]`. -/
theorem pert_pos (ω p q z Θ W : ℝ → ℝ) (T : ℝ) (hs : SolvesGapPert ω p q z Θ W T)
    (hp : ∀ t ∈ Ioo 0 T, 0 < p t) (hq : ∀ t ∈ Ioo 0 T, 0 < q t)
    (hΘ : 0 < Θ 0) (hW : 0 ≤ W 0) :
    (∀ t ∈ Icc 0 T, 0 < Θ t) ∧ (∀ t ∈ Ioc 0 T, 0 < W t) ∧ (∀ t ∈ Icc 0 T, 0 ≤ W t) := by
  have hΘpos : ∀ t ∈ Icc 0 T, 0 < Θ t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t₁, ht₁, hΘt₁⟩ := hcon
    set Z : Set ℝ := Icc 0 T ∩ Θ ⁻¹' (Iic 0)
    have hZclosed : IsClosed Z :=
      hs.cont_Θ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hZne : Z.Nonempty := ⟨t₁, ht₁, hΘt₁⟩
    have hZbdd : BddBelow Z := ⟨0, fun t ht ↦ ht.1.1⟩
    have ht₀ := hZclosed.csInf_mem hZne hZbdd
    obtain ⟨⟨h0t₀, ht₀T⟩, hΘt₀⟩ := ht₀
    have hΘt₀' : Θ (sInf Z) ≤ 0 := hΘt₀
    have hbefore : ∀ t ∈ Ico 0 (sInf Z), 0 < Θ t := by
      intro t ht
      by_contra hle
      push Not at hle
      have hmem : t ∈ Z := ⟨⟨ht.1, le_trans ht.2.le ht₀T⟩, hle⟩
      exact absurd (csInf_le hZbdd hmem) (not_le.mpr ht.2)
    have ht₀pos : 0 < sInf Z := by grind
    obtain ⟨_, hmono⟩ := pert_pos_aux ω p q z Θ W T (sInf Z) hs hp hq hW h0t₀ ht₀T hbefore
    have h := hmono (left_mem_Icc.mpr h0t₀) (right_mem_Icc.mpr h0t₀) ht₀pos
    linarith
  rcases le_or_gt 0 T with hT | hT
  · have hWpos := (pert_pos_aux ω p q z Θ W T T hs hp hq hW hT le_rfl
      (fun t ht ↦ hΘpos t (Ico_subset_Icc_self ht))).1
    refine ⟨hΘpos, hWpos, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact hW
    · exact (hWpos t ⟨h, ht.2⟩).le
  · refine ⟨hΘpos, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact absurd (lt_of_lt_of_le ht.1 ht.2) (not_lt.mpr hT.le)
    · exact absurd (le_trans ht.1 ht.2) (not_le.mpr hT)

/-- Sweep bounds on a window. The turn `z` is monotone with `|z| ≤ X`, the integral of
`gapRate (z t)` over the window lies between `2 arsinh X / Ωp` and `2 arsinh X / Ωm`, and the length
`T` lies between `2 X / Ωp` and `2 X / Ωm`. -/
theorem pert_sweep (ω p q z Θ W : ℝ → ℝ) (X Ωm Ωp μm μp νm νp T : ℝ)
    (h : GapWindowPert ω p q z Θ W X Ωm Ωp μm μp νm νp T) :
    MonotoneOn z (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, |z t| ≤ X) ∧
    2 * arsinh X / Ωp ≤ (∫ t in (0 : ℝ)..T, gapRate (z t)) ∧
    (∫ t in (0 : ℝ)..T, gapRate (z t)) ≤ 2 * arsinh X / Ωm ∧
    2 * X / Ωp ≤ T ∧ T ≤ 2 * X / Ωm := by
  have hs := h.solves
  have hT : (0 : ℝ) ≤ T := h.T_pos.le
  have hΩm := h.Ωm_pos
  have h0mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hTmem : T ∈ Icc 0 T := right_mem_Icc.mpr hT
  have hmid : T / 2 ∈ Ioo 0 T := ⟨by linarith [h.T_pos], by linarith [h.T_pos]⟩
  have hΩp : 0 < Ωp := lt_of_lt_of_le hΩm (le_trans (h.band _ hmid).1 (h.band _ hmid).2)
  have hgpos : ∀ x, 0 < gapRate x := by
    intro x
    unfold gapRate
    positivity
  have hgc : Continuous gapRate := by
    unfold gapRate
    exact continuous_const.div
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
      (fun x ↦ by positivity)
  have hlc : ContinuousOn (fun t ↦ gapRate (z t)) (Icc 0 T) := hgc.comp_continuousOn hs.cont_z
  have hli : IntervalIntegrable (fun t ↦ gapRate (z t)) MeasureTheory.volume 0 T :=
    hlc.intervalIntegrable_of_Icc hT
  have hω_pos : ∀ t ∈ Ioo 0 T, 0 < ω t := fun t ht ↦ lt_of_lt_of_le hΩm (h.band t ht).1
  have hg : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ arsinh (z s)) (gapRate (z t) * ω t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ arsinh (z s)) ((Real.sqrt (1 + z t ^ 2))⁻¹ * ω t) t :=
      (Real.hasDerivAt_arsinh (z t)).comp t (hs.dz t ht)
    exact h1.congr_deriv (by unfold gapRate; rw [one_div])
  have hac : ContinuousOn (fun s ↦ arsinh (z s)) (Icc 0 T) :=
    Real.continuous_arsinh.comp_continuousOn hs.cont_z
  have hnn : ∀ t ∈ Ioo 0 T, 0 ≤ gapRate (z t) * ω t :=
    fun t ht ↦ (mul_pos (hgpos _) (hω_pos t ht)).le
  have hii1 : IntervalIntegrable (fun t ↦ gapRate (z t) * ω t) MeasureTheory.volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hac hg hnn)
  have e1 : ∫ t in (0 : ℝ)..T, gapRate (z t) * ω t = 2 * arsinh X := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hac hg hii1, h.exit, h.entry,
      Real.arsinh_neg]
    ring
  have hzmono : MonotoneOn z (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hs.cont_z
    · rw [interior_Icc]
      intro t ht
      exact (hs.dz t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hs.dz t ht).deriv]
      exact (hω_pos t ht).le
  have hzX : ∀ t ∈ Icc 0 T, |z t| ≤ X := by
    intro t ht
    rw [abs_le]
    constructor
    · rw [← h.entry]
      exact hzmono h0mem ht ht.1
    · rw [← h.exit]
      exact hzmono ht hTmem ht.2
  have hlow : Ωm * ∫ t in (0 : ℝ)..T, gapRate (z t) ≤ 2 * arsinh X := by
    calc Ωm * ∫ t in (0 : ℝ)..T, gapRate (z t) = ∫ t in (0 : ℝ)..T, Ωm * gapRate (z t) :=
          (intervalIntegral.integral_const_mul Ωm _).symm
      _ ≤ ∫ t in (0 : ℝ)..T, gapRate (z t) * ω t :=
          intervalIntegral.integral_mono_on_of_le_Ioo hT (hli.const_mul Ωm) hii1 (fun t ht ↦ by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (h.band t ht).1 (hgpos _).le)
      _ = 2 * arsinh X := e1
  have hup : 2 * arsinh X ≤ Ωp * ∫ t in (0 : ℝ)..T, gapRate (z t) := by
    calc 2 * arsinh X = ∫ t in (0 : ℝ)..T, gapRate (z t) * ω t := e1.symm
      _ ≤ ∫ t in (0 : ℝ)..T, Ωp * gapRate (z t) :=
          intervalIntegral.integral_mono_on_of_le_Ioo hT hii1 (hli.const_mul Ωp) (fun t ht ↦ by
            rw [mul_comm Ωp]
            exact mul_le_mul_of_nonneg_left (h.band t ht).2 (hgpos _).le)
      _ = Ωp * ∫ t in (0 : ℝ)..T, gapRate (z t) := intervalIntegral.integral_const_mul Ωp _
  have hii2 : IntervalIntegrable ω MeasureTheory.volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hs.cont_z hs.dz (fun t ht ↦ (hω_pos t ht).le))
  have e2 : ∫ t in (0 : ℝ)..T, ω t = 2 * X := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hs.cont_z hs.dz
        hii2, h.exit, h.entry]
    ring
  have ecm : ∫ _t in (0 : ℝ)..T, Ωm = T * Ωm := by norm_num
  have ecp : ∫ _t in (0 : ℝ)..T, Ωp = T * Ωp := by norm_num
  have hTlow : T * Ωm ≤ 2 * X := by
    rw [← ecm, ← e2]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hT intervalIntegrable_const hii2
      (fun t ht ↦ (h.band t ht).1)
  have hTup : 2 * X ≤ T * Ωp := by
    rw [← ecp, ← e2]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hT hii2 intervalIntegrable_const
      (fun t ht ↦ (h.band t ht).2)
  refine ⟨hzmono, hzX, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hΩp]
    linarith
  · rw [le_div_iff₀ hΩm]
    linarith
  · rw [div_le_iff₀ hΩp]
    linarith
  · rw [le_div_iff₀ hΩm]
    linarith

/-- Where `Θ > 0`, the ratio `r = W / Θ` solves the Riccati equation `r' = q - p r^2`, and
`(log Θ)' = p r`. -/
theorem pert_riccati (ω p q z Θ W : ℝ → ℝ) (T : ℝ) (hs : SolvesGapPert ω p q z Θ W T)
    (hpos : ∀ t ∈ Icc 0 T, 0 < Θ t) :
    ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ W s / Θ s) (q t - p t * (W t / Θ t) ^ 2) t ∧
      HasDerivAt (fun s ↦ Real.log (Θ s)) (p t * (W t / Θ t)) t := by
  intro t ht
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hΘne : Θ t ≠ 0 := (hpos t htI).ne'
  have hW := hs.dW t ht
  have hΘ := hs.dΘ t ht
  constructor
  · have h := hW.div hΘ hΘne
    refine h.congr_deriv ?_
    field_simp
  · have h := hΘ.log hΘne
    exact h.congr_deriv (by field_simp)

/-- Pointwise sign step of `pert_trap`, with `ρ` in the role of the growing-mode slope and
`λ = 1 / ρ ≤ 1`. If the deviation `d = r - ρ` has `η < |d| < 1`, the scaled feeding `P = p ρ^2`
lies in `[1 - μm, 1 + μp]`, the torque `q` in `[1 - νm, 1 + νp]`, `|f| ≤ Ωp`, and the trap
condition holds for a rate `0 < lX ≤ λ`, then `d (q - p r^2 - f) ≤ 0`, so `|d|` cannot grow. -/
private theorem pert_trap_aux (r ρ lam lX p P q f d η μm μp νm νp Ωp : ℝ)
    (hρ : 0 < ρ) (hlam : lam = 1 / ρ) (hlX0 : 0 < lX) (hlXl : lX ≤ lam) (hlam1 : lam ≤ 1)
    (hd : d = r - ρ) (hPp : P = p * ρ ^ 2) (hPl : 1 - μm ≤ P) (hμm : μm < 1)
    (hql : 1 - νm ≤ q) (hqu : q ≤ 1 + νp) (hf : |f| ≤ Ωp)
    (hη0 : 0 < η)
    (htrap : Ωp + max (νp + μm) (νm + μp) < (1 - μm) * lX * η * (2 - η))
    (hPu : P ≤ 1 + μp) (hlo : η < |d|) (hhi : |d| < η + (1 - η)) :
    d * (q - p * r ^ 2 - f) ≤ 0 := by
  have hP0 : 0 ≤ P := by linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le hlX0 hlXl
  have hr : r = ρ + d := by linarith
  have hpr : p * r ^ 2 = P + P * (2 * lam * d + lam ^ 2 * d ^ 2) := by grind
  have hfm := (abs_le.1 hf)
  have hm1 := le_max_left (νp + μm) (νm + μp)
  have hm2 := le_max_right (νp + μm) (νm + μp)
  rcases lt_or_gt_of_ne (show d ≠ 0 from fun h0 ↦ by
    rw [h0, abs_zero] at hlo; linarith) with hneg | hpos
  · have hu : η < -d := by rwa [abs_of_neg hneg] at hlo
    have hu1 : -d < 1 := by rw [abs_of_neg hneg] at hhi; linarith
    have hb := trap_boundary_le lam lX (-d) hlX0 hlXl hlam1 (by linarith) (by linarith)
    have hu2 : η * (2 - η) ≤ (-d) * (2 - (-d)) := by
      have := mul_nonneg (sub_nonneg.2 hu.le) (show (0 : ℝ) ≤ 2 - (-d) - η by linarith)
      linarith
    have hηpos : 0 ≤ lX * (η * (2 - η)) := mul_nonneg hlX0.le (mul_nonneg hη0.le (by linarith))
    have h1 : (1 - μm) * lX * η * (2 - η) ≤ P * (2 * lam * (-d) - lam ^ 2 * (-d) ^ 2) := by
      have h2 : lX * (η * (2 - η)) ≤ lX * ((-d) * (2 - (-d))) :=
        mul_le_mul_of_nonneg_left hu2 hlX0.le
      have h3 : lX * ((-d) * (2 - (-d))) ≤ 2 * lam * (-d) - lam ^ 2 * (-d) ^ 2 := by linarith
      calc (1 - μm) * lX * η * (2 - η) = (1 - μm) * (lX * (η * (2 - η))) := by ring
        _ ≤ P * (lX * (η * (2 - η))) := mul_le_mul_of_nonneg_right hPl hηpos
        _ ≤ P * (2 * lam * (-d) - lam ^ 2 * (-d) ^ 2) := mul_le_mul_of_nonneg_left (h2.trans h3) hP0
    have hder : 0 ≤ q - p * r ^ 2 - f := by linarith
    have := mul_nonneg (neg_nonneg.2 hneg.le) hder
    linarith
  · have hu : η < d := by rwa [abs_of_pos hpos] at hlo
    have h1 : (1 - μm) * (2 * lX * η) ≤ P * (2 * lam * d + lam ^ 2 * d ^ 2) := by
      have h2 : 2 * lX * η ≤ 2 * lam * d + lam ^ 2 * d ^ 2 := by
        linarith [mul_le_mul hlXl hu.le hη0.le hlam0.le, sq_nonneg (lam * d)]
      calc (1 - μm) * (2 * lX * η) ≤
            P * (2 * lX * η) := mul_le_mul_of_nonneg_right hPl (by positivity)
        _ ≤ P * (2 * lam * d + lam ^ 2 * d ^ 2) := mul_le_mul_of_nonneg_left h2 hP0
    have h3 : (1 - μm) * lX * η * (2 - η) ≤ (1 - μm) * (2 * lX * η) := by
      have h0 : 0 ≤ (1 - μm) * lX * η :=
        mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - μm) hlX0.le) hη0.le
      calc (1 - μm) * lX * η * (2 - η) ≤ (1 - μm) * lX * η * 2 :=
            mul_le_mul_of_nonneg_left (by linarith) h0
        _ = (1 - μm) * (2 * lX * η) := by ring
    have hder : q - p * r ^ 2 - f ≤ 0 := by linarith
    have := mul_nonneg hpos.le (neg_nonneg.2 hder)
    linarith

/-- `pert_trap` with the window hypotheses passed one by one, and the sweep bound `|z| ≤ X` as a
hypothesis. -/
private theorem pert_trap_of (om p q z Θ W : ℝ → ℝ) (X Ωm Ωp μm μp νm νp T : ℝ)
    (hs : SolvesGapPert om p q z Θ W T) (hX : 0 < X) (hΩm : 0 < Ωm)
    (hband : ∀ t ∈ Ioo 0 T, Ωm ≤ om t ∧ om t ≤ Ωp)
    (hfeed : ∀ t ∈ Ioo 0 T, 1 - μm ≤ p t * (1 + z t ^ 2) ∧ p t * (1 + z t ^ 2) ≤ 1 + μp)
    (htorque : ∀ t ∈ Ioo 0 T, 1 - νm ≤ q t ∧ q t ≤ 1 + νp) (hμm1 : μm < 1)
    (hzX : ∀ t ∈ Icc 0 T, |z t| ≤ X)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (htrap : pertPush Ωp μm μp νm νp < (1 - μm) * gapRate X * η * (2 - η))
    (hpos : ∀ t ∈ Icc 0 T, 0 < Θ t) (t₀ : ℝ) (ht₀ : t₀ ∈ Ico 0 T)
    (hin : |W t₀ / Θ t₀ - eigenSlope (z t₀)| ≤ η) :
    ∀ t ∈ Icc t₀ T, |W t / Θ t - eigenSlope (z t)| ≤ η := by
  obtain ⟨-, -, hlXpos⟩ := gapRate_mem X X (le_of_eq (abs_of_pos hX))
  have hce : Continuous eigenSlope := by
    unfold eigenSlope
    exact Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  have hΘne : ∀ t ∈ Icc 0 T, Θ t ≠ 0 := fun t ht ↦ (hpos t ht).ne'
  have hsub : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc ht₀.1 le_rfl
  have hcont : ContinuousOn (fun t ↦ W t / Θ t - eigenSlope (z t)) (Icc t₀ T) :=
    ((hs.cont_W.div hs.cont_Θ hΘne).sub (hce.comp_continuousOn hs.cont_z)).mono hsub
  have hIoo : ∀ t ∈ Ioo t₀ T, t ∈ Ioo 0 T := fun t ht ↦ ⟨lt_of_le_of_lt ht₀.1 ht.1, ht.2⟩
  have hderiv : ∀ t ∈ Ioo t₀ T, HasDerivAt (fun t ↦ W t / Θ t - eigenSlope (z t))
      (q t - p t * (W t / Θ t) ^ 2 - z t * om t / eigenSlope (z t)) t := by
    intro t ht
    exact ((pert_riccati om p q z Θ W T hs hpos t (hIoo t ht)).1).sub
      (eigenSlope_deriv z (om t) t (hs.dz t (hIoo t ht))).1
  refine BoussinesqBlowup.Kit.abs_le_of_trap (x := fun t ↦ W t / Θ t - eigenSlope (z t))
    (x' := fun t ↦ q t - p t * (W t / Θ t) ^ 2 - z t * om t / eigenSlope (z t))
    (η := η) (ε := 1 - η) hη0.le (by linarith) hcont hderiv hin ?_
  intro t ht hlo hhi
  have ht' := hIoo t ht
  obtain ⟨hPl, hPu⟩ := hfeed t ht'
  obtain ⟨hql, hqu⟩ := htorque t ht'
  obtain ⟨hωl, hωu⟩ := hband t ht'
  obtain ⟨hll, hlu, -⟩ := gapRate_mem (z t) X (hzX t (Ioo_subset_Icc_self ht'))
  have hρ : 0 < eigenSlope (z t) := by unfold eigenSlope; positivity
  have hρ2 : eigenSlope (z t) ^ 2 = 1 + z t ^ 2 := by
    unfold eigenSlope; exact Real.sq_sqrt (by positivity)
  have hlam : gapRate (z t) = 1 / eigenSlope (z t) := by unfold gapRate eigenSlope; rfl
  have hf : |z t * om t / eigenSlope (z t)| ≤ Ωp := by
    refine (eigenSlope_deriv z (om t) t (hs.dz t ht')).2.trans ?_
    rw [abs_of_pos (lt_of_lt_of_le hΩm hωl)]
    exact hωu
  change (W t / Θ t - eigenSlope (z t)) *
      (q t - p t * (W t / Θ t) ^ 2 - z t * om t / eigenSlope (z t)) ≤ 0
  exact pert_trap_aux (W t / Θ t) (eigenSlope (z t)) (gapRate (z t)) (gapRate X) (p t)
    (p t * (1 + z t ^ 2)) (q t) (z t * om t / eigenSlope (z t)) (W t / Θ t - eigenSlope (z t))
    η μm μp νm νp Ωp hρ hlam hlXpos hll hlu rfl (by rw [hρ2]) hPl hμm1 hql hqu hf hη0
    htrap hPu hlo hhi

/-- The trap of Theorem 3.1 with perturbations. On a window, if
`pertPush < (1 - μm) η (2 - η) / sqrt(1 + X^2)` with `0 < η < 1` and `Θ > 0`, a ratio `W / Θ` within
`η` of `sqrt(1 + z^2)` at some time stays within `η` for the rest of the window. -/
theorem pert_trap (ω p q z Θ W : ℝ → ℝ) (X Ωm Ωp μm μp νm νp T : ℝ)
    (h : GapWindowPert ω p q z Θ W X Ωm Ωp μm μp νm νp T) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (htrap : pertPush Ωp μm μp νm νp < (1 - μm) * gapRate X * η * (2 - η))
    (hpos : ∀ t ∈ Icc 0 T, 0 < Θ t) (t₀ : ℝ) (ht₀ : t₀ ∈ Ico 0 T)
    (hin : |W t₀ / Θ t₀ - eigenSlope (z t₀)| ≤ η) :
    ∀ t ∈ Icc t₀ T, |W t / Θ t - eigenSlope (z t)| ≤ η :=
  pert_trap_of ω p q z Θ W X Ωm Ωp μm μp νm νp T h.solves h.X_pos h.Ωm_pos h.band h.feed
    h.torque h.μm_lt_one
    (pert_sweep ω p q z Θ W X Ωm Ωp μm μp νm νp T h).2.1 η hη0 hη1 htrap hpos t₀ ht₀ hin

/-- Consequences of the window hypotheses and the trap condition: the feeding and torque
coefficients are positive and `Ωp > 0`. -/
private theorem pert_capture_aux1 (om p q z : ℝ → ℝ) (X Ωm Ωp μm μp νm νp T : ℝ)
    (hX : 0 < X) (hT : 0 < T) (hΩm : 0 < Ωm)
    (hband : ∀ t ∈ Ioo 0 T, Ωm ≤ om t ∧ om t ≤ Ωp)
    (hfeed : ∀ t ∈ Ioo 0 T, 1 - μm ≤ p t * (1 + z t ^ 2) ∧ p t * (1 + z t ^ 2) ≤ 1 + μp)
    (htorque : ∀ t ∈ Ioo 0 T, 1 - νm ≤ q t ∧ q t ≤ 1 + νp) (hμm0 : 0 ≤ μm)
    (hμm1 : μm < 1) (hμp : 0 ≤ μp)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (htrap : pertPush Ωp μm μp νm νp < (1 - μm) * gapRate X * η * (2 - η)) :
    (∀ t ∈ Ioo 0 T, 0 < p t) ∧ (∀ t ∈ Ioo 0 T, 0 < q t) ∧ 0 < Ωp := by
  have hmid : T / 2 ∈ Ioo 0 T := ⟨by linarith [hT], by linarith [hT]⟩
  have hΩp : 0 < Ωp := lt_of_lt_of_le hΩm (le_trans (hband _ hmid).1 (hband _ hmid).2)
  obtain ⟨-, hlX1, hlXpos⟩ := gapRate_mem X X (le_of_eq (abs_of_pos hX))
  have hνm : νm < 1 := by
    have h1 : (1 - μm) * gapRate X * η * (2 - η) ≤ 1 := by
      have ha : (1 - μm) * gapRate X ≤ 1 := by nlinarith
      have hb : η * (2 - η) ≤ 1 := by nlinarith [sq_nonneg (1 - η)]
      have hb0 : 0 ≤ η * (2 - η) := mul_nonneg hη0.le (by linarith)
      calc (1 - μm) * gapRate X * η * (2 - η) = ((1 - μm) * gapRate X) * (η * (2 - η)) := by ring
        _ ≤ 1 * 1 := mul_le_mul ha hb hb0 (by norm_num)
        _ = 1 := by ring
    have h2 := le_max_right (νp + μm) (νm + μp)
    unfold pertPush at htrap
    linarith [hμp]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ lt_of_lt_of_le (by linarith) (htorque t ht).1, hΩp⟩
  have h1 := (hfeed t ht).1
  have h2 : 0 < p t * (1 + z t ^ 2) := lt_of_lt_of_le (by linarith [hμm1]) h1
  have h3 : p t = p t * (1 + z t ^ 2) / (1 + z t ^ 2) := by field_simp
  rw [h3]
  exact div_pos h2 (by positivity)

/-- Climb step of `pert_capture`, with `ρ > 0` in the role of the growing-mode slope. If
`0 ≤ r < ρ - η`, `0 < lX ≤ 1 / ρ`, the scaled feeding `p ρ^2` is at most `1 + μp` and the torque
`q` at least `1 - νm`, then `q - p r^2 ≥ 1 - νm - (1 + μp) (1 - lX η)^2`, the climb rate. -/
private theorem pert_capture_aux2 (r ρ lam lX p P q η μp νm : ℝ)
    (hρ : 0 < ρ) (hlam : lam = 1 / ρ) (hlX0 : 0 < lX) (hlXl : lX ≤ lam)
    (hPp : P = p * ρ ^ 2) (hPu : P ≤ 1 + μp) (hμp : 0 ≤ μp) (hql : 1 - νm ≤ q)
    (hη0 : 0 < η) (hη1 : η < 1) (hr0 : 0 ≤ r) (hr : r - ρ < -η) :
    1 - νm - (1 + μp) * (1 - lX * η) ^ 2 ≤ q - p * r ^ 2 := by
  have hlam0 : 0 < lam := lt_of_lt_of_le hlX0 hlXl
  have hlamρ : lam * ρ = 1 := by rw [hlam]; field_simp
  have hpr : p * r ^ 2 = P * (lam * r) ^ 2 := by grind
  have h1 : lam * r ≤ 1 - lX * η := by nlinarith
  have h0 : 0 ≤ lam * r := mul_nonneg hlam0.le hr0
  have h2 : (lam * r) ^ 2 ≤ (1 - lX * η) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : P * (lam * r) ^ 2 ≤ (1 + μp) * (1 - lX * η) ^ 2 := by
    rcases le_or_gt 0 P with _ | hP
    · exact mul_le_mul hPu h2 (sq_nonneg _) (by linarith)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hP.le (sq_nonneg _)) (by positivity)
  rw [hpr]
  linarith

/-- `pert_capture` with the window hypotheses passed one by one, and the sweep bound `|z| ≤ X` as a
hypothesis. -/
theorem pert_capture_of (om p q z Θ W : ℝ → ℝ) (X Ωm Ωp μm μp νm νp T : ℝ)
    (hs : SolvesGapPert om p q z Θ W T) (hX : 0 < X) (hT : 0 < T) (hΩm : 0 < Ωm)
    (hband : ∀ t ∈ Ioo 0 T, Ωm ≤ om t ∧ om t ≤ Ωp)
    (hfeed : ∀ t ∈ Ioo 0 T, 1 - μm ≤ p t * (1 + z t ^ 2) ∧ p t * (1 + z t ^ 2) ≤ 1 + μp)
    (htorque : ∀ t ∈ Ioo 0 T, 1 - νm ≤ q t ∧ q t ≤ 1 + νp) (hμm0 : 0 ≤ μm)
    (hμm1 : μm < 1) (hμp : 0 ≤ μp)
    (hzX : ∀ t ∈ Icc 0 T, |z t| ≤ X)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (htrap : pertPush Ωp μm μp νm νp < (1 - μm) * gapRate X * η * (2 - η))
    (hclimb : 0 < pertClimb X μp νm η)
    (hΘ0 : 0 < Θ 0) (hW0 : 0 ≤ W 0) (hbelow : W 0 / Θ 0 ≤ eigenSlope (z 0) + η) :
    (∀ t ∈ Icc 0 T, 0 < Θ t ∧ 0 ≤ W t) ∧
    (∀ t ∈ Icc 0 T, W t / Θ t ≤ eigenSlope (z t) + η) ∧
    (∀ t ∈ Icc 0 T, eigenSlope X / pertClimb X μp νm η ≤ t →
      |W t / Θ t - eigenSlope (z t)| ≤ η) := by
  obtain ⟨hp, hq, _⟩ := pert_capture_aux1 om p q z X Ωm Ωp μm μp νm νp T hX hT hΩm
      hband hfeed htorque
    hμm0 hμm1 hμp η hη0 hη1 htrap
  obtain ⟨hΘpos, -, hWnn⟩ := pert_pos om p q z Θ W T hs hp hq hΘ0 hW0
  obtain ⟨-, _, hlXpos⟩ := gapRate_mem X X (le_of_eq (abs_of_pos hX))
  have hce : Continuous eigenSlope := by
    unfold eigenSlope
    exact Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  have hΘne : ∀ t ∈ Icc 0 T, Θ t ≠ 0 := fun t ht ↦ (hΘpos t ht).ne'
  have hrcont : ContinuousOn (fun t ↦ W t / Θ t) (Icc 0 T) := hs.cont_W.div hs.cont_Θ hΘne
  have hcont : ContinuousOn (fun t ↦ W t / Θ t - eigenSlope (z t)) (Icc 0 T) :=
    hrcont.sub (hce.comp_continuousOn hs.cont_z)
  have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun t ↦ W t / Θ t - eigenSlope (z t))
      (q t - p t * (W t / Θ t) ^ 2 - z t * om t / eigenSlope (z t)) t := fun t ht ↦
    ((pert_riccati om p q z Θ W T hs hΘpos t ht).1).sub (eigenSlope_deriv z (om t) t (hs.dz t ht)).1
  have hpt : ∀ t ∈ Ioo 0 T, 0 < eigenSlope (z t) ∧ eigenSlope (z t) ^ 2 = 1 + z t ^ 2 ∧
      gapRate (z t) = 1 / eigenSlope (z t) ∧ gapRate X ≤ gapRate (z t) ∧ gapRate (z t) ≤ 1 ∧
      |z t * om t / eigenSlope (z t)| ≤ Ωp := by
    intro t ht
    obtain ⟨hll, hlu, -⟩ := gapRate_mem (z t) X (hzX t (Ioo_subset_Icc_self ht))
    refine ⟨by unfold eigenSlope; positivity,
        by unfold eigenSlope; exact Real.sq_sqrt (by positivity),
      by unfold gapRate eigenSlope; rfl, hll, hlu, ?_⟩
    refine (eigenSlope_deriv z (om t) t (hs.dz t ht)).2.trans ?_
    rw [abs_of_pos (lt_of_lt_of_le hΩm (hband t ht).1)]
    exact (hband t ht).2
  have hupper : ∀ t ∈ Icc 0 T, W t / Θ t - eigenSlope (z t) - η ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux
      (P := fun t ↦ W t / Θ t - eigenSlope (z t) - η)
      (P' := fun t ↦ q t - p t * (W t / Θ t) ^ 2 - z t * om t / eigenSlope (z t))
      (ε := 1 - η) (by linarith) (hcont.sub continuousOn_const)
      (by show W 0 / Θ 0 - eigenSlope (z 0) - η ≤ 0; linarith) ?_
    intro t ht hlo hhi
    refine ⟨(hderiv t ht).sub_const η, ?_⟩
    obtain ⟨hρ, hρ2, hlam, hll, hlu, hf⟩ := hpt t ht
    obtain ⟨hPl, hPu⟩ := hfeed t ht
    obtain ⟨hql, hqu⟩ := htorque t ht
    have hdpos : 0 < W t / Θ t - eigenSlope (z t) := by linarith
    have habs : |W t / Θ t - eigenSlope (z t)| = W t / Θ t - eigenSlope (z t) := abs_of_pos hdpos
    have key := pert_trap_aux (W t / Θ t) (eigenSlope (z t)) (gapRate (z t)) (gapRate X) (p t)
      (p t * (1 + z t ^ 2)) (q t) (z t * om t / eigenSlope (z t)) (W t / Θ t - eigenSlope (z t))
      η μm μp νm νp Ωp hρ hlam hlXpos hll hlu rfl (by rw [hρ2]) hPl hμm1 hql hqu hf hη0
      htrap hPu (by rw [habs]; linarith) (by rw [habs]; linarith)
    by_contra hc
    push Not at hc
    have := mul_pos hdpos hc
    linarith
  refine ⟨fun t ht ↦ ⟨hΘpos t ht, hWnn t ht⟩, fun t ht ↦ by linarith [hupper t ht], ?_⟩
  set c := pertClimb X μp νm η with hc
  set tstar := eigenSlope X / c with htstar
  have hρX : 0 < eigenSlope X := by unfold eigenSlope; positivity
  have htstar0 : 0 < tstar := div_pos hρX hclimb
  intro t ht hst
  have htsT : tstar ≤ T := hst.trans ht.2
  have hex : ∃ t₁ ∈ Icc 0 tstar, -η ≤ W t₁ / Θ t₁ - eigenSlope (z t₁) := by
    by_contra hno
    push Not at hno
    have hdr : ∀ s ∈ Ioo 0 tstar, HasDerivAt (fun s ↦ W s / Θ s - c * s)
        (q s - p s * (W s / Θ s) ^ 2 - c * 1) s := by
      intro s hs'
      have hs0 : s ∈ Ioo 0 T := ⟨hs'.1, lt_of_lt_of_le hs'.2 htsT⟩
      exact ((pert_riccati om p q z Θ W T hs hΘpos s hs0).1).sub ((hasDerivAt_id' s).const_mul c)
    have hmono : MonotoneOn (fun s ↦ W s / Θ s - c * s) (Icc 0 tstar) := by
      apply monotoneOn_of_deriv_nonneg (f := fun s ↦ W s / Θ s - c * s) (convex_Icc 0 tstar)
      · exact (hrcont.mono (Icc_subset_Icc le_rfl htsT)).sub
            (continuousOn_const.mul continuousOn_id)
      · rw [interior_Icc]
        intro s hs'
        exact (hdr s hs').differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs'
        have hs0 : s ∈ Ioo 0 T := ⟨hs'.1, lt_of_lt_of_le hs'.2 htsT⟩
        rw [(hdr s hs').deriv]
        obtain ⟨hρ, hρ2, hlam, hll, _, -⟩ := hpt s hs0
        have hkey := pert_capture_aux2 (W s / Θ s) (eigenSlope (z s)) (gapRate (z s))
            (gapRate X) (p s)
          (p s * (1 + z s ^ 2)) (q s) η μp νm hρ hlam hlXpos hll (by rw [hρ2]) (hfeed s hs0).2
          hμp (htorque s hs0).1 hη0 hη1
          (div_nonneg (hWnn s (Ioo_subset_Icc_self hs0)) (hΘpos s (Ioo_subset_Icc_self hs0)).le)
          (hno s (Ioo_subset_Icc_self hs'))
        have hcdef : c = 1 - νm - (1 + μp) * (1 - gapRate X * η) ^ 2 := by rw [hc]; rfl
        linarith
    have h0m : (0 : ℝ) ∈ Icc 0 tstar := left_mem_Icc.2 htstar0.le
    have hsm : tstar ∈ Icc 0 tstar := right_mem_Icc.2 htstar0.le
    have hm := hmono h0m hsm htstar0.le
    simp only [mul_zero, sub_zero] at hm
    have hr0 : 0 ≤ W 0 / Θ 0 := div_nonneg hW0 hΘ0.le
    have hct : c * tstar = eigenSlope X := by rw [htstar]; field_simp
    have hρle : eigenSlope (z tstar) ≤ eigenSlope X := by
      unfold eigenSlope
      apply Real.sqrt_le_sqrt
      have := hzX tstar ⟨htstar0.le, htsT⟩
      nlinarith [abs_nonneg (z tstar), sq_abs (z tstar)]
    have := hno tstar hsm
    linarith
  obtain ⟨t₁, ht₁, hδ₁⟩ := hex
  have ht₁T : t₁ ≤ T := ht₁.2.trans htsT
  have habs₁ : |W t₁ / Θ t₁ - eigenSlope (z t₁)| ≤ η :=
    abs_le.2 ⟨hδ₁, by linarith [hupper t₁ ⟨ht₁.1, ht₁T⟩]⟩
  rcases eq_or_lt_of_le ht₁T with heq | hlt
  · have : t = t₁ := le_antisymm (heq ▸ ht.2) (ht₁.2.trans hst)
    rw [this]; exact habs₁
  · exact pert_trap_of om p q z Θ W X Ωm Ωp μm μp νm νp T hs hX hΩm hband hfeed htorque
        hμm1 hzX η hη0 hη1
      htrap hΘpos t₁ ⟨ht₁.1, hlt⟩ habs₁ t ⟨ht₁.2.trans hst, ht.2⟩

/-- Capture on a window. Under the trap condition, a positive climb rate and a start with
`Θ(0) > 0`, `W(0) ≥ 0` and `W(0) / Θ(0)` at most `η` above the mode, `Θ` stays positive and `W`
nonnegative, the ratio stays at most `η` above the mode, and from the time
`sqrt(1 + X^2) / pertClimb` on it is within `η` of the mode. -/
theorem pert_capture (ω p q z Θ W : ℝ → ℝ) (X Ωm Ωp μm μp νm νp T : ℝ)
    (h : GapWindowPert ω p q z Θ W X Ωm Ωp μm μp νm νp T) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (htrap : pertPush Ωp μm μp νm νp < (1 - μm) * gapRate X * η * (2 - η))
    (hclimb : 0 < pertClimb X μp νm η)
    (hΘ0 : 0 < Θ 0) (hW0 : 0 ≤ W 0) (hbelow : W 0 / Θ 0 ≤ eigenSlope (z 0) + η) :
    (∀ t ∈ Icc 0 T, 0 < Θ t ∧ 0 ≤ W t) ∧
    (∀ t ∈ Icc 0 T, W t / Θ t ≤ eigenSlope (z t) + η) ∧
    (∀ t ∈ Icc 0 T, eigenSlope X / pertClimb X μp νm η ≤ t → |W t / Θ t - eigenSlope (z t)| ≤ η) :=
  pert_capture_of ω p q z Θ W X Ωm Ωp μm μp νm νp T h.solves h.X_pos h.T_pos h.Ωm_pos h.band
    h.feed h.torque
    h.μm_nonneg h.μm_lt_one h.μp_nonneg (pert_sweep ω p q z Θ W X Ωm Ωp μm μp νm νp T h).2.1 η hη0
      hη1 htrap hclimb
    hΘ0 hW0 hbelow

/-- Identities for the rate and the slope: `0 < gapRate z ≤ 1`, `gapRate z eigenSlope z = 1`,
`gapRate z ^ 2 (1 + z^2) = 1` and `eigenSlope z ≥ 1`. -/
private theorem gapRate_eigenSlope_bounds (z : ℝ) :
    0 < gapRate z ∧ gapRate z ≤ 1 ∧ gapRate z * eigenSlope z = 1 ∧
      gapRate z ^ 2 * (1 + z ^ 2) = 1 ∧ 1 ≤ eigenSlope z := by
  have hpos : 0 < Real.sqrt (1 + z ^ 2) := by positivity
  have hone : (1 : ℝ) ≤ Real.sqrt (1 + z ^ 2) := by cas
  have hsq : Real.sqrt (1 + z ^ 2) ^ 2 = 1 + z ^ 2 := Real.sq_sqrt (by positivity)
  unfold gapRate eigenSlope
  refine ⟨by positivity, ?_, ?_, ?_, hone⟩
  · rw [div_le_one hpos]; exact hone
  · field_simp
  · rw [div_pow, hsq]; field_simp

/-- If the scaled feeding lies in `[1 - μm, 1 + μp]` and `r` is within `η ≤ 1` of the slope
`sqrt(1 + z^2)`, then the growth rate `p r` of `log Θ` lies between `(1 - μm) (1 - η)` and
`(1 + μp) (1 + η)` times `gapRate z`. -/
private theorem growth_rate_bounds_of_abs_sub_eigenSlope_le (p r z μm μp η : ℝ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hμm : μm ≤ 1) (hfeed : 1 - μm ≤ p * (1 + z ^ 2) ∧ p * (1 + z ^ 2) ≤ 1 + μp)
    (hδ : |r - eigenSlope z| ≤ η) :
    (1 - μm) * (1 - η) * gapRate z ≤ p * r ∧ p * r ≤ (1 + μp) * (1 + η) * gapRate z := by
  obtain ⟨hl0, hl1, hlρ, hl2, hρ1⟩ := gapRate_eigenSlope_bounds z
  obtain ⟨hδ1, hδ2⟩ := abs_le.mp hδ
  set lam := gapRate z
  set ρ := eigenSlope z
  set P := p * (1 + z ^ 2)
  have hp : p = P * lam ^ 2 := by nlinarith
  have hll : lam ^ 2 ≤ lam := by nlinarith
  have hsq : lam ^ 2 * ρ = lam := by rw [sq, mul_assoc, hlρ, mul_one]
  have hr1 : lam * (1 - η) ≤ lam ^ 2 * r := by nlinarith
  have hr2 : lam ^ 2 * r ≤ lam * (1 + η) := by nlinarith
  have hP0 : 0 ≤ P := by linarith [hfeed.1]
  constructor
  · calc (1 - μm) * (1 - η) * lam = (1 - μm) * (lam * (1 - η)) := by ring
      _ ≤ P * (lam ^ 2 * r) :=
        mul_le_mul hfeed.1 hr1 (by nlinarith) hP0
      _ = p * r := by rw [hp]; ring
  · calc p * r = P * (lam ^ 2 * r) := by rw [hp]; ring
      _ ≤ (1 + μp) * (lam * (1 + η)) :=
        mul_le_mul hfeed.2 hr2 (by nlinarith) (by linarith)
      _ = (1 + μp) * (1 + η) * lam := by ring

/-- The running integral `t ↦ ∫_0^t gapRate (z s)` is continuous on `[0, T]` and has derivative
`gapRate (z t)` inside. -/
private theorem continuousOn_hasDerivAt_integral_gapRate (z : ℝ → ℝ) (T : ℝ)
    (hz : ContinuousOn z (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, gapRate (z s)) (Icc 0 T) ∧
    ∀ t ∈ Ioo 0 T, HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, gapRate (z s)) (gapRate (z t)) t := by
  have hgc : Continuous gapRate := by
    unfold gapRate
    exact continuous_const.div
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
      (fun x ↦ by positivity)
  have hlc : ContinuousOn (fun t ↦ gapRate (z t)) (Icc 0 T) := hgc.comp_continuousOn hz
  rcases le_or_gt 0 T with hT | hT
  · constructor
    · have h := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
        (f := fun t ↦ gapRate (z t)) (a := 0) (b := T)
        (by rw [uIcc_of_le hT]; exact hlc.integrableOn_Icc)
      rwa [uIcc_of_le hT] at h
    · intro t ht
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
      · exact (hlc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
      · exact (hlc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
      · exact hlc.continuousAt (Icc_mem_nhds ht.1 ht.2)
  · constructor
    · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.mpr hT)
    · intro t ht; exact absurd (ht.1.trans ht.2) (not_lt.mpr hT.le)

/-- Monotonicity of `α log Θ + β ∫_0^t gapRate (z s)` from `a` to `T`, under the sign condition that
its derivative `α p W / Θ + β gapRate z` is nonnegative on `(a, T)`. -/
private theorem mul_log_add_mul_integral_gapRate_le (ω p q z Θ W : ℝ → ℝ) (T a α β : ℝ)
    (hs : SolvesGapPert ω p q z Θ W T)
    (ha : 0 ≤ a) (haT : a ≤ T) (hpos : ∀ t ∈ Icc 0 T, 0 < Θ t)
    (hsign : ∀ t ∈ Ioo a T, 0 ≤ α * (p t * (W t / Θ t)) + β * gapRate (z t)) :
    α * Real.log (Θ a) + β * (∫ s in (0 : ℝ)..a, gapRate (z s)) ≤
      α * Real.log (Θ T) + β * (∫ s in (0 : ℝ)..T, gapRate (z s)) := by
  obtain ⟨hΛc, hΛd⟩ := continuousOn_hasDerivAt_integral_gapRate z T hs.cont_z
  set f : ℝ → ℝ := fun t ↦ α * Real.log (Θ t) + β * (∫ s in (0 : ℝ)..t, gapRate (z s))
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha
  have hcont : ContinuousOn f (Icc a T) := by
    refine ((continuousOn_const.mul ((hs.cont_Θ.mono hsub).log fun t ht ↦
        (hpos t (hsub ht)).ne')).add
      (continuousOn_const.mul (hΛc.mono hsub)))
  have hder : ∀ t ∈ Ioo a T, HasDerivAt f (α * (p t * (W t / Θ t)) + β * gapRate (z t)) t := by
    intro t ht
    have ht' : t ∈ Ioo 0 T := ⟨ha.trans_lt ht.1, ht.2⟩
    exact ((pert_riccati ω p q z Θ W T hs hpos t ht').2.const_mul α).add ((hΛd t ht').const_mul β)
  have hmono : MonotoneOn f (Icc a T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a T) hcont ?_ ?_
    · rw [interior_Icc]; exact fun t ht ↦ (hder t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hder t ht).deriv]; exact hsign t ht
  exact hmono (left_mem_Icc.mpr haT) (right_mem_Icc.mpr haT) haT

/-- A solution of the perturbed gap system on `[0, T]` restricts to one on `[0, T']` for
`T' ≤ T`. -/
private theorem lemma31prime_pert_aux_restrict (ω p q z Θ W : ℝ → ℝ) (T T' : ℝ)
    (hs : SolvesGapPert ω p q z Θ W T) (hT' : T' ≤ T) : SolvesGapPert ω p q z Θ W T' where
  cont_z := hs.cont_z.mono (Icc_subset_Icc_right hT')
  cont_Θ := hs.cont_Θ.mono (Icc_subset_Icc_right hT')
  cont_W := hs.cont_W.mono (Icc_subset_Icc_right hT')
  dz := fun t ht ↦ hs.dz t ⟨ht.1, ht.2.trans_le hT'⟩
  dΘ := fun t ht ↦ hs.dΘ t ⟨ht.1, ht.2.trans_le hT'⟩
  dW := fun t ht ↦ hs.dW t ⟨ht.1, ht.2.trans_le hT'⟩

/-- The integral of `gapRate (z s)` over `[0, a]` is at most `a`, since the rate is at most one. -/
private theorem lemma31prime_pert_aux_Lambda_le (z : ℝ → ℝ) (T a : ℝ)
    (hz : ContinuousOn z (Icc 0 T))
    (ha : 0 ≤ a) (haT : a ≤ T) : (∫ s in (0 : ℝ)..a, gapRate (z s)) ≤ a := by
  have hgc : Continuous gapRate := by
    unfold gapRate
    exact continuous_const.div
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
      (fun x ↦ by positivity)
  have hlc : ContinuousOn (fun t ↦ gapRate (z t)) (Icc 0 a) :=
    (hgc.comp_continuousOn hz).mono (Icc_subset_Icc_right haT)
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ha
    (hlc.intervalIntegrable_of_Icc ha) (intervalIntegrable_const (c := (1 : ℝ)))
    (fun t _ ↦ (gapRate_eigenSlope_bounds (z t)).2.1)
  simpa using h

/-- Theorem 3.1 in the perturbed form the tower uses. On a window with the trap condition, a
positive climb rate, a window longer than the capture time `t* = sqrt(1 + X^2) / pertClimb`, and a
start at most `η` above the mode: `Θ` stays positive and `W` nonnegative, `|z| ≤ X`, the ratio
`W / Θ` is within `η` of the mode from `t*` on and at the exit, the growth satisfies
`log(Θ(T) / Θ(0)) ≥ (1 - μm) (1 - η) (∫_0^T gapRate z - t*)`, and the sweep bounds of `pert_sweep`
hold. -/
theorem gapWindowPert_capture_growth (ω p q z Θ W : ℝ → ℝ) (X Ωm Ωp μm μp νm νp T : ℝ)
    (h : GapWindowPert ω p q z Θ W X Ωm Ωp μm μp νm νp T) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (htrap : pertPush Ωp μm μp νm νp < (1 - μm) * gapRate X * η * (2 - η))
    (hclimb : 0 < pertClimb X μp νm η)
    (hT : eigenSlope X / pertClimb X μp νm η < T)
    (hΘ0 : 0 < Θ 0) (hW0 : 0 ≤ W 0) (hbelow : W 0 / Θ 0 ≤ eigenSlope (z 0) + η) :
    (∀ t ∈ Icc 0 T, 0 < Θ t ∧ 0 ≤ W t) ∧
    (∀ t ∈ Icc 0 T, |z t| ≤ X) ∧
    (∀ t ∈ Icc 0 T, eigenSlope X / pertClimb X μp νm η ≤ t → |W t / Θ t - eigenSlope (z t)| ≤ η) ∧
    |W T / Θ T - eigenSlope X| ≤ η ∧
    (1 - μm) * (1 - η) * ((∫ t in (0 : ℝ)..T, gapRate (z t)) - eigenSlope X / pertClimb X μp νm η) ≤
      Real.log (Θ T / Θ 0) ∧
    2 * arsinh X / Ωp ≤ (∫ t in (0 : ℝ)..T, gapRate (z t)) ∧
    (∫ t in (0 : ℝ)..T, gapRate (z t)) ≤ 2 * arsinh X / Ωm ∧
    2 * X / Ωp ≤ T ∧ T ≤ 2 * X / Ωm := by
  have hs := h.solves
  have hTpos := h.T_pos
  set tstar := eigenSlope X / pertClimb X μp νm η
  have hρX : 0 < eigenSlope X := by unfold eigenSlope; positivity
  have htstar0 : 0 < tstar := div_pos hρX hclimb
  obtain ⟨hposW, _, hcap⟩ :=
    pert_capture ω p q z Θ W X Ωm Ωp μm μp νm νp T h η hη0 hη1 htrap hclimb hΘ0 hW0 hbelow
  have hΘpos : ∀ t ∈ Icc 0 T, 0 < Θ t := fun t ht ↦ (hposW t ht).1
  obtain ⟨_, hzX, hbr1, hbr2, hT1, hT2⟩ := pert_sweep ω p q z Θ W X Ωm Ωp μm μp νm νp T h
  have hTI : T ∈ Icc 0 T := right_mem_Icc.mpr hTpos.le
  have hp : ∀ t ∈ Ioo 0 T, 0 < p t := by
    intro t ht
    have h1 := (h.feed t ht).1
    have h2 : 0 < 1 + z t ^ 2 := by positivity
    rcases lt_or_ge 0 (p t) with hpt | hpt
    · exact hpt
    · exfalso; nlinarith [h.μm_lt_one, mul_nonpos_of_nonpos_of_nonneg hpt h2.le]
  refine ⟨hposW, hzX, hcap, ?_, ?_, hbr1, hbr2, hT1, hT2⟩
  · have := hcap T hTI hT.le; rwa [h.exit] at this
  · have hs' := lemma31prime_pert_aux_restrict ω p q z Θ W T tstar hs hT.le
    have hg1 := mul_log_add_mul_integral_gapRate_le ω p q z Θ W tstar 0 1 0 hs' le_rfl htstar0.le
      (fun t ht ↦ hΘpos t ⟨ht.1, ht.2.trans hT.le⟩)
      (fun t ht ↦ by
        have ht' : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hT⟩
        have hr : 0 ≤ W t / Θ t :=
          div_nonneg (hposW t (Ioo_subset_Icc_self ht')).2 (hΘpos t (Ioo_subset_Icc_self ht')).le
        nlinarith [hp t ht'])
    have hg2 := mul_log_add_mul_integral_gapRate_le ω p q z Θ W T tstar 1 (-((1 - μm) * (1 - η))) hs
        htstar0.le hT.le
      hΘpos
      (fun t ht ↦ by
        have ht' : t ∈ Ioo 0 T := ⟨htstar0.trans ht.1, ht.2⟩
        have := (growth_rate_bounds_of_abs_sub_eigenSlope_le (p t) (W t / Θ t) (z t) μm μp η hη0.le
            hη1.le h.μm_lt_one.le
          (h.feed t ht') (hcap t (Ioo_subset_Icc_self ht') ht.1.le)).1
        linarith)
    rw [intervalIntegral.integral_same] at hg1
    have hΛ := lemma31prime_pert_aux_Lambda_le z T tstar hs.cont_z htstar0.le hT.le
    have hc₁ : 0 ≤ (1 - μm) * (1 - η) := mul_nonneg (by linarith [h.μm_lt_one]) (by linarith)
    rw [Real.log_div (hΘpos T hTI).ne' hΘ0.ne']
    nlinarith [mul_le_mul_of_nonneg_left hΛ hc₁]

/-- For `Ωp ≤ 1/1000`, `0 ≤ μm ≤ 1/1000`, `μp ≤ 3/200`, `νm ≤ 1/125` and `νp ≤ 1/1000`, the trap
condition holds at `X = 1`, `η = 1/50`, and the climb rate there is at least `1/250`. -/
theorem pert_constants (Ωp μm μp νm νp : ℝ) (hΩ : Ωp ≤ 1 / 1000)
    (hμm0 : 0 ≤ μm) (hμm : μm ≤ 1 / 1000) (hμp : μp ≤ 3 / 200)
    (hνm : νm ≤ 1 / 125) (hνp : νp ≤ 1 / 1000) :
    pertPush Ωp μm μp νm νp < (1 - μm) * gapRate 1 * (1 / 50) * (2 - 1 / 50) ∧
    1 / 250 ≤ pertClimb 1 μp νm (1 / 50) := by
  have hg : gapRate 1 = 1 / Real.sqrt 2 := by unfold gapRate; norm_num
  have hgl : 0.7071 ≤ gapRate 1 := by cega
  have hgu : gapRate 1 ≤ 0.70711 := by cega
  constructor
  · unfold pertPush
    have hm : max (νp + μm) (νm + μp) ≤ 23 / 1000 := max_le (by linarith) (by linarith)
    nlinarith
  · unfold pertClimb
    nlinarith [sq_nonneg (1 - gapRate 1 * (1/50))]

end BoussinesqBlowup.Fan
