/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Normalization.Continuation
public import PDE.Analysis.Calculus.NonvanishingInterval
public import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.ScaleUniqueness
import BoussinesqBlowup.Boundary.WellPosedness.Existence
import PDE.FDeriv.PartialDeriv.ClosedHalfSpace

/-!
# The normalized rescaled solution from local well-posedness near the wall

## Motivation

Theorem 5 of Part I is about solutions of the rescaled system (6.13) with the normalization
(6.69), started from rescaled data at a small scale `C₀`. Does such a solution exist, and on
which interval of rescaled times? This module builds it from the local well-posedness near the
wall and gives its continuation criterion (step 1 of the Euler outline, the normalized dynamic
rescaling equations; question `bb-steps`).

## The idea

For rescaled data `(ω₀, θ₀)` of the local theory (`IsWallData`) supported in the half-disk of
radius `S₀` and an initial scale `C₀ > 0` with `C₀ S₀ < 1/16`, the physical data
`ω(y) = ω₀(y / C₀)`, `θ(y) = C₀ θ₀(y / C₀)` (`wallPhysicalData`) are data of the local theory
supported in the radius `C₀ S₀`. `WallWellPosedness` gives a solution `P` of the physical
system with a particle field; its slices form smooth families of orders two and three, and the
interval of nonvanishing of `ω_x(0, max t 0)` (`PDE.Analysis.exists_nonvanishing_timeInterval`)
is the interval `J` of the normalized rescaling. Its rescaled times `σ ≥ 0` form the life span
`[0, T)` with `T = sup τ(J)`, and the normalized rescaled solution solves the rescaled system
(6.13) with the normalization (6.69) on `[0, T)`, starts from `(ω₀, θ₀)` at the scale `C₀`, and
keeps its traces.

## Main results

* `wallPhysicalData`: the physical data of rescaled data at the initial scale `C₀`
  (definition). `wallPhysicalSwirl`: the physical angular momentum of a rescaled square root of
  `θ₀` (definition), with `sq_wallPhysicalSwirl`: its square is the physical temperature.
* `IsWallData.wallPhysicalData`, `IsAdmissibleData.isWallData`: the physical data are data of
  the local theory, and admissible data of Theorem 5 are data of the local theory (**all** data
  and scales `C₀ > 0`).
* `exists_wallNormalizationSetting`: the physical solution and its normalization setting, for
  **all** data of the local theory of order `k ≥ 2` with `∂ₓω₀(0) ≠ 0` and all scales with
  `C₀ S₀ < 1/16`, under the hypothesis `WallWellPosedness` (a construction).
* `exists_isRescaledSolutionOn`: the normalized rescaled solution on its life span `[0, T)`,
  with the scale laws, the initial data, the constant traces and dilation rate, and the
  continuation criterion (the same scope).
* `IsWallNormalizationSetting.eqOn_ofRates`: on an interval `[0, q]` of rescaled times the
  normalized rescaling is `DynamicRescalingData.ofRates C₀ cl cω` for continuous rates that
  agree with its rates there (**all** settings).
* `lifeSpan_iSup_ofReal`: the nonnegative part of an open interval around `0` is a life span
  (**all** open order-connected sets of reals that contain `0`).

## Relations

The setting and the rescaled equations are `IsWallNormalizationSetting` and
`IsWallNormalizationSetting.isRescaledSolutionOn` (`Rescaling.lean`). The constant traces are
`IsWallNormalizationSetting.traces_eq` and `IsWallNormalizationSetting.spatialRate_eq`
(`Traces.lean`), and the continuation clause is `IsWallNormalizationSetting.not_forall_bounded`
(`Continuation.lean`). The smooth families of the slices are from `OriginJets.lean`. The
hypothesis `WallWellPosedness` is proved by `wallWellPosedness` (`LocalTheory/WellPosedness.lean`).

`Stability/Closing.lean` applies `exists_isRescaledSolutionOn` with `wallWellPosedness` to
admissible data near the truncated profile. `Blowup/FiniteTime.lean` uses `wallPhysicalData` and
`wallPhysicalSwirl` for the data of the cylinder, and `Blowup/Physical.lean` uses
`IsWallNormalizationSetting.eqOn_ofRates`. The Boussinesq counterpart is
`exists_admissibleHistory`.

## What stays open

The life span `T` of the rescaled solution is not shown to be infinite here: this is the
closing of the bootstrap. The condition `∂ₓω₀(0) ≠ 0` on the data is a hypothesis.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_const_mul_comp_smul partialDeriv_eq_of_eqOn_halfSpace)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Common PDE.Analysis
open Boussinesq.HalfPlane (lifeSpan)
open scoped Topology NNReal ENNReal

set_option linter.missingDocs true

/-- The physical data `ω(y) = ω₀(y / C₀)`, `θ(y) = C₀ θ₀(y / C₀)` of rescaled data `(ω₀, θ₀)` at the
initial scale `C₀`: the rescaling with `C_l(0) = C₀`, `C_ω(0) = 1`, `C_θ(0) = 1 / C₀` takes them to
`(ω₀, θ₀)`. -/
def wallPhysicalData (C₀ : ℝ) (ω₀ θ₀ : ℝ^2 → ℝ) : (ℝ^2 → ℝ) × (ℝ^2 → ℝ) :=
  (fun y ↦ ω₀ (C₀⁻¹ • y), fun y ↦ C₀ * θ₀ (C₀⁻¹ • y))

/-- **The physical data are data of the local theory**, supported in the radius `C₀ S₀`. -/
theorem IsWallData.wallPhysicalData {k : ℕ} {α : ℝ≥0} {S₀ C₀ : ℝ} {ω₀ θ₀ : ℝ^2 → ℝ}
    (hd : IsWallData k α S₀ ω₀ θ₀) (hC₀ : 0 < C₀) :
    IsWallData k α (C₀ * S₀) (wallPhysicalData C₀ ω₀ θ₀).1 (wallPhysicalData C₀ ω₀ θ₀).2 := by
  have hC : 0 < C₀⁻¹ := inv_pos.2 hC₀
  have hσ (y : ℝ^2) : C₀⁻¹ • coordinateReflection (0 : Fin 2) y =
      coordinateReflection (0 : Fin 2) (C₀⁻¹ • y) :=
    ((coordinateReflectionLinearIsometryEquiv (0 : Fin 2)).map_smul C₀⁻¹ y).symm
  have hy1 {y : ℝ^2} (hy : 0 ≤ y 1) : 0 ≤ (C₀⁻¹ • y) 1 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hC.le hy
  refine
    { vorticity_holder := by
        change IsHolderClass k α (fun y ↦ ω₀ (C₀⁻¹ • y))
        simpa using hd.vorticity_holder.const_mul_comp_smul 1 hC
      temperature_holder := hd.temperature_holder.const_mul_comp_smul C₀ hC
      support := fun y hy hρ ↦ ?_
      vorticity_odd := fun y hy ↦ ?_
      temperature_even := fun y hy ↦ ?_ }
  · have hn : S₀ ≤ ‖C₀⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hC, ← div_eq_inv_mul, le_div_iff₀ hC₀,
        mul_comm]
      exact hρ
    obtain ⟨h1, h2⟩ := hd.support _ (hy1 hy) hn
    simp [_root_.Euler.BoundaryBlowup.wallPhysicalData, h1, h2]
  · change ω₀ (C₀⁻¹ • coordinateReflection (0 : Fin 2) y) = -ω₀ (C₀⁻¹ • y)
    rw [hσ, hd.vorticity_odd _ (hy1 hy)]
  · change C₀ * θ₀ (C₀⁻¹ • coordinateReflection (0 : Fin 2) y) = C₀ * θ₀ (C₀⁻¹ • y)
    rw [hσ, hd.temperature_even _ (hy1 hy)]

/-- Admissible data of Theorem 5 are data of the local theory. -/
theorem IsAdmissibleData.isWallData {ν S₀ : ℝ} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ}
    (hd : IsAdmissibleData ν S₀ k α ω₀ θ₀) : IsWallData k α S₀ ω₀ θ₀ where
  vorticity_holder := hd.vorticity_holder
  temperature_holder := hd.temperature_holder
  support := hd.support.2
  vorticity_odd := hd.vorticity_odd
  temperature_even := hd.temperature_even

/-- The physical angular momentum `√C₀ a₀(y / C₀)` of a rescaled square root `a₀` of `θ₀`. -/
def wallPhysicalSwirl (C₀ : ℝ) (a₀ : ℝ^2 → ℝ) (y : ℝ^2) : ℝ :=
  √C₀ * a₀ (C₀⁻¹ • y)

/-- **The physical angular momentum is a square root of the physical temperature**: if
`θ₀ = a₀²` on the closed upper half-plane, then `(wallPhysicalData C₀ ω₀ θ₀).2 = (√C₀ a₀(·/C₀))²`
there, for `C₀ ≥ 0`. -/
theorem sq_wallPhysicalSwirl {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {ω₀ θ₀ a₀ : ℝ^2 → ℝ}
    (ha : ∀ x : ℝ^2, 0 ≤ x 1 → θ₀ x = a₀ x ^ 2) {y : ℝ^2} (hy : 0 ≤ y 1) :
    (wallPhysicalData C₀ ω₀ θ₀).2 y = wallPhysicalSwirl C₀ a₀ y ^ 2 := by
  have hy' : 0 ≤ (C₀⁻¹ • y) 1 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hC₀) hy
  change C₀ * θ₀ (C₀⁻¹ • y) = (√C₀ * a₀ (C₀⁻¹ • y)) ^ 2
  rw [ha _ hy', mul_pow, Real.sq_sqrt hC₀]

/-- **The nonnegative part of an open interval around `0` is a life span**: for an open, order
connected set `S` of reals containing `0`, `S ∩ [0, ∞) = [0, T)` with `T = sup (S ∩ [0, ∞))`. -/
theorem lifeSpan_iSup_ofReal {S : Set ℝ} (hS : IsOpen S) (hSc : S.OrdConnected)
    (h0 : (0 : ℝ) ∈ S) : lifeSpan (⨆ σ ∈ S ∩ Ici 0, ENNReal.ofReal σ) = S ∩ Ici 0 := by
  ext σ
  constructor
  · rintro ⟨hσ0, hσT⟩
    obtain ⟨σ', ⟨hσ', hσ'0⟩, hlt⟩ := lt_biSup_iff.mp hσT
    have hσσ' : σ < σ' := (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1
    exact ⟨hSc.out h0 hσ' ⟨hσ0, hσσ'.le⟩, hσ0⟩
  · rintro ⟨hσ, hσ0⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS σ hσ
    have hmem : σ + ε / 2 ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    refine ⟨hσ0, lt_of_lt_of_le ?_ (le_iSup₂_of_le (σ + ε / 2)
      ⟨hmem, show 0 ≤ σ + ε / 2 by simp at hσ0; linarith⟩ le_rfl)⟩
    exact (ENNReal.ofReal_lt_ofReal_iff (by simp at hσ0; linarith)).2 (by linarith)

/-- **The physical solution and its normalization setting.** Rescaled data `(ω₀, θ₀)` of the local
theory of order `k ≥ 2`, supported in the radius `S₀`, with `ω₀_x(0) ≠ 0`, and an initial scale
`C₀ > 0` with `C₀ S₀ < 1/16`: there are a solution `P` of the physical system on `[0, T_p)` from the
physical data, with slices in the class of the local theory and a particle field, preserving the
reflection class, with jointly continuous spatial jets of orders `≤ k` and `≤ k + 1`, with the
continuation alternative of `WallWellPosedness`, and an interval
`J = (-δ, t_end)`, `t_end ≤ T_p`, on which `ω_x(0, max t 0)` does not vanish, maximal to the right,
such that `P` and `J` are a normalization setting. -/
theorem exists_wallNormalizationSetting (hwp : WallWellPosedness) {k : ℕ} {α : ℝ≥0}
    {S₀ C₀ : ℝ} {ω₀ θ₀ : ℝ^2 → ℝ} (hk : 2 ≤ k) (hα : 0 < α) (hα1 : α < 1) (hC₀ : 0 < C₀)
    (hS : C₀ * S₀ < 1 / 16) (hd : IsWallData k α S₀ ω₀ θ₀) (hω₀ : (∂[(0 : Fin 2)] ω₀) 0 ≠ 0) :
    ∃ (P : VorticityStreamFields) (v : ℝ → ℝ^2 → ℝ^2) (Tp : ℝ≥0∞) (δ : ℝ) (tEnd : ℝ≥0∞),
      IsWallNormalizationSetting P v Tp (timeInterval (-δ) tEnd) ∧
      HasInitialData P (wallPhysicalData C₀ ω₀ θ₀).1 (wallPhysicalData C₀ ω₀ θ₀).2 ∧
      HasWallSlicesOn k α P Tp ∧
      (∀ j ≤ k, ContinuousOn
        (fun p : ℝ^2 × ℝ ↦ iteratedFDeriv ℝ j (fun y ↦ P.vorticity y p.2) p.1)
        (univ ×ˢ lifeSpan Tp)) ∧
      (∀ j ≤ k + 1, ContinuousOn
        (fun p : ℝ^2 × ℝ ↦ iteratedFDeriv ℝ j (fun y ↦ P.temperature y p.2) p.1)
        (univ ×ˢ lifeSpan Tp)) ∧
      (∀ t ∈ lifeSpan Tp, IsTangentiallyOdd (fun x ↦ P.vorticity x t) ∧
        IsTangentiallyEven (fun x ↦ P.temperature x t)) ∧
      0 < δ ∧ 0 < tEnd ∧ tEnd ≤ Tp ∧ (tEnd < Tp → vorticityXAtOrigin P tEnd.toReal = 0) ∧
      (Tp ≠ ⊤ → wallContinuationIntegral P Tp = ⊤ ∨
        ∀ ρ < (1 / 16 : ℝ), ∃ t ∈ lifeSpan Tp, ¬ IsWallSupportedAt P ρ t) := by
  have hdp := hd.wallPhysicalData hC₀
  obtain ⟨Tp, P, v, hTp, hsol, hdata, hslices, hv, hjω, hjθ, hcont⟩ :=
    hwp.exists_solution k α (C₀ * S₀) _ _ hk hα hα1 hS hdp
  have hsym := hwp.isTangentiallyOdd_and_isTangentiallyEven hk hα hα1 hsol hdata hslices
    hdp.vorticity_odd hdp.temperature_even
  have h0 : (0 : ℝ) ∈ lifeSpan Tp := ⟨le_rfl, by simpa using hTp⟩
  have hω2 : IsSmoothFamilyOn 2 (fun s x ↦ P.vorticity x s) (lifeSpan Tp) :=
    isSmoothFamilyOn_of_continuousOn_iteratedFDeriv
      (fun t ht ↦ (hslices.contDiff_vorticity ht).of_le (by exact_mod_cast hk))
      fun j hj ↦ hjω j (hj.trans hk)
  have hθ3 : IsSmoothFamilyOn 3 (fun s x ↦ P.temperature x s) (lifeSpan Tp) :=
    isSmoothFamilyOn_of_continuousOn_iteratedFDeriv
      (fun t ht ↦ (hslices.contDiff_temperature ht).of_le
        (by exact_mod_cast (by omega : 3 ≤ k + 1)))
      fun j hj ↦ hjθ j (by omega)
  -- the initial trace
  have hw0 : vorticityXAtOrigin P 0 ≠ 0 := by
    have hP0 : ContDiff ℝ 1 (fun y ↦ P.vorticity y 0) :=
      (hslices.contDiff_vorticity h0).of_le (by exact_mod_cast (by omega : 1 ≤ k))
    have hp : DifferentiableAt ℝ (wallPhysicalData C₀ ω₀ θ₀).1 0 :=
      (hdp.vorticity_holder.1.differentiable (by exact_mod_cast (by omega : k ≠ 0))) 0
    have heq : vorticityXAtOrigin P 0 = (∂[(0 : Fin 2)] (wallPhysicalData C₀ ω₀ θ₀).1) 0 :=
      partialDeriv_eq_of_eqOn_halfSpace 0 1 (by simp) ((hP0.differentiable one_ne_zero) 0) hp
        fun y hy ↦ (hdata y hy).1
    have hd0 : DifferentiableAt ℝ ω₀ (C₀⁻¹ • (0 : ℝ^2)) := by
      rw [smul_zero]
      exact (hd.vorticity_holder.1.differentiable (by exact_mod_cast (by omega : k ≠ 0))) 0
    have hsc := partialDeriv_const_mul_comp_smul (0 : Fin 2) 1 C₀⁻¹ hd0
    simp only [one_mul, smul_zero] at hsc
    rw [heq]
    change (∂[(0 : Fin 2)] (fun y ↦ ω₀ (C₀⁻¹ • y))) 0 ≠ 0
    rw [hsc]
    exact mul_ne_zero (inv_ne_zero hC₀.ne') hω₀
  -- the interval of nonvanishing
  have hwc : ContinuousOn (fun t ↦ vorticityXAtOrigin P (max t 0)) (timeInterval (-1) Tp) := by
    refine (continuousOn_vorticityXAtOrigin_of_isSmoothFamilyOn (hω2.mono (by norm_num))).comp
      (continuous_id.max continuous_const).continuousOn fun t ht ↦ ?_
    exact ⟨le_max_right _ _, by
      rcases le_total t 0 with h | h
      · simpa [max_eq_right h] using hTp
      · simpa [max_eq_left h] using ht.2⟩
  obtain ⟨δ, tEnd, hδ, -, htEnd0, htEndTp, hwJ, hend⟩ :=
    exists_nonvanishing_timeInterval one_pos hTp hwc (by simpa using hw0)
  refine ⟨P, v, Tp, δ, tEnd,
    { solution := hsol
      particle := hv
      vorticity_smooth := hω2
      temperature_smooth := hθ3
      support := fun t ht x hx hρ ↦ ?_
      isOpen := isOpen_timeInterval _ _
      ordConnected := ordConnected_timeInterval _ _
      zero_mem := zero_mem_timeInterval (by linarith) htEnd0
      subset := fun t ht ht0 ↦ ⟨ht0, ht.2.trans_le htEndTp⟩
      trace_ne_zero := hwJ }, hdata, hslices, hjω, hjθ, hsym, hδ, htEnd0, htEndTp, fun h ↦ ?_,
      hcont⟩
  · obtain ⟨ρ, hρ16, hs⟩ := hslices t ht
    obtain ⟨h1, h2⟩ := (hs t ⟨ht.1, le_rfl⟩).support x hx (by linarith)
    exact ⟨h2, h1⟩
  · have := hend h
    rwa [max_eq_left ENNReal.toReal_nonneg] at this

/-- **The normalized rescaled solution near the wall** (Part I, Section 6). Rescaled data
`(ω₀, θ₀)` of the local theory of order `k ≥ 2` (`IsWallData`), supported in the radius `S₀`, with
`∂ₓω₀(0) ≠ 0`, and an initial scale `C₀ > 0` with `C₀ S₀ < 1/16`. There are a solution `P` of the
physical system near the wall on `[0, T_p)` from the physical data `wallPhysicalData C₀ ω₀ θ₀`, a
particle field `v` of `P`, a dynamic rescaling `D` with `C_l(0) = C₀`, `C_ω(0) = 1`, `t(0) = 0` and
a life span `T > 0`; `P` keeps the reflection class, has jointly continuous spatial jets and the
continuation alternative of `WallWellPosedness`, `D` is the normalized rescaling
`wallRescaling P J C₀` of a normalization setting with `J = (-δ, t_end)`, and on `[0, T)`:
* `D` satisfies the scale laws, its clock takes values in `[0, T_p)` and its rates `c_l`, `c_ω` are
  continuous;
* the rescaled fields `sol = dynamicallyRescaledFields D P.reflectTimeZero` solve the rescaled
  system (6.13) with the normalization (6.69) on the central cell (`IsRescaledSolutionOn`) and
  start from `(ω₀, θ₀)`;
* the traces `ω̃_x(0)`, `θ̃_xx(0)` and the dilation rate `c_l` keep their initial values;
* continuation: if `T < ∞`, then for no `M` and no `ρ < 1/16` are the rates bounded by `M`, the
  velocity gradient on the half-disk of radius `1/(4 C_l)` and the temperature gradient bounded by
  `M`, and the fields supported in the half-disk of radius `ρ / C_l`, at all times of `[0, T)`.

It matters because this is the solution that the bootstrap of Theorem 5 follows, with the
criterion that makes it global. Proof: the local well-posedness gives the physical solution;
the interval where `ω_x(0)` does not vanish carries the normalized rescaling, whose rescaled
fields solve the rescaled system; the traces are constant, and the continuation criterion is
`IsWallNormalizationSetting.not_forall_bounded`. -/
theorem exists_isRescaledSolutionOn (hwp : WallWellPosedness) {k : ℕ} {α : ℝ≥0}
    {S₀ C₀ : ℝ} {ω₀ θ₀ : ℝ^2 → ℝ} (hk : 2 ≤ k) (hα : 0 < α) (hα1 : α < 1) (hC₀ : 0 < C₀)
    (hS : C₀ * S₀ < 1 / 16) (hd : IsWallData k α S₀ ω₀ θ₀) (hω₀ : (∂[(0 : Fin 2)] ω₀) 0 ≠ 0) :
    ∃ (P : VorticityStreamFields) (v : ℝ → ℝ^2 → ℝ^2) (Tp : ℝ≥0∞) (D : DynamicRescalingData)
      (T : ℝ≥0∞), IsWallSolutionOn P (lifeSpan Tp) ∧ IsWallParticleField P v Tp ∧
      HasInitialData P (wallPhysicalData C₀ ω₀ θ₀).1 (wallPhysicalData C₀ ω₀ θ₀).2 ∧
      HasWallSlicesOn k α P Tp ∧
      (∀ j ≤ k, ContinuousOn
        (fun p : ℝ^2 × ℝ ↦ iteratedFDeriv ℝ j (fun y ↦ P.vorticity y p.2) p.1)
        (univ ×ˢ lifeSpan Tp)) ∧
      (∀ j ≤ k + 1, ContinuousOn
        (fun p : ℝ^2 × ℝ ↦ iteratedFDeriv ℝ j (fun y ↦ P.temperature y p.2) p.1)
        (univ ×ˢ lifeSpan Tp)) ∧
      (∀ t ∈ lifeSpan Tp, IsTangentiallyOdd (fun x ↦ P.vorticity x t) ∧
        IsTangentiallyEven (fun x ↦ P.temperature x t)) ∧
      (Tp ≠ ⊤ → wallContinuationIntegral P Tp = ⊤ ∨
        ∀ ρ < (1 / 16 : ℝ), ∃ t ∈ lifeSpan Tp, ¬ IsWallSupportedAt P ρ t) ∧
      (∃ (δ : ℝ) (tEnd : ℝ≥0∞), IsWallNormalizationSetting P v Tp (timeInterval (-δ) tEnd) ∧
        D = wallRescaling P (timeInterval (-δ) tEnd) C₀ ∧
        lifeSpan T = wallRescaledTimes P (timeInterval (-δ) tEnd) ∩ Ici 0 ∧
        tEnd ≤ Tp ∧ (tEnd < Tp → vorticityXAtOrigin P tEnd.toReal = 0)) ∧
      0 < T ∧ D.spatialScale 0 = C₀ ∧ D.vorticityScale 0 = 1 ∧ D.physicalTime 0 = 0 ∧
      (∀ σ ∈ lifeSpan T, SatisfiesDynamicRescalingLawsAt D σ ∧ D.physicalTime σ ∈ lifeSpan Tp) ∧
      ContinuousOn D.spatialRate (lifeSpan T) ∧ ContinuousOn D.vorticityRate (lifeSpan T) ∧
      IsRescaledSolutionOn (dynamicallyRescaledFields D P.reflectTimeZero) D.spatialScale
        D.spatialRate D.vorticityRate D.temperatureRate (lifeSpan T) ∧
      HasInitialData (dynamicallyRescaledFields D P.reflectTimeZero) ω₀ θ₀ ∧
      (∀ σ ∈ lifeSpan T,
        (∂[(0 : Fin 2)] (fun x ↦ (dynamicallyRescaledFields D P.reflectTimeZero).vorticity x σ))
            0 = (∂[(0 : Fin 2)] ω₀) 0 ∧
          xxDerivAtOrigin
              (fun x ↦ (dynamicallyRescaledFields D P.reflectTimeZero).temperature x σ) =
            xxDerivAtOrigin θ₀ ∧
          D.spatialRate σ = D.spatialRate 0) ∧
      (T ≠ ⊤ → ∀ M ρ : ℝ, ρ < 1 / 16 → ¬ ∀ σ ∈ lifeSpan T,
        |D.spatialRate σ| ≤ M ∧ |D.vorticityRate σ| ≤ M ∧
        (∀ x ∈ upperHalfPlane ∩ Metric.ball (0 : ℝ^2) (1 / (4 * D.spatialScale σ)),
          ‖fderiv ℝ (rescaledVelocity (D.spatialScale σ) (fun q ↦
            (dynamicallyRescaledFields D P.reflectTimeZero).streamFunction q σ)) x‖ ≤ M) ∧
        (∀ x ∈ upperHalfPlane,
          ‖fderiv ℝ (fun y ↦ (dynamicallyRescaledFields D P.reflectTimeZero).temperature y σ)
            x‖ ≤ M) ∧
        IsWallSupportedAt (dynamicallyRescaledFields D P.reflectTimeZero)
          (ρ / D.spatialScale σ) σ) := by
  -- The physical solution with its normalization setting.
  obtain ⟨P, v, Tp, δ, tEnd, h, hdata, hslices, hjω, hjθ, hsym, hδ, htEnd0, htEndTp, hend,
    hcont⟩ := exists_wallNormalizationSetting hwp hk hα hα1 hC₀ hS hd hω₀
  set J := timeInterval (-δ) tEnd
  -- The rescaled life span: the nonnegative rescaled times form `[0, T)`.
  set T := ⨆ σ ∈ wallRescaledTimes P J ∩ Ici 0, ENNReal.ofReal σ
  have hlife : lifeSpan T = wallRescaledTimes P J ∩ Ici 0 :=
    lifeSpan_iSup_ofReal h.isOpen_wallRescaledTimes h.ordConnected_wallRescaledTimes
      h.zero_mem_wallRescaledTimes
  have h0 : (0 : ℝ) ∈ lifeSpan T := by
    rw [hlife]
    exact ⟨h.zero_mem_wallRescaledTimes, le_rfl⟩
  have heven : ∀ t ∈ lifeSpan Tp, IsTangentiallyEven (fun x ↦ P.temperature x t) :=
    fun t ht ↦ (hsym t ht).2
  -- At the rescaled time zero the rescaled fields are the rescaled data.
  have hinit (x : ℝ^2) (hx : 0 ≤ x 1) :
      (wallRescaledSolution P J C₀).vorticity x 0 = ω₀ x ∧
        (wallRescaledSolution P J C₀).temperature x 0 = θ₀ x := by
    have hCx : 0 ≤ (C₀ • x) 1 := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg hC₀.le hx
    obtain ⟨h1, h2⟩ := h.initialData (C₀ := C₀) x
    obtain ⟨d1, d2⟩ := hdata _ hCx
    rw [h1, h2, d1, d2]
    simp only [_root_.Euler.BoundaryBlowup.wallPhysicalData, smul_smul,
      inv_mul_cancel₀ hC₀.ne', one_smul]
    constructor
    all_goals first | trivial | field_simp
  have hinitData : HasInitialData (wallRescaledSolution P J C₀) ω₀ θ₀ := hinit
  have hsol := h.isRescaledSolutionOn hC₀
  rw [← hlife] at hsol
  -- Assemble: the scale laws, the continuity of the rates, the rescaled system, the constant
  -- traces and the continuation criterion.
  refine ⟨P, v, Tp, wallRescaling P J C₀, T, h.solution, h.particle, hdata, hslices, hjω, hjθ,
    hsym, hcont, ⟨δ, tEnd, h, rfl, hlife, htEndTp, hend⟩,
    Boussinesq.HalfPlane.pos_of_mem_lifeSpan h0,
    h.spatialScale_zero C₀, h.vorticityScale_zero C₀, h.physicalTime_zero C₀,
    fun σ hσ ↦ ?_, ?_, ?_, hsol, hinitData, fun σ hσ ↦ ?_, fun hT M ρ hρ ↦ ?_⟩
  · rw [hlife] at hσ
    exact ⟨h.satisfiesDynamicRescalingLawsAt hC₀ hσ.1, h.physicalTime_mem_lifeSpan hσ.1 hσ.2⟩
  · rw [hlife]
    exact h.continuousOn_spatialRate.mono inter_subset_left
  · rw [hlife]
    exact h.continuousOn_vorticityRate.mono inter_subset_left
  · rw [hlife] at hσ
    obtain ⟨e1, e2⟩ := h.traces_eq hC₀ heven hσ
    refine ⟨?_, ?_, h.spatialRate_eq hC₀ heven hσ⟩
    · change (∂[(0 : Fin 2)] (fun x ↦ (wallRescaledSolution P J C₀).vorticity x σ)) 0 = _
      rw [e1]
      have hS0 := (hsol.regularity.vorticity_spatial_contDiff h0).differentiable one_ne_zero 0
      exact partialDeriv_eq_of_eqOn_halfSpace 0 1 (by simp) hS0
        ((hd.vorticity_holder.1.differentiable (by exact_mod_cast (by omega : k ≠ 0))) 0)
        fun y hy ↦ (hinit y hy).1
    · change xxDerivAtOrigin (fun x ↦ (wallRescaledSolution P J C₀).temperature x σ) = _
      rw [e2]
      refine originLimit_congr fun y hy ↦ ?_
      have he : (fun x ↦ (wallRescaledSolution P J C₀).temperature x 0) =ᶠ[𝓝 y] θ₀ :=
        Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hy) fun z hz ↦
          (hinit z (le_of_lt hz)).2
      exact (he.partialDeriv 0).partialDeriv 0 |>.eq_of_nhds
  · intro hb
    exact h.not_forall_bounded hC₀ heven htEndTp hend hcont hT M ρ hρ
      fun σ hσ ↦ hb σ (by rw [hlife]; exact hσ)

/-- **The normalized rescaling is `ofRates C₀`.** On an interval `[0, q]` of rescaled times, the
clock and the scales of the normalized rescaling are those of
`DynamicRescalingData.ofRates C₀ cl cω` for continuous rates `cl`, `cω` on `ℝ` that agree there
with its rates (for instance its rates composed with `σ ↦ max σ 0` on a global life span).
Proof: both satisfy the scale equations with the same rates on `[0, q]` and the same initial
values, and these equations have one solution. -/
theorem IsWallNormalizationSetting.eqOn_ofRates {P : VorticityStreamFields}
    {v : ℝ → ℝ^2 → ℝ^2} {Tp : ℝ≥0∞} {J : Set ℝ} (h : IsWallNormalizationSetting P v Tp J)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {cl cω : ℝ → ℝ} (hcl : Continuous cl) (hcω : Continuous cω) {q : ℝ}
    (hq : Icc 0 q ⊆ wallRescaledTimes P J)
    (hcl_eq : ∀ σ ∈ Icc 0 q, cl σ = (wallRescaling P J C₀).spatialRate σ)
    (hcω_eq : ∀ σ ∈ Icc 0 q, cω σ = (wallRescaling P J C₀).vorticityRate σ) :
    ∀ σ ∈ Icc 0 q,
      (wallRescaling P J C₀).physicalTime σ =
        (DynamicRescalingData.ofRates C₀ cl cω).physicalTime σ ∧
      (wallRescaling P J C₀).vorticityScale σ =
        (DynamicRescalingData.ofRates C₀ cl cω).vorticityScale σ ∧
      (wallRescaling P J C₀).spatialScale σ =
        (DynamicRescalingData.ofRates C₀ cl cω).spatialScale σ ∧
      (wallRescaling P J C₀).temperatureScale σ =
        (DynamicRescalingData.ofRates C₀ cl cω).temperatureScale σ := by
  have hlaws' := fun σ ↦
    DynamicRescalingData.satisfiesDynamicRescalingLawsAt_ofRates hC₀ hcl hcω σ
  refine DynamicRescalingData.eqOn_of_satisfiesDynamicScaleODEsAt
    (fun σ hσ ↦ (h.satisfiesDynamicRescalingLawsAt hC₀ (hq hσ)).toSatisfiesDynamicScaleODEsAt)
    (fun σ _ ↦ (hlaws' σ).toSatisfiesDynamicScaleODEsAt) (fun σ hσ ↦ (hcω_eq σ hσ).symm)
    (fun σ hσ ↦ (hcl_eq σ hσ).symm) (fun σ hσ ↦ ?_) ?_ ?_ ?_ ?_
    (fun σ _ ↦ (DynamicRescalingData.vorticityScale_ofRates_pos cl cω σ).ne')
    (fun σ _ ↦ (DynamicRescalingData.spatialScale_ofRates_pos hC₀ cl cω σ).ne')
    (fun σ _ ↦ (DynamicRescalingData.temperatureScale_ofRates_pos hC₀ cl cω σ).ne')
  · rw [IsWallNormalizationSetting.temperatureRate_eq,
      DynamicRescalingData.ofRates_temperatureRate, ← hcl_eq σ hσ, ← hcω_eq σ hσ]
  · rw [h.vorticityScale_zero, DynamicRescalingData.vorticityScale_ofRates_zero]
  · rw [h.spatialScale_zero, DynamicRescalingData.spatialScale_ofRates_zero]
  · rw [h.temperatureScale_zero, DynamicRescalingData.temperatureScale_ofRates_zero, one_div]
  · rw [h.physicalTime_zero, DynamicRescalingData.physicalTime_ofRates_zero]

end Euler.BoundaryBlowup
