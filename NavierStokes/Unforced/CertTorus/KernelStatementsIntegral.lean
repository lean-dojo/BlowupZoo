/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.KernelStatementsIdentify
public import PDE.Analysis.Complex.Definitions

/-!
# Statements on the Duhamel formula of an orbit, and the reduction of the integral equation

The integral equation `W = profileBilin W W` of a smooth orbit field is reduced to five propositions
on the Duhamel formula of the orbit, and then to propositions on the kernels.
`Breakdown.FarField.integralEquationOfOrbit_of_duhamel` shows that `DuhamelVelocityAE`,
`DuhamelChangeOfVariables`, `DuhamelContinuous`, `HeatPartVanishes` and `TruncTendsto` imply
`IntegralEquationOfOrbit`. The proof lets `T → ∞` in the formula between the times `s - log(1 + T)`
and `s`. `Breakdown.FarField.integralEquationOfOrbit_of_kernel` has 23 hypotheses instead, which
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed` supplies.

## Motivation

The second statement of the folder says that a smooth orbit field satisfies
`W = profileBilin W W` at every point. This module states the five propositions on the
Duhamel formula from which it follows, proves that they suffice, and proves the reduction of
the whole statement to propositions on the kernels. It serves the integral equation of an
orbit in the proof that a weak profile gives a profile, on the way from a cell system to the
statement on the torus (question `unforced`).

## The idea

Fix `s` and `T > 0`. The Duhamel formula of the orbit between the times `s - log(1 + T)` and
`s`, read on velocities, gives `W(s) = duhamelVelocityForm` almost everywhere
(`DuhamelVelocityAE`). A change of variables writes the right side as
`similarityHeatPart W s T + profileBilinTrunc W W T s`: a heat term, and the integral of the
profile operator cut at `τ = T` (`DuhamelChangeOfVariables`). Both sides are continuous in
`y` (`DuhamelContinuous`), so the identity holds at every point. As `T → ∞` the heat term
tends to zero (`HeatPartVanishes`) and the cut integral tends to `profileBilin W W`
(`TruncTendsto`). The left side does not depend on `T`, so it equals the limit.

## Main results

* **definition** `Breakdown.FarField.similarityHeatPart`,
  `Breakdown.FarField.profileBilinTrunc`, `Breakdown.FarField.duhamelVelocityForm`: the heat
  term `(1 + T)^{-1/2} heatConv T (W_T)`, the operator `profileBilin` with the integral over
  `τ` in `(0, T]`, and the right side of the Duhamel formula between `s'` and `s`.
* **definition** `Breakdown.FarField.IntervalIntegralL6`: an integral in time with values in
  `L⁶` equals almost everywhere the integral in time of a jointly measurable representative.
* **definition** `Breakdown.FarField.DuhamelVelocityAE`,
  `Breakdown.FarField.DuhamelChangeOfVariables`, `Breakdown.FarField.DuhamelContinuous`,
  `Breakdown.FarField.HeatPartVanishes`, `Breakdown.FarField.TruncTendsto`: the five
  propositions described above. The last four are about every `W` that is continuous in
  `(s, y)` and bounded.
* **all** `Breakdown.FarField.integralEquationOfOrbit_of_duhamel`: the five propositions imply
  `IntegralEquationOfOrbit`.
* **all** `Breakdown.FarField.integralEquationOfOrbit_of_kernel`: `IntegralEquationOfOrbit`
  from 23 hypotheses: five propositions (`HeatKernelBounds`, `HeatKernelPartials`,
  `LerayKernelOdd`, `KernelScaling`, `IntervalIntegralL6`) and 18 implications between
  propositions of the three statement modules.

## Relations

The module imports `NavierStokes.Unforced.CertTorus.KernelStatementsIdentify`. Eighteen
modules import it. `Breakdown.FarField.IntegralEquationOfOrbit` and
`Breakdown.FarField.profileBilin` are defined in `NavierStokes.Unforced.CertTorus.Defs`. The
hypotheses of `integralEquationOfOrbit_of_kernel` are supplied in
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed`.

## What stays open

The two theorems are reductions: they take the propositions as hypotheses. The hypotheses
are proved in the other modules of the folder.
-/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ContDiff

noncomputable section

namespace Breakdown.FarField

open Freq

def similarityHeatPart (W : ℝ → Space → Space) (s T : ℝ) (y : Space) : Space :=
  (Real.sqrt (1 + T))⁻¹ • heatConv T (similarityShift W s T) y

def profileBilinTrunc (a b : ℝ → Space → Space) (T s : ℝ) (y : Space) : Space :=
  -∫ τ in Ioc (0 : ℝ) T,
    (1 + τ)⁻¹ • kernelConv τ (tensorField (similarityShift a s τ) (similarityShift b s τ)) y

def duhamelVelocityForm (W : ℝ → Space → Space) (s' s : ℝ) (y : Space) : Space :=
  dilateField (Real.exp (-(s - s'))) (heatConv (1 - Real.exp (-(s - s'))) (W s')) y +
    ∫ σ in s'..s, dilateField (Real.exp (-(s - σ)))
      (fun x => -kernelConv (1 - Real.exp (-(s - σ))) (tensorField (W σ) (W σ)) x) y

/-- The proposition that an integral in time with values in `L⁶` is, almost everywhere, the integral
in time of a jointly measurable representative. Precisely, if `f : ℝ → L6R` is interval integrable
on `[a, b]`, `a ≤ b`, and `G` is jointly measurable with `f σ = G σ` almost everywhere for `σ` in
`(a, b)`, then `∫ σ in a..b, f σ` equals `y ↦ ∫ σ in a..b, G σ y` almost everywhere. -/
def IntervalIntegralL6 : Prop :=
  ∀ (f : ℝ → L6R) (a b : ℝ), a ≤ b → IntervalIntegrable f volume a b →
    ∀ G : ℝ → Space → Space, Measurable (fun p : ℝ × Space => G p.1 p.2) →
      (∀ σ ∈ Ioo a b, (f σ : Space → Space) =ᵐ[volume] G σ) →
        ((∫ σ in a..b, f σ : L6R) : Space → Space) =ᵐ[volume] fun y => ∫ σ in a..b, G σ y

def DuhamelVelocityAE : Prop :=
  ∀ (w : ℝ → X) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space) (W : ℝ → Space → Space) (q : ℝ → Space → ℝ),
    realization.F.IsOrbit (realization.rot R) w P → IsSmoothOrbitField W q P R → IsVelocityOf w W →
      ∀ s' s : ℝ, s' < s → W s =ᵐ[volume] duhamelVelocityForm W s' s

def DuhamelChangeOfVariables : Prop :=
  ∀ W : ℝ → Space → Space, Continuous (fun p : ℝ × Space => W p.1 p.2) → ∀ C : ℝ,
    (∀ s y, ‖W s y‖ ≤ C) → ∀ s T : ℝ, 0 < T → ∀ y : Space,
      duhamelVelocityForm W (s - Real.log (1 + T)) s y =
        similarityHeatPart W s T y + profileBilinTrunc W W T s y

def DuhamelContinuous : Prop :=
  ∀ W : ℝ → Space → Space, Continuous (fun p : ℝ × Space => W p.1 p.2) → ∀ C : ℝ,
    (∀ s y, ‖W s y‖ ≤ C) → ∀ s T : ℝ, 0 < T →
      Continuous (fun y => similarityHeatPart W s T y + profileBilinTrunc W W T s y)

def HeatPartVanishes : Prop :=
  ∀ W : ℝ → Space → Space, Continuous (fun p : ℝ × Space => W p.1 p.2) → ∀ C : ℝ,
    (∀ s y, ‖W s y‖ ≤ C) → ∀ s : ℝ, ∀ y : Space,
      Tendsto (fun T => similarityHeatPart W s T y) atTop (nhds 0)

def TruncTendsto : Prop :=
  ∀ W : ℝ → Space → Space, Continuous (fun p : ℝ × Space => W p.1 p.2) → ∀ C : ℝ,
    (∀ s y, ‖W s y‖ ≤ C) → ∀ s : ℝ, ∀ y : Space,
      Tendsto (fun T => profileBilinTrunc W W T s y) atTop (nhds (profileBilin W W s y))

/-- If `DuhamelVelocityAE`, `DuhamelChangeOfVariables`, `DuhamelContinuous`, `HeatPartVanishes` and
`TruncTendsto` hold, then `IntegralEquationOfOrbit` holds. That is, for every orbit `w` of the
realization and every `W` with `IsSmoothOrbitField W q P R` and `IsVelocityOf w W`,
`W s y = profileBilin W W s y` at every `s` and `y`. -/
theorem integralEquationOfOrbit_of_duhamel (hA : DuhamelVelocityAE) (hB : DuhamelChangeOfVariables)
    (hC : DuhamelContinuous) (hD : HeatPartVanishes) (hE : TruncTendsto) :
    IntegralEquationOfOrbit := by
  intro w P R W q hO hS hV s y
  obtain ⟨C, hC0⟩ := hS.deriv_bound
  have hbd : ∀ s y, ‖W s y‖ ≤ C := by
    intro s y
    have h0 := hC0 0 (Nat.zero_le _) s y
    rwa [norm_iteratedFDeriv_zero] at h0
  have hcont : Continuous (fun p : ℝ × Space => W p.1 p.2) := hS.smooth_field.continuous
  have hslice : Continuous (W s) := hcont.comp (continuous_const.prodMk continuous_id)
  have key : ∀ T : ℝ, 0 < T →
      W s y = similarityHeatPart W s T y + profileBilinTrunc W W T s y := by
    intro T hT
    have hlog : 0 < Real.log (1 + T) := Real.log_pos (by linarith)
    have h1 := hA w P R W q hO hS hV (s - Real.log (1 + T)) s (by linarith)
    have h2 : W s =ᵐ[volume] fun y => similarityHeatPart W s T y + profileBilinTrunc W W T s y :=
      h1.trans (Filter.Eventually.of_forall fun y => hB W hcont C hbd s T hT y)
    have h3 := (Continuous.ae_eq_iff_eq volume hslice (hC W hcont C hbd s T hT)).mp h2
    exact congrFun h3 y
  have hlim := (hD W hcont C hbd s y).add (hE W hcont C hbd s y)
  rw [zero_add] at hlim
  have hev : (fun T => similarityHeatPart W s T y + profileBilinTrunc W W T s y) =ᶠ[atTop]
      fun _ => W s y :=
    (eventually_gt_atTop 0).mono fun T hT => (key T hT).symm
  exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev)

/-- `IntegralEquationOfOrbit` holds if five propositions and 18 implications between propositions on
the kernels and on the Duhamel formula hold. The five are `HeatKernelBounds`, `HeatKernelPartials`,
`LerayKernelOdd`, `KernelScaling` and `IntervalIntegralL6`. The implications lead from them to
`DuhamelVelocityAE`, `DuhamelChangeOfVariables`, `DuhamelContinuous`, `HeatPartVanishes` and
`TruncTendsto`. -/
theorem integralEquationOfOrbit_of_kernel
    (hHB : HeatKernelBounds) (hHP : HeatKernelPartials) (hOdd : LerayKernelOdd)
    (hSc : KernelScaling) (hI6 : IntervalIntegralL6)
    (nB : HeatKernelBounds → LerayKernelBound)
    (nM : HeatKernelBounds → LerayKernelJointContinuous ∧ LerayKernelMeasurable)
    (nC1 : HeatKernelBounds → HeatKernelPartials → LerayKernelC1)
    (nDiv : HeatKernelBounds → HeatKernelPartials → LerayKernelC1 → LerayKernelDivFree)
    (nL1 : LerayKernelBound → LerayKernelMeasurable → KernelL1Bound)
    (nSup : KernelL1Bound → LerayKernelMeasurable → KernelConvSup)
    (nHT : HeatKernelBounds → HeatKernelPartials → HeatConvTest)
    (nHV : HeatKernelBounds → HeatConvTest → HeatVelocity)
    (nKC : HeatKernelBounds → HeatKernelPartials → KernelContraction)
    (nTD : LerayKernelBound → LerayKernelMeasurable → LerayKernelC1 → LerayKernelDivFree →
      KernelConvTestDecay)
    (nBT : HeatConvTest → KernelContraction → KernelConvTestDecay → LerayKernelOdd →
      LerayKernelBound → LerayKernelMeasurable → BilinTestKernel)
    (nLp : LerayKernelBound → LerayKernelMeasurable → KernelConvL3Pointwise)
    (nBK : BilinTestKernel → KernelConvL3Pointwise → BilinKernel)
    (nA : HeatVelocity → BilinKernel → IntervalIntegralL6 → LerayKernelMeasurable → KernelConvSup →
      DuhamelVelocityAE)
    (nCV : KernelScaling → KernelConvSup → LerayKernelBound → LerayKernelMeasurable →
      DuhamelChangeOfVariables)
    (nCo : HeatKernelBounds → KernelConvSup → LerayKernelBound → LerayKernelMeasurable →
      LerayKernelJointContinuous → DuhamelContinuous)
    (nH0 : HeatKernelBounds → HeatPartVanishes)
    (nTr : KernelConvSup → LerayKernelBound → LerayKernelMeasurable → TruncTendsto) :
    IntegralEquationOfOrbit := by
  have lB := nB hHB
  have lM := (nM hHB).2
  have lJ := (nM hHB).1
  have c1 := nC1 hHB hHP
  have dv := nDiv hHB hHP c1
  have l1 := nL1 lB lM
  have sup := nSup l1 lM
  have ht := nHT hHB hHP
  have hv := nHV hHB ht
  have kc := nKC hHB hHP
  have td := nTD lB lM c1 dv
  have bt := nBT ht kc td hOdd lB lM
  have lp := nLp lB lM
  have bk := nBK bt lp
  exact integralEquationOfOrbit_of_duhamel (nA hv bk hI6 lM sup) (nCV hSc sup lB lM)
    (nCo hHB sup lB lM lJ) (nH0 hHB) (nTr sup lB lM)

end Breakdown.FarField
