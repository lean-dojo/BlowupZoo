/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.RegularStatements
public import NavierStokes.Unforced.Uniqueness.RegPhysAux
public import PDE.Analysis.Complex.Definitions

/-!
# A curve of symbols with a time derivative in weighted `L¹` gives a classical solution

A curve of solenoidal symbols `F(t)` with the derivative `timeDerivSymbol (F t)` in every weighted
space `L¹((1 + |ξ|)^k dξ)` gives a smooth velocity and pressure that solve the equations pointwise.
This is `Breakdown.FarField.wienerSolution_holds`, the proposition `WienerSolution`: the inverse
transforms `u` and `p` are smooth on `[a, b] × ℝ³`, with `∂ₜu = Δu - (u·∇)u - ∇p` and `div u = 0`.
`Breakdown.FarField.smoothFieldOfOrbit_holds` in `NavierStokes.Unforced.CertTorus.SmoothFieldClosed`
takes it as one of its inputs.

## Motivation

After the module `NavierStokes.Unforced.CertTorus.SymbolCurve`, the velocity symbol of a mild
solution is a differentiable curve in the spaces `L¹((1 + |ξ|)^k dξ)`. This module turns such a
curve into a smooth velocity and pressure in physical space that solve the equations
pointwise. It serves `Breakdown.FarField.SmoothFieldOfOrbit`, a step of the proof that a weak
profile is a profile, for the torus statement of the cell layer (question `unforced`).

## The idea

Let `F(t)` be symbols orthogonal to `ξ` and conjugate symmetric (`IsSolenoidalSymbol`), in all
weighted `L¹` spaces, and let the curve `t ↦ F(t)` have in each weighted space the derivative
`timeDerivSymbol (F t) = -4π²|ξ|² F(t) + N(F(t))`. The map `f ↦ timeDerivSymbol f` is smooth
from the weights `k + 2` and `k + 1` to the weight `k`, so by induction the curve is `n` times
continuously differentiable in every weighted space, for every `n`. A curve that is smooth in
all weighted `L¹` spaces has an inverse Fourier transform that is smooth in `(t, x)`. The same
holds for the pressure symbol. Since `timeDerivSymbol f + advectionSymbol f` is the symbol of
the Laplacian minus the symbol of the pressure gradient, the inverse transforms satisfy
`∂ₜu = Δu - (u·∇)u - ∇p`, and `ξ·F = 0` gives `div u = 0`.

## Main results

* **all** `Breakdown.FarField.wienerSolution_holds`: the proposition `WienerSolution`. Let
  `a < b`, let `F t` be solenoidal symbols in every weighted `L¹` space for `t` in `[a, b]`, and
  let `τ ↦ toWeightL1 k (F τ)` have the derivative `toWeightL1 k (timeDerivSymbol (F t))` within
  `[a, b]` for all `k` and `t`. Then `physField (F t)` and `physScalar (pressureSymbol (F t))`
  are smooth on `[a, b] × ℝ³`, the momentum equation with unit viscosity holds at every point
  for `a < t < b`, and `physField (F t)` is divergence free for `t` in `[a, b]`.
* **all** `Breakdown.FarField.Internal.FourierSolution.contDiffOn_weighted`: under the same
  hypotheses on the derivative, the curve `τ ↦ toWeightL1 k (F τ)` is `n` times continuously
  differentiable on `[a, b]`, for all `n` and `k`.
* **all** `Breakdown.FarField.Internal.FourierSolution.contDiffOn_pressureSingle`: the same for
  the pressure symbol, written as a vector symbol along the first coordinate.
* **general lemma** `Breakdown.FarField.Internal.FourierSolution.exists_timeDeriv_map`: for each `k`
  there is a smooth map from the product of the spaces with weights `k + 2` and `k + 1` to the
  space with weight `k` that sends the two classes of `f` to the class of `timeDerivSymbol f`.

The other 8 public declarations are membership and integrability facts for the symbols of the
Laplacian and of the pressure, and the reading of a scalar symbol as a vector symbol.

## Relations

`Breakdown.FarField.WienerSolution` is defined in
`NavierStokes.Unforced.CertTorus.RegularStatements`. The module uses
`NavierStokes.Unforced.Uniqueness.RegPhysAux` for the physical field of a symbol. The end
theorem is one of the inputs of `Breakdown.FarField.smoothFieldOfOrbit_holds` in
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed`.

## What stays open

Nothing: the theorem is proved as stated. That the symbol of a mild solution is such a curve is
the content of other modules.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal Topology FourierTransform

noncomputable section

namespace Breakdown.FarField

open Freq SmoothFlow

namespace Internal.FourierSolution

/-- For each `k` there is a smooth map `Φ` between weighted `L¹` spaces that sends the two classes
of `f` to the class of `timeDerivSymbol f`. Its domain is `Lp Coef 1 (weightL1Measure (k + 2)) × Lp
Coef 1 (weightL1Measure (k + 1))` and its target is `Lp Coef 1 (weightL1Measure k)`. For every `f`
in the two spaces of the domain, `timeDerivSymbol f` is in the target space. -/
theorem exists_timeDeriv_map (k : ℕ) :
    ∃ Φ : Lp Coef 1 (weightL1Measure (k + 2)) × Lp Coef 1 (weightL1Measure (k + 1)) →
        Lp Coef 1 (weightL1Measure k),
      (∀ n : ℕ, ContDiff ℝ n Φ) ∧
      ∀ (f : Space → Coef) (h2 : MemLp f 1 (weightL1Measure (k + 2)))
        (h1 : MemLp f 1 (weightL1Measure (k + 1))),
        ∃ h : MemLp (timeDerivSymbol f) 1 (weightL1Measure k), Φ (h2.toLp f, h1.toLp f) = h.toLp _ := by
  obtain ⟨L, hL⟩ : ∃ L : Lp Coef 1 (weightL1Measure (k + 2)) →L[ℝ] Lp Coef 1 (weightL1Measure k),
      ∀ (f : Space → Coef) (hf : MemLp f 1 (weightL1Measure (k + 2))),
        ∃ hg : MemLp (fun ξ => -(((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) • f ξ) 1 (weightL1Measure k),
          L (hf.toLp f) = hg.toLp _ := exists_clm_mulNormSq k
  obtain ⟨P, hP⟩ : ∃ P : Lp Coef 1 (weightL1Measure k) →L[ℝ] Lp Coef 1 (weightL1Measure k),
      ∀ (f : Space → Coef) (hf : MemLp f 1 (weightL1Measure k)),
        ∃ hg : MemLp (fun ξ => -divFreeC ξ (f ξ)) 1 (weightL1Measure k),
          P (hf.toLp f) = hg.toLp _ := exists_clm_divFree k
  obtain ⟨B, hB⟩ : ∃ B : Lp Coef 1 (weightL1Measure (k + 1)) →L[ℝ]
        Lp Coef 1 (weightL1Measure (k + 1)) →L[ℝ] Lp Coef 1 (weightL1Measure k),
      ∀ (f g : Space → Coef) (hf : MemLp f 1 (weightL1Measure (k + 1)))
        (hg : MemLp g 1 (weightL1Measure (k + 1))),
        ∃ h : MemLp (advectionBilin f g) 1 (weightL1Measure k),
          B (hf.toLp f) (hg.toLp g) = h.toLp _ := exists_bilin_advection k
  refine ⟨fun p => L p.1 + P (B p.2 p.2), fun n => ?_, fun f h2 h1 => ?_⟩
  · exact (L.contDiff.comp contDiff_fst).add
      (P.contDiff.comp (B.isBoundedBilinearMap.contDiff.comp (contDiff_snd.prodMk contDiff_snd)))
  · obtain ⟨hl, el⟩ := hL f h2
    obtain ⟨ha, ea⟩ := hB f f h1 h1
    obtain ⟨hn, en⟩ := hP _ ha
    exact ⟨hl.add hn, (congrArg₂ (· + ·) el ((congrArg P ea).trans en)).trans (MemLp.toLp_add hl hn).symm⟩

theorem memLp_timeDeriv {f : Space → Coef} (hf : ∀ k, MemLp f 1 (weightL1Measure k)) (k : ℕ) :
    MemLp (timeDerivSymbol f) 1 (weightL1Measure k) := by
  obtain ⟨Φ, -, hΦ⟩ := exists_timeDeriv_map k
  obtain ⟨h, -⟩ := hΦ f (hf (k + 2)) (hf (k + 1))
  exact h

theorem integrable_lapSymbol {f : Space → Coef} (hf : MemLp f 1 (weightL1Measure 2)) :
    Integrable (sspSymbol f) := by
  obtain ⟨L, hL⟩ := exists_clm_mulNormSq 0
  obtain ⟨h, -⟩ := hL f hf
  exact integrable_of_memLp_weight (k := 0) h

theorem single_ne_zero : EuclideanSpace.single (0 : Fin 3) (1 : ℂ) ≠ 0 := by
  intro h0
  have := congrArg (fun v : Coef => v (0 : Fin 3)) h0
  simp at this

theorem integrable_pressure {f : Space → Coef} (hf : ∀ k, MemLp f 1 (weightL1Measure k))
    (hs : IsSolenoidalSymbol f) : Integrable (pressureSymbol f) :=
  (integrable_smul_const single_ne_zero).1
    (integrable_of_memLp_weight (memLp_pressureSymbol_single hf hs 0))

theorem fourierInv_smul_const (g : Space → ℂ) (v : Coef) (x : Space) :
    𝓕⁻ (fun ξ => g ξ • v) x = 𝓕⁻ g x • v := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_smul, smul_eq_mul]
  exact integral_smul_const _ _

def reFirst : Coef →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj (0 : Fin 3) : Coef →L[ℂ] ℂ).restrictScalars ℝ)

theorem physScalar_eq_reFirst (g : Space → ℂ) (x : Space) :
    physScalar g x = reFirst (𝓕⁻ (fun ξ => g ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) x) := by
  rw [fourierInv_smul_const]
  simp [reFirst, physScalar]

variable {a b : ℝ} {F : ℝ → Space → Coef}

/-- A curve of symbols `F` with the derivative `timeDerivSymbol (F t)` in every weighted `L¹` space
is `n` times continuously differentiable in each of them. Precisely, let `a < b`, let `F t` be
integrable for every `weightL1Measure k`, and let `τ ↦ toWeightL1 k (F τ)` have the derivative
`toWeightL1 k (timeDerivSymbol (F t))` within `[a, b]`, for all `k` and all `t` in `[a, b]`. Then
`τ ↦ toWeightL1 k (F τ)` is `n` times continuously differentiable on `[a, b]`, for all `n` and `k`.
-/
theorem contDiffOn_weighted (hab : a < b)
    (hm : ∀ t ∈ Icc a b, ∀ k, MemLp (F t) 1 (weightL1Measure k))
    (hd : ∀ k, ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ => toWeightL1 k (F τ))
      (toWeightL1 k (timeDerivSymbol (F t))) (Icc a b) t) (n k : ℕ) :
    ContDiffOn ℝ n (fun τ => toWeightL1 k (F τ)) (Icc a b) := by
  induction n generalizing k with
  | zero => exact contDiffOn_zero.mpr fun t ht => (hd k t ht).continuousWithinAt
  | succ n ih =>
    obtain ⟨Φ, hΦ, hΦe⟩ := exists_timeDeriv_map k
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    refine ⟨fun t ht => (hd k t ht).differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    refine ((hΦ n).comp_contDiffOn ((ih (k + 2)).prodMk (ih (k + 1)))).congr fun t ht => ?_
    obtain ⟨h, eh⟩ := hΦe (F t) (hm t ht (k + 2)) (hm t ht (k + 1))
    rw [(hd k t ht).derivWithin (uniqueDiffOn_Icc hab t ht), Breakdown.SmoothFlow.toWeightL1_eq_toLp h,
      Function.comp_apply, Breakdown.SmoothFlow.toWeightL1_eq_toLp (hm t ht (k + 2)),
      Breakdown.SmoothFlow.toWeightL1_eq_toLp (hm t ht (k + 1)), eh]

/-- If a curve of solenoidal symbols `F` has the derivative `timeDerivSymbol (F t)` in every
weighted `L¹` space, its pressure symbol is smooth in time there. Precisely, let `a < b` and, for
all `k` and all `t` in `[a, b]`, let `F t` satisfy `IsSolenoidalSymbol`, be integrable for
`weightL1Measure k`, and let `τ ↦ toWeightL1 k (F τ)` have the derivative
`toWeightL1 k (timeDerivSymbol (F t))` within `[a, b]`. Then `τ ↦ toWeightL1 k (fun ξ =>
pressureSymbol (F τ) ξ • EuclideanSpace.single 0 1)` is `n` times continuously differentiable on
`[a, b]`, for all `n` and `k`. -/
theorem contDiffOn_pressureSingle (hab : a < b)
    (hm : ∀ t ∈ Icc a b, ∀ k, MemLp (F t) 1 (weightL1Measure k))
    (hsol : ∀ t ∈ Icc a b, IsSolenoidalSymbol (F t))
    (hd : ∀ k, ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ => toWeightL1 k (F τ))
      (toWeightL1 k (timeDerivSymbol (F t))) (Icc a b) t) (n k : ℕ) :
    ContDiffOn ℝ n (fun τ => toWeightL1 k
      (fun ξ => pressureSymbol (F τ) ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ))) (Icc a b) := by
  obtain ⟨B, hB⟩ : ∃ B : Lp Coef 1 (weightL1Measure k) →L[ℝ] Lp Coef 1 (weightL1Measure k) →L[ℝ]
        Lp Coef 1 (weightL1Measure k),
      ∀ (f g : Space → Coef) (hf : MemLp f 1 (weightL1Measure k)) (hg : MemLp g 1 (weightL1Measure k)),
        ∃ h : MemLp (fun ξ => pressureBilinSymbol f g ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) 1
          (weightL1Measure k), B (hf.toLp f) (hg.toLp g) = h.toLp _ := exists_bilin_pressureSingle k
  have hc := contDiffOn_weighted hab hm hd n k
  refine (B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hc.prodMk hc)).congr fun t ht => ?_
  have hp := memLp_pressureSymbol_single (hm t ht) (hsol t ht) k
  obtain ⟨h, eh⟩ := hB (F t) (F t) (hm t ht k) (hm t ht k)
  have hae : (fun ξ => pressureSymbol (F t) ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ))
      =ᵐ[weightL1Measure k]
      (fun ξ => pressureBilinSymbol (F t) (F t) ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) := by
    refine (weight_ac_volume k).ae_le ?_
    filter_upwards [PressureSingle.Internal.pressureSymbol_ae_eq (hm t ht 1) (hsol t ht)] with ξ hξ
    rw [hξ]
  rw [Breakdown.SmoothFlow.toWeightL1_eq_toLp hp, Function.comp_apply, Breakdown.SmoothFlow.toWeightL1_eq_toLp (hm t ht k)]
  exact (MemLp.toLp_congr hp h hae).trans eh.symm

end Internal.FourierSolution

open Internal.FourierSolution in
/-- A curve of symbols with a time derivative in every weighted `L¹` space gives a classical
solution. For `a < b` and solenoidal `F t` in all weighted spaces, with the derivative
`timeDerivSymbol (F t)` on `[a, b]`, the fields `physField (F t)` and
`physScalar (pressureSymbol (F t))` are smooth on `[a, b] × ℝ³`, the momentum equation holds for
`a < t < b`, and the velocity is divergence free. The proof gets the smoothness of the curve from
`contDiffOn_weighted` and `contDiffOn_pressureSingle`, passes to physical space with
`contDiffOn_freqTrInv_curve`, and reads the equation from `timeDerivSymbol_add_advectionSymbol`. -/
theorem wienerSolution_holds : WienerSolution := by
  intro F a b hab hF hd
  have hm : ∀ t ∈ Icc a b, ∀ k, MemLp (F t) 1 (weightL1Measure k) := fun t ht => (hF t ht).2
  have hsol : ∀ t ∈ Icc a b, IsSolenoidalSymbol (F t) := fun t ht => (hF t ht).1
  have hT0 : 0 < b - a := sub_pos.2 hab
  have hmap : MapsTo (fun τ : ℝ => τ + a) (Icc 0 (b - a)) (Icc a b) := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hshift : MapsTo (fun z : ℝ × Space => (z.1 - a, z.2)) (Icc a b ×ˢ univ)
      (Icc 0 (b - a) ×ˢ univ) := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, mem_univ _⟩
  have hsm : ContDiff ℝ ∞ (fun z : ℝ × Space => (z.1 - a, z.2)) := by fun_prop
  have key : ∀ c : ℝ → Space → Coef, (∀ t ∈ Icc a b, ∀ k, MemLp (c t) 1 (weightL1Measure k)) →
      (∀ k n : ℕ, ContDiffOn ℝ n (fun τ => toWeightL1 k (c τ)) (Icc a b)) →
      ContDiffOn ℝ ∞ (fun z : ℝ × Space => 𝓕⁻ (c z.1) z.2) (Icc a b ×ˢ univ) := by
    intro c hcm hcc
    have h := contDiffOn_freqTrInv_curve hT0 (c := fun τ => c (τ + a))
      (fun t ht k => hcm _ (hmap ht) k)
      (fun k n => (hcc k n).comp (by fun_prop : ContDiff ℝ n (fun τ : ℝ => τ + a)).contDiffOn hmap)
    refine (h.comp hsm.contDiffOn hshift).congr fun z _ => ?_
    simp only [Function.comp_apply, sub_add_cancel]
  have hcurve : ∀ k n : ℕ, ContDiffOn ℝ n (fun τ => toWeightL1 k (F τ)) (Icc a b) :=
    fun k n => contDiffOn_weighted hab hm hd n k
  refine ⟨realVec.contDiff.comp_contDiffOn (key F hm hcurve), ?_, ?_, ?_⟩
  · have h := key (fun τ ξ => pressureSymbol (F τ) ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ))
      (fun t ht k => memLp_pressureSymbol_single (hm t ht) (hsol t ht) k)
      (fun k n => contDiffOn_pressureSingle hab hm hsol hd n k)
    refine (reFirst.contDiff.comp_contDiffOn h).congr fun z _ => ?_
    exact physScalar_eq_reFirst _ _
  · intro t ht x
    have htc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hta : t - a ∈ Ioo 0 (b - a) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmd := memLp_timeDeriv (hm t htc) 0
    have hc0 : HasDerivWithinAt (fun τ => toWeightL1 0 (F (τ + a)))
        (toWeightL1 0 (timeDerivSymbol (F t))) (Icc 0 (b - a)) (t - a) := by
      have hh : HasDerivWithinAt (fun τ : ℝ => τ + a) 1 (Icc 0 (b - a)) (t - a) :=
        ((hasDerivAt_id _).add_const a).hasDerivWithinAt
      have := (hd 0 t htc).scomp_of_eq (t - a) hh hmap (by simp)
      rwa [one_smul] at this
    have h1 := hasDerivAt_freqTrInv_curve (c := fun τ => F (τ + a)) hta
      (fun τ hτ => hm _ (hmap hτ) 0) hmd hc0 x
    have h2 := (realVec.hasFDerivAt.comp_hasDerivAt (t - a) h1).comp_sub_const t a
    have e : (fun τ => physField (F τ) x) =
        fun τ => (realVec ∘ fun σ => 𝓕⁻ (F (σ + a)) x) (τ - a) := by
      funext τ
      simp only [Function.comp_apply, sub_add_cancel, physField]
    rw [e]
    refine h2.congr_deriv ?_
    have hA := integrable_of_memLp_weight (memLp_advectionSymbol (hm t htc) 0)
    have hL := integrable_lapSymbol (hm t htc 2)
    have hTd := integrable_of_memLp_weight hmd
    have hdecomp : ∀ ξ, gradPressureSymbol (F t) ξ =
        sspSymbol (F t) ξ - timeDerivSymbol (F t) ξ - advectionSymbol (F t) ξ := fun ξ => by
      rw [sub_sub, timeDerivSymbol_add_advectionSymbol]
      abel
    have hG : Integrable (gradPressureSymbol (F t)) :=
      ((hL.sub hTd).sub hA).congr (Eventually.of_forall fun ξ => (hdecomp ξ).symm)
    have hP := integrable_pressure (hm t htc) (hsol t htc)
    have hPf : Integrable (fun ξ => pressureSymbol (F t) ξ • freqVec ξ) := by
      refine (hG.smul (2 * (π : ℂ) * Complex.I)⁻¹).congr (Eventually.of_forall fun ξ => ?_)
      simp only [Pi.smul_apply, gradPressureSymbol, smul_smul]
      rw [← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_mul]
    have e2 : timeDerivSymbol (F t) =
        fun ξ => (sspSymbol (F t) ξ - gradPressureSymbol (F t) ξ) - advectionSymbol (F t) ξ := by
      funext ξ
      rw [hdecomp ξ]
      abel
    have s1 := physField_sub (f := fun ξ => sspSymbol (F t) ξ - gradPressureSymbol (F t) ξ)
      (g := advectionSymbol (F t)) (hL.sub hG) hA x
    have s2 := physField_sub (f := sspSymbol (F t)) (g := gradPressureSymbol (F t)) hL hG x
    beta_reduce at s1
    show physField (timeDerivSymbol (F t)) x = _
    rw [sumSecondPartialsAt_physField (hm t htc 2) x, advectionAt_physField (hm t htc) (hsol t htc) x,
      gradientAt_physScalar hP hPf x, e2, s1, s2, sub_right_comm]
    rfl
  · intro t ht x
    exact divergenceAt_physField (hm t ht 1) (fun ξ => (hsol t ht ξ).1) x

end Breakdown.FarField
