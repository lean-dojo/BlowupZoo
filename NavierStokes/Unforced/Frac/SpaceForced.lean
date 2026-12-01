/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpace
public import NavierStokes.Unforced.Uniqueness.PressureMollifyAux2
public import NavierStokes.Unforced.Uniqueness.LocalEnergyAuxTime
import PDE.Analysis.Calculus.SpaceTime.TimeFirst

/-!
# The fractional dissipation of a smooth solution of bounded energy is an admissible force

## Motivation

The pressure analysis of the uniqueness proof is written for the equations
`∂ₜv + (v·∇)v + F = -∇q` with a force `F` that satisfies four conditions. This module shows
that `F(t) = (-Δ)^α v(t)` satisfies them when `v` is a smooth solution of the fractional
equations with bounded energy. It serves the uniqueness of smooth solutions in the analogue
with fractional dissipation on `ℝ³` (question `unforced`).

## The idea

The four conditions on the force are: it is smooth at each time `0 < t < T`; it is
divergence free; its pairings with test fields are continuous in time; and its pairings with
the mollification of a test field at the scale `ρ` are small for large `ρ`, uniformly in
time. Smoothness follows from the equation, which writes `(-Δ)^α v` as
`-∇q - ∂ₜv - (v·∇)v`. For the other three the operator is moved to the test field by the
symmetry against smooth fields with compact support. Zero divergence then follows from the
weak statement `∫ (-Δ)^α v · ∇ξ = 0` and a density argument. Continuity in time and smallness
after mollification are the two statements about `(-Δ)^α` of test fields paired with fields
of bounded energy.

## Main results

* **all** `Breakdown.fracForced_of`: `SymmetryCompactStatement`,
  `FracWeakSolenoidalStatement`, `FracWeakContinuityStatement` and
  `FracMollifyPairingStatement` imply `FracForcedStatement`: for `1 < α < 3/2`, if
  `FracSolutionOn α T v q` and `v` has bounded energy on `[0, T]`, then
  `IsForcedSolutionOn T v q (fun t => fractionalPowerAt α (v t))`. The hypothesis
  `RemainderIntegrableStatement` of the theorem is not used.
* **general lemma** `Breakdown.FracInternal.Forced.divergence_eq_zero_of_weak`: a smooth field `ψ`
  with `∫ ⟨ψ, ∇ξ⟩ = 0` for all test functions `ξ` is divergence free.
* **general lemma** `Breakdown.FracInternal.Forced.integral_inner_gradient_test`: for a smooth `ψ`
  and a test function `ξ`, `∫ ⟨ψ, ∇ξ⟩ = -∫ (div ψ) ξ`.

The other 3 public declarations say that the time derivative of a smooth family, the
gradient of a smooth function and the advection term of a smooth field are smooth.

## Relations

The propositions and `Breakdown.IsForcedSolutionOn` are defined in
`NavierStokes.Unforced.Frac.StSpace`. The module uses
`NavierStokes.Unforced.Uniqueness.PressureMollifyAux2` and
`NavierStokes.Unforced.Uniqueness.LocalEnergyAuxTime`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports` (`Breakdown.FracInternal.SpaceAssembly.forced`).

The module uses the shared lemma `Breakdown.memLp_of_energy` of
`NavierStokes.Unforced.Space.Measure`.

## What stays open

The four statements are hypotheses here; `Breakdown.symmetryCompact`,
`Breakdown.fracWeakSolenoidal_of`, `Breakdown.fracWeakContinuity_of` and
`Breakdown.fracMollifyPairing` prove them.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FracInternal.Forced

open Breakdown.Internal.PressureMollify

theorem contDiff_timeDeriv {T : ℝ} {f : ℝ → Space → Space}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Space => f z.1 z.2) (Icc 0 T ×ˢ univ)) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (fun x => deriv (fun τ => f τ x) t) := by
  have hU : IsOpen (Ioo 0 T ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (fun z : ℝ × Space => f z.1 z.2)) (Ioo 0 T ×ˢ univ) :=
    (hf.mono (prod_mono Ioo_subset_Icc_self subset_rfl)).fderiv_of_isOpen hU (by simp)
  have h3 : ContDiffOn ℝ ∞
      ((fderiv ℝ (fun z : ℝ × Space => f z.1 z.2)) ∘ fun x : Space => (t, x)) univ :=
    h1.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht, mem_univ x⟩)
  have h2 : ContDiff ℝ ∞
      (fun x : Space => fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) (t, x) (1, 0)) :=
    (contDiffOn_univ.1 h3).clm_apply contDiff_const
  have e : (fun x => deriv (fun τ => f τ x) t) =
      fun x => fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) (t, x) (1, 0) := by
    funext x
    exact (Internal.CutoffEnergy.hasDerivAt_slice_time hf ht x).deriv
  rw [e]
  exact h2

theorem contDiff_advection {w : Space → Space} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (advectionAt w) := by
  show ContDiff ℝ ∞ (fun x => fderiv ℝ w x (w x))
  exact (contDiff_infty_iff_fderiv.1 hw).2.clm_apply hw

theorem integral_inner_gradient_test {ψ : Space → Space} (hψ : ContDiff ℝ ∞ ψ)
    {ξ : Space → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hc : HasCompactSupport ξ) :
    ∫ x, inner ℝ (ψ x) (gradientAt ξ x) = -∫ x, divergenceAt ψ x * ξ x := by
  have hI : ∀ i : Fin 3, Integrable (fun x => ψ x i * fderiv ℝ ξ x (unitVector i)) := fun i =>
    ((coord_smooth hψ i).continuous.mul (smooth_dir_scalar hξ _).continuous
      ).integrable_of_hasCompactSupport
      ((Breakdown.FundSol.hasCompactSupport_fderiv_apply hc _).mul_left (f := fun x => ψ x i))
  have hJ : ∀ i : Fin 3, Integrable
      (fun x => fderiv ℝ (fun y => ψ y i) x (unitVector i) * ξ x) := fun i =>
    ((smooth_dir_scalar (coord_smooth hψ i) _).continuous.mul hξ.continuous
      ).integrable_of_hasCompactSupport
      (hc.mul_left (f := fun x => fderiv ℝ (fun y => ψ y i) x (unitVector i)))
  have e1 : (fun x => inner ℝ (ψ x) (gradientAt ξ x)) =
      fun x => ∑ i : Fin 3, ψ x i * fderiv ℝ ξ x (unitVector i) := by
    funext x
    rw [real_inner_comm, inner_gradientAt]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e2 : (fun x => divergenceAt ψ x * ξ x) =
      fun x => ∑ i : Fin 3, fderiv ℝ (fun y => ψ y i) x (unitVector i) * ξ x := by
    funext x
    simp only [divergenceAt, Finset.sum_mul, coord_dir hψ]
  rw [e1, e2, integral_finsetSum _ (fun i _ => hI i), integral_finsetSum _ (fun i _ => hJ i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    integral_mul_fderiv (coord_smooth hψ i) hξ hc (unitVector i)

theorem divergence_eq_zero_of_weak {ψ : Space → Space} (hψ : ContDiff ℝ ∞ ψ)
    (h : ∀ ξ : Space → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      ∫ x, inner ℝ (ψ x) (gradientAt ξ x) = 0) (x : Space) : divergenceAt ψ x = 0 := by
  have hcont : Continuous (divergenceAt ψ) := (contDiff_divergence_field hψ).continuous
  have hae : ∀ᵐ y ∂(volume : Measure Space), divergenceAt ψ y = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable
      fun ξ hξ hc => ?_
    have h1 := integral_inner_gradient_test hψ hξ hc
    rw [h ξ hξ hc] at h1
    have e : (fun y => ξ y • divergenceAt ψ y) = fun y => divergenceAt ψ y * ξ y := by
      funext y
      rw [smul_eq_mul, mul_comm]
    rw [e]
    linarith
  have hfun : divergenceAt ψ = fun _ => (0 : ℝ) :=
    (hcont.ae_eq_iff_eq (μ := volume) continuous_const).1 hae
  exact congrFun hfun x

end Breakdown.FracInternal.Forced

namespace Breakdown

open FracInternal.Forced

theorem fracForced_of (h1 : SymmetryCompactStatement) (h2 : FracWeakSolenoidalStatement)
    (h3 : FracWeakContinuityStatement) (h4 : FracMollifyPairingStatement)
    (_h5 : RemainderIntegrableStatement) : FracForcedStatement := by
  intro α hα1 hα2 T v q hs hE
  obtain ⟨A, hA⟩ := hE
  have hsl : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (v t) := fun t ht =>
    ContDiffOn.contDiff_prodMk_right hs.smooth_velocity ht
  have hL : ∀ t ∈ Icc 0 T, MemLp (v t) 2 volume := fun t ht =>
    memLp_of_energy (hsl t ht).continuous (hA t ht)
  have hsym : ∀ t ∈ Icc 0 T, ∀ φ : Space → Space, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, inner ℝ (fractionalPowerAt α (v t) x) (φ x) =
        ∫ x, inner ℝ (v t x) (fractionalPowerAt α φ x) := fun t ht φ hφ hc =>
    (h1 α hα1 hα2 (v t) φ (hsl t ht) (Or.inl (hL t ht)) hφ hc).2.2
  have hF : ∀ t ∈ Ioo 0 T, fractionalPowerAt α (v t) =
      fun x => -gradientAt (q t) x - deriv (fun τ => v τ x) t - advectionAt (v t) x := by
    intro t ht
    funext x
    rw [← hs.momentum t ht x]
    abel
  have hFs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fractionalPowerAt α (v t)) := by
    intro t ht
    rw [hF t ht]
    have hq := gradient_contDiff
      (ContDiffOn.contDiff_prodMk_right hs.smooth_pressure (Ioo_subset_Icc_self ht))
    exact (hq.neg.sub (contDiff_timeDeriv hs.smooth_velocity ht)).sub
      (contDiff_advection (hsl t (Ioo_subset_Icc_self ht)))
  refine ⟨hs.smooth_velocity, hs.smooth_pressure, hs.momentum, hs.incompressible, hFs, ?_, ?_, ?_⟩
  · intro t ht x
    have htc := Ioo_subset_Icc_self ht
    exact divergence_eq_zero_of_weak (hFs t ht) (fun ξ hξ hc =>
      h2 α hα1 hα2 (v t) (hsl t htc) (hL t htc) (hs.incompressible t htc) ξ hξ hc) x
  · intro ϕ hϕ hc
    exact (h3 α hα1 hα2 T v hs.smooth_velocity ⟨A, hA⟩ ϕ hϕ hc).congr fun t ht =>
      hsym t ht ϕ hϕ hc
  · intro ϕ hϕ hc ε hε
    obtain ⟨ρ₀, hρ₀⟩ := h4 α hα1 hα2 ϕ hϕ hc A ε hε
    refine ⟨max ρ₀ 1, fun ρ hρ t ht => ?_⟩
    have hρpos : 0 < ρ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hρ)
    have htc := Ioo_subset_Icc_self ht
    rw [hsym t htc _ (Internal.PressureMollify.contDiff_mollify ρ hϕ hc)
      (Internal.PressureMollify.hasCompactSupport_mollify hρpos hc)]
    exact hρ₀ ρ ((le_max_left _ _).trans hρ) (v t) (hsl t htc).continuous (hA t htc)

end Breakdown
