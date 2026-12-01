/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.HeldStateLimitBParts
public import NavierStokes.Unforced.Frac.DefsLemmas
public import NavierStokes.Unforced.FracCert.DefsLemmas

/-!
# The drift field of a weak limit of second order fields is square integrable

## Motivation

Along a sequence of parameters the held solutions of the steady certificate converge only
weakly. The limit must again be a state of the linear problem, so its drift field must be
in `L²`. This module proves that, the proposition `DriftWeakLimitStatement`. It serves the
analogue with fractional dissipation of the step "a certificate gives a weak profile"
(question `unforced`); the cell layer of the unforced equations also reaches it.

## The idea

The fields `uₙ` are controlled through `|y|⁻¹ uₙ`, which converges weakly in `L²` to some
`w₀`; the limit field is `|y| w₀`. The gradients converge weakly in `L²`, the rotation
rates `aₙ` converge to `a₀`, and the drift fields converge weakly in `L²` to some `D₀`.
Against a continuous field `g` of compact support the pairing with a drift field is a sum
of pairings of `uₙ` and of the columns of `Gₙ` with continuous fields of compact support
(`g`, its axial turn, and `g` times the coordinates). Each of them converges. So `D₀` and
the drift field of the limit have the same pairing with every such `g`, hence they agree
almost everywhere, and `D₀` is in `L²`.

## Main results

* **all** `Breakdown.SteadyCert.driftWeakLimit_holds`: the proposition
  `DriftWeakLimitStatement`: let `1 < α < 5/4`, `aₙ → a₀`, `(uₙ, Gₙ, Hₙ)` second order
  fields with drift fields in `L²` and `|y|⁻¹ uₙ` in `L²`, and `(|y| w₀, G₀, H₀)` a second
  order field. If the columns of `Gₙ`, the fields `|y|⁻¹ uₙ` and the drift fields converge
  weakly in `L²` to the columns of `G₀`, to `w₀` and to some `D₀` in `L²`, then
  `driftField α a₀ (|y| w₀) G₀` is in `L²`. No hypothesis.
* **all** `Breakdown.SteadyCert.Internal.DriftWeakLimit.drift_int`: the pairing of a drift
  field with a continuous field `g` of compact support, written as a sum of pairings of
  `v` and of the columns of the gradient with fields built from `g`.
* **all** `Breakdown.SteadyCert.Internal.DriftWeakLimit.vel_tendsto`: if `|y|⁻¹ uₙ`
  converges weakly in `L²` to `w₀`, then `∫ uₙ·h → ∫ |y| w₀·h` for every continuous `h` of
  compact support.
* **definition** `Breakdown.SteadyCert.Internal.DriftWeakLimit.IsBumpField`: a continuous
  field of compact support.
* and 17 further declarations: rules for such fields, local integrability of a second order
  field and of the columns of its gradient, and the axial turn as a linear map
  `Breakdown.SteadyCert.Internal.DriftWeakLimit.turnL`.

## Relations

`Breakdown.SteadyCert.DriftWeakLimitStatement` is defined in
`NavierStokes.Unforced.FracCert.HeldStateLimitBParts`.
`NavierStokes.Unforced.FracCert.HeldStateLimitBExports` passes the result to the proof of
`Breakdown.SteadyCert.heldStateLimit_b`. The modules
`NavierStokes.Unforced.FracCell.ReductionLossRotationLeaves`,
`NavierStokes.Unforced.FracCell.ReductionLossRowModeGradientParts` and
`NavierStokes.Unforced.FracCell.RowTurnPair` use the lemmas on the axial turn.

## What stays open

Nothing: the statement is proved without hypotheses. The weak convergences are hypotheses
of the statement; the modules `FracCert.HeldStateLimitB*` supply them.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown

namespace SteadyCert

namespace Internal.DriftWeakLimit

def IsBumpField (h : Space → Space) : Prop := Continuous h ∧ HasCompactSupport h

def turnL : Space →L[ℝ] Space :=
  (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).smulRight (-unitVector 0) +
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).smulRight (unitVector 1)

theorem turnL_apply (y : Space) : turnL y = axialTurn y := by
  ext i
  fin_cases i <;> simp [turnL, axialTurn, unitVector]

theorem bump_memLp {h : Space → Space} (hh : IsBumpField h) : MemLp h 2 volume :=
  hh.1.memLp_of_hasCompactSupport hh.2

theorem bump_smul {c : Space → ℝ} (hc : Continuous c) {h : Space → Space} (hh : IsBumpField h) :
    IsBumpField (fun y => c y • h y) :=
by
  refine ⟨hc.smul hh.1, hh.2.mono ?_⟩
  intro y hy
  rw [Function.mem_support] at hy ⊢
  intro h0
  exact hy (by rw [h0, smul_zero])

theorem bump_const {φ : Space → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) (c : Space) :
    IsBumpField (fun y => φ y • c) := by
  refine ⟨hφ.smul continuous_const, hs.mono ?_⟩
  intro y hy
  rw [Function.mem_support] at hy ⊢
  intro h0
  exact hy (by rw [h0, zero_smul])

theorem bump_turn {h : Space → Space} (hh : IsBumpField h) : IsBumpField (fun y => axialTurn (h y)) :=
by
  refine ⟨continuous_axialTurn.comp hh.1, hh.2.mono ?_⟩
  intro y hy
  rw [Function.mem_support] at hy ⊢
  intro h0
  exact hy (by rw [h0, turn_zero'])

theorem pair_int {f h : Space → Space} (hf : LocallyIntegrable f volume) (hh : IsBumpField h) :
    Integrable (fun y => inner ℝ (f y) (h y)) := by
  have hI : Integrable (fun y => ‖h y‖ • f y) :=
    hf.integrable_smul_left_of_hasCompactSupport hh.1.norm hh.2.norm
  refine hI.norm.mono' (hf.aestronglyMeasurable.inner hh.1.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_smul, norm_norm, mul_comm]
  exact norm_inner_le_norm _ _

theorem drift_pair (α a : ℝ) (v : Space → Space) (A : Space → (Space →L[ℝ] Space)) (g : Space → Space)
    (y : Space) :
    inner ℝ (driftField α a v A y) (g y) =
      inner ℝ (v y) ((1 - 1 / (2 * α)) • g y) + a * inner ℝ (v y) (axialTurn (g y)) +
        ∑ k : Fin 3, (inner ℝ (A y (unitVector k)) ((1 / (2 * α) * y k) • g y) +
          a * inner ℝ (A y (unitVector k)) ((axialTurn y) k • g y)) := by
  have h1 := clm_expand (A y) y
  have h2 := clm_expand (A y) (axialTurn y)
  rw [driftField, h1, h2]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    inner_axialTurn, Fin.sum_univ_three]
  ring

theorem drift_int (α a : ℝ) {v : Space → Space} {A : Space → (Space →L[ℝ] Space)}
    (hv : LocallyIntegrable v volume) (hA : ∀ k, LocallyIntegrable (fun y => A y (unitVector k)) volume)
    {g : Space → Space} (hg : IsBumpField g) :
    ∫ y, inner ℝ (driftField α a v A y) (g y) =
      (∫ y, inner ℝ (v y) ((1 - 1 / (2 * α)) • g y)) + a * (∫ y, inner ℝ (v y) (axialTurn (g y))) +
        ∑ k : Fin 3, ((∫ y, inner ℝ (A y (unitVector k)) ((1 / (2 * α) * y k) • g y)) +
          a * (∫ y, inner ℝ (A y (unitVector k)) ((axialTurn y) k • g y))) := by
  have t0 : IsBumpField (fun y => (1 - 1 / (2 * α)) • g y) := bump_smul continuous_const hg
  have t1 : IsBumpField (fun y => axialTurn (g y)) := bump_turn hg
  have t2 : ∀ k : Fin 3, IsBumpField (fun y => (1 / (2 * α) * y k) • g y) :=
    fun k => bump_smul (continuous_const.mul (continuous_coord k)) hg
  have t3 : ∀ k : Fin 3, IsBumpField (fun y => (axialTurn y) k • g y) :=
    fun k => bump_smul ((continuous_coord k).comp continuous_axialTurn) hg
  have i0 := pair_int hv t0
  have i1 := pair_int hv t1
  have i2 := fun k => pair_int (hA k) (t2 k)
  have i3 := fun k => pair_int (hA k) (t3 k)
  have j01 : Integrable (fun y => inner ℝ (v y) ((1 - 1 / (2 * α)) • g y) +
      a * inner ℝ (v y) (axialTurn (g y))) := i0.add (i1.const_mul a)
  have jk : ∀ k : Fin 3, Integrable (fun y => inner ℝ (A y (unitVector k)) ((1 / (2 * α) * y k) • g y) +
      a * inner ℝ (A y (unitVector k)) ((axialTurn y) k • g y)) := fun k => (i2 k).add ((i3 k).const_mul a)
  have js : Integrable (fun y => ∑ k : Fin 3, (inner ℝ (A y (unitVector k)) ((1 / (2 * α) * y k) • g y) +
      a * inner ℝ (A y (unitVector k)) ((axialTurn y) k • g y))) := integrable_finsetSum _ fun k _ => jk k
  simp_rw [drift_pair]
  rw [integral_add j01 js, integral_add i0 (i1.const_mul a), integral_const_mul,
    integral_finsetSum _ fun k _ => jk k]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_add (i2 k) ((i3 k).const_mul a), integral_const_mul]

theorem vel_tendsto {u : ℕ → Space → Space} {w₀ : Space → Space}
    (hw : ∀ g : Space → Space, MemLp g 2 volume →
      Tendsto (fun n => ∫ y, inner ℝ (‖y‖⁻¹ • u n y) (g y)) atTop (𝓝 (∫ y, inner ℝ (w₀ y) (g y))))
    {h : Space → Space} (hh : IsBumpField h) :
    Tendsto (fun n => ∫ y, inner ℝ (u n y) (h y)) atTop (𝓝 (∫ y, inner ℝ (‖y‖ • w₀ y) (h y))) := by
  have hb : IsBumpField (fun y => ‖y‖ • h y) := bump_smul continuous_norm hh
  have h0 : ∀ᵐ y ∂(volume : Measure Space), y ≠ 0 := by
    have : (volume : Measure Space) {(0 : Space)} = 0 := measure_singleton 0
    filter_upwards [compl_mem_ae_iff.2 this] with y hy
    exact hy
  have e1 : ∀ n, ∫ y, inner ℝ (‖y‖⁻¹ • u n y) (‖y‖ • h y) = ∫ y, inner ℝ (u n y) (h y) := by
    intro n
    refine integral_congr_ae ?_
    filter_upwards [h0] with y hy
    have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have e2 : ∫ y, inner ℝ (‖y‖ • w₀ y) (h y) = ∫ y, inner ℝ (w₀ y) (‖y‖ • h y) := by
    congr 1
    funext y
    rw [real_inner_smul_left, real_inner_smul_right]
  rw [e2]
  exact (hw _ (bump_memLp hb)).congr e1

end Internal.DriftWeakLimit

open Internal.DriftWeakLimit in
theorem driftWeakLimit_holds : DriftWeakLimitStatement := by
  intro α hα1 hα2 m a a₀ u G H w₀ G₀ H₀ D₀ ha hs hs₀ hD hw hD₀ hG hwl hDl
  have hv0 : LocallyIntegrable (fun y => ‖y‖ • w₀ y) volume := vel_li hs₀
  have hA0 : ∀ k, LocallyIntegrable (fun y => G₀ y (unitVector k)) volume := col_li hs₀
  have hpair : ∀ g, IsBumpField g → ∫ y, inner ℝ (D₀ y) (g y) =
      ∫ y, inner ℝ (driftField α a₀ (fun y => ‖y‖ • w₀ y) G₀ y) (g y) := by
    intro g hg
    have t0 : IsBumpField (fun y => (1 - 1 / (2 * α)) • g y) := bump_smul continuous_const hg
    have t1 : IsBumpField (fun y => axialTurn (g y)) := bump_turn hg
    have t2 : ∀ k : Fin 3, IsBumpField (fun y => (1 / (2 * α) * y k) • g y) :=
      fun k => bump_smul (continuous_const.mul (continuous_coord k)) hg
    have t3 : ∀ k : Fin 3, IsBumpField (fun y => (axialTurn y) k • g y) :=
      fun k => bump_smul ((continuous_coord k).comp continuous_axialTurn) hg
    have lim : Tendsto (fun n => ∫ y, inner ℝ (driftField α (a n) (u n) (G n) y) (g y)) atTop
        (𝓝 (∫ y, inner ℝ (driftField α a₀ (fun y => ‖y‖ • w₀ y) G₀ y) (g y))) := by
      rw [drift_int α a₀ hv0 hA0 hg]
      refine Tendsto.congr (fun n => (drift_int α (a n) (vel_li (hs n)) (col_li (hs n)) hg).symm) ?_
      refine ((vel_tendsto hwl t0).add (ha.mul (vel_tendsto hwl t1))).add
        (tendsto_finsetSum _ fun k _ => ?_)
      exact (hG k _ (bump_memLp (t2 k))).add (ha.mul (hG k _ (bump_memLp (t3 k))))
    exact tendsto_nhds_unique (hDl g (bump_memLp hg)) lim
  have hE : LocallyIntegrable (driftField α a₀ (fun y => ‖y‖ • w₀ y) G₀) volume := by
    have hsum : ∀ x : Space → Space, Continuous x → LocallyIntegrable (fun y => G₀ y (x y)) volume := by
      intro x hx
      have e : (fun y => G₀ y (x y)) = fun y => ∑ k : Fin 3, x y k • G₀ y (unitVector k) :=
        funext fun y => clm_expand (G₀ y) (x y)
      rw [e]
      exact locallyIntegrable_finsetSum _ fun k _ => (hA0 k).continuous_smul ((continuous_coord k).comp hx)
    have hturn : LocallyIntegrable (fun y => axialTurn (‖y‖ • w₀ y)) volume := by
      have h1 := locallyIntegrableOn_univ.1 (turnL.locallyIntegrableOn_comp (hv0.locallyIntegrableOn Set.univ))
      have e : (⇑turnL ∘ fun y => ‖y‖ • w₀ y) = fun y => axialTurn (‖y‖ • w₀ y) :=
        funext fun y => turnL_apply _
      rw [e] at h1
      exact h1
    have e : driftField α a₀ (fun y => ‖y‖ • w₀ y) G₀ = fun y => (1 - 1 / (2 * α)) • (‖y‖ • w₀ y) +
        (1 / (2 * α)) • G₀ y y + a₀ • (G₀ y (axialTurn y) - axialTurn (‖y‖ • w₀ y)) := rfl
    rw [e]
    exact ((hv0.smul (1 - 1 / (2 * α))).add ((hsum id continuous_id).smul (1 / (2 * α)))).add
      (((hsum axialTurn continuous_axialTurn).sub hturn).smul a₀)
  have hDli : LocallyIntegrable D₀ volume := hD₀.locallyIntegrable (by norm_num)
  have key : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ y, φ y • driftField α a₀ (fun y => ‖y‖ • w₀ y) G₀ y = ∫ y, φ y • D₀ y := by
    intro φ hφ hφs
    refine ext_inner_left ℝ fun c => ?_
    rw [← integral_inner (hE.integrable_smul_left_of_hasCompactSupport hφ.continuous hφs) c,
      ← integral_inner (hDli.integrable_smul_left_of_hasCompactSupport hφ.continuous hφs) c]
    have hb : IsBumpField (fun y => φ y • c) :=
      bump_const hφ.continuous hφs c
    have h1 := hpair _ hb
    have e : ∀ X : Space → Space, (∫ y, inner ℝ c (φ y • X y)) = ∫ y, inner ℝ (X y) (φ y • c) := by
      intro X
      congr 1
      funext y
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
    rw [e, e, h1]
  have hae := ae_eq_of_integral_contDiff_smul_eq hE hDli key
  exact hD₀.ae_eq (hae.mono fun y hy => hy.symm)

end SteadyCert

end Breakdown
