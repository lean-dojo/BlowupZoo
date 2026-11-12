/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import EulerBlowup.Layer.Recipe.Definitions
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The good force, the recipe hypotheses and supports

The parts of the good force `FgG` and `FgO` (quadratic, leak, brace, transport, torque, stretching
and `RX` parts), the insertion force `insertionForce` and the hypotheses `RecipeHyp` of a ring
layer. Under them every piece and every piece force is supported in the seed support `seedSupp`
(`layer_tsupport_subset_seedSupp_ring`), and the scaled vorticity `ŵ` is at most `CR'` times the
growth (`RecipeHyp.abs_whatD_le`). We also prove the joint smoothness of the background quantities
on the window (`pjw_s_pot_6_aux2_bg`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
open BoussinesqBlowup.Layer (seedMode)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

namespace Def46r

variable (B)

/-- The model velocity field of a presentation at time `t`: the sum over its modes of the explicit
packet velocities `vKRing` at the node. -/
@[expose] def vMfun (R : NodeRecipeKin κ M B) (N : ℝ) (P : Analysis.Pres) (t : ℝ) (x : R2) : R2 :=
  ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
    vKRing g (B.xc t) N (fun y ↦ l * R.X t y) (Analysis.slotPhase q) (P.g l q t) M x

/-- The exact velocity of a piece: the velocity law recentred at the node applied to its realized
vorticity. -/
@[expose] def vEx (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ M B) (N : ℝ) (P : Layer.Pres2)
    (t : ℝ) : R2 → R2 :=
  KN Kop (B.xc t) (Layer.Pres2.realOm R.X N P t)

/-- The model velocity of a piece, `vMfun` of its vorticity presentation. -/
@[expose]
def vMf (R : NodeRecipeKin κ M B) (N : ℝ) (P : Layer.Pres2) (t : ℝ) : R2 → R2 := vMfun B R N P.om t

/-- The zero-mode part of the quadratic swirl term of piece `j`. -/
@[expose]
def FgG_quad (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  Analysis.Pres.P0 (quadG B R N Z j) t x

/-- The self leak of piece `j`: its velocity error `vEx - vMf` advecting the swirl of the pieces up
to `j`. -/
@[expose]
def FgG_leakSelf (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2)
    (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (fun y ↦ vEx B Kop R N (Z j) t y - vMf B R N (Z j) t y)
    (Layer.Pres2.realTh R.X N (sumTo Z j) t) x

/-- The older leak of piece `j`: the velocity error of the earlier pieces advecting the swirl of
piece `j`. -/
@[expose]
def FgG_leakOlder (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2)
    (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (fun y ↦ vEx B Kop R N (sumTo Z (j - 1)) t y - vMf B R N (sumTo Z (j - 1)) t y)
    (Layer.Pres2.realTh R.X N (Z j) t) x

/-- The swirl brace of piece `j`: advection of the background swirl by the exact velocity minus
advection of its Taylor polynomial by the model velocity. -/
@[expose]
def FgG_brace (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2)
    (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (vEx B Kop R N (Z j) t) (B.Th t) x - advect (vMf B R N (Z j) t) (B.PMTh M t) x

/-- The swirl transport remainder: the Taylor remainder of the background velocity advecting the
swirl of piece `j`. -/
@[expose] def FgG_transport (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  advect (fun y ↦ B.U t y - B.PMU M t y) (Layer.Pres2.realTh R.X N (Z j) t) x

/-- The swirl `RX` term: envelopes of piece `j` times `N l RX` times `cos` of the mode phase. -/
@[expose]
def FgG_RX (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  ∑ l ∈ Finset.range ((Z j).th.L + 1), ∑ q : Fin 2,
    (Z j).th.g l q t x * (N * l * R.RX t x) * Real.cos (Layer.Pres2.phase R.X N l q t x)

/-- The good swirl force of piece `j`, the sum of its quadratic, leak, brace, transport and `RX`
parts. -/
@[expose]
def FgG (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  FgG_quad B R N Z j t x + FgG_leakSelf B Kop R N Z j t x + FgG_leakOlder B Kop R N Z j t x +
    FgG_brace B Kop R N Z j t x + FgG_transport B R N Z j t x + FgG_RX B R N Z j t x

/-- The zero-mode parts of the quadratic vorticity and quadratic stretching terms of piece `j`. -/
@[expose]
def FgO_quad (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  Analysis.Pres.P0 (quadO B R N Z j) t x + Analysis.Pres.P0 (stretchQuadO B R N Z j) t x

/-- The zero-mode part of the quadratic torque `-r⁻³ ∂_z (θ_j (θ_{<j} + θ_{≤j}))`. -/
@[expose]
def FgO_bilinearZero (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  Analysis.Pres.P0
    (Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 M t x)
      (Layer.presGrad R.X N 0 (Analysis.Pres.mul (Z j).th
        (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th)))) t x

/-- The vorticity self leak of piece `j`, with its stretching correction `-(e_r / r) ω`. -/
@[expose]
def FgO_leakSelf (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2)
    (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (fun y ↦ vEx B Kop R N (Z j) t y - vMf B R N (Z j) t y)
    (Layer.Pres2.realOm R.X N (sumTo Z j) t) x -
    ((vEx B Kop R N (Z j) t x - vMf B R N (Z j) t x) 1 / B.rad t x) * Layer.Pres2.realOm R.X N
      (sumTo Z j) t x

/-- The vorticity older leak of piece `j`, with its stretching correction. -/
@[expose]
def FgO_leakOlder (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2)
    (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  advect (fun y ↦ vEx B Kop R N (sumTo Z (j - 1)) t y - vMf B R N (sumTo Z (j - 1)) t y)
      (Layer.Pres2.realOm R.X N (Z j) t) x -
    ((vEx B Kop R N (sumTo Z (j - 1)) t x - vMf B R N (sumTo Z (j - 1)) t x) 1 / B.rad t x) *
      Layer.Pres2.realOm R.X N (Z j) t x

/-- The vorticity brace of piece `j`: exact transport and stretching of the background vorticity
minus their Taylor models. -/
@[expose]
def FgO_brace (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2)
    (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  (advect (vEx B Kop R N (Z j) t) (B.Om t) x - (vEx B Kop R N (Z j) t x) 1 / B.rad t x * B.Om t x) -
    (advect (vMf B R N (Z j) t) (B.PMOm M t) x - (vMf B R N (Z j) t x) 1 * B.PMOmOverR M t x)

/-- The vorticity transport remainder: the Taylor remainder of the background velocity and of the
stretching coefficient acting on the vorticity of piece `j`. -/
@[expose] def FgO_transport (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  advect (fun y ↦ B.U t y - B.PMU M t y) (Layer.Pres2.realOm R.X N (Z j) t) x -
    ((B.U t x 1 / B.rad t x - B.PMU M t x 1 * B.PMinvR M t x) +
      B.mu t * (B.rc t / B.rad t x - B.PMrcOverR M t x)) * Layer.Pres2.realOm R.X N (Z j) t x

/-- The torque remainder: effective buoyancy, pumping and `r⁻³` fields minus their Taylor
polynomials, acting on the swirl of piece `j`. -/
@[expose] def FgO_torqueRem (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  -((B.kappaEffN t x - B.PMkappa M t x) * pd 0 (Layer.Pres2.realTh R.X N (Z j) t) x) -
    (B.gzField t x - B.PMgz M t x) * Layer.Pres2.realTh R.X N (Z j) t x -
    ((B.rad t x ^ 3)⁻¹ - B.PMinvR3 M t x) *
      pd 0 (fun y ↦ Layer.Pres2.realTh R.X N (Z j) t y *
        (Layer.Pres2.realTh R.X N (sumTo Z (j - 1)) t y +
          Layer.Pres2.realTh R.X N (sumTo Z j) t y)) x

/-- The stretching remainder: `1 / r` minus its Taylor polynomial times the quadratic
radial-velocity-times-vorticity terms. -/
@[expose] def FgO_stretchRem (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  -(((B.rad t x)⁻¹ - B.PMinvR M t x) *
    ((vMf B R N (Z j) t x) 1 * Layer.Pres2.realOm R.X N (sumTo Z j) t x +
      (vMf B R N (sumTo Z (j - 1)) t x) 1 * Layer.Pres2.realOm R.X N (Z j) t x))

/-- The vorticity `RX` term: minus the envelopes of piece `j` times `N l RX` times `sin` of the mode
phase. -/
@[expose]
def FgO_RX (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) (t : ℝ) (x : R2) : ℝ :=
  -∑ l ∈ Finset.range ((Z j).om.L + 1), ∑ q : Fin 2,
    (Z j).om.g l q t x * (N * l * R.RX t x) * Real.sin (Layer.Pres2.phase R.X N l q t x)

/-- The good vorticity force of piece `j`, the sum of its nine parts. -/
@[expose]
def FgO (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  FgO_quad B R N Z j t x + FgO_bilinearZero B R N Z j t x + FgO_leakSelf B Kop R N Z j t x +
    FgO_leakOlder B Kop R N Z j t x + FgO_brace B Kop R N Z j t x + FgO_transport B R N Z j t x +
    FgO_torqueRem B R N Z j t x + FgO_stretchRem B R N Z j t x + FgO_RX B R N Z j t x

end Def46r

/-- Time derivative of the insertion ramp, the planar `BoussinesqBlowup.Layer.rampDeriv`. -/
@[expose] def rampDeriv (Pr : Layer.Profiles) (B : NodeBackground g) (Nprev : ℝ) (t : ℝ) : ℝ :=
  BoussinesqBlowup.Layer.rampDeriv Pr B.toBackground Nprev t

/-- The insertion force of the layer: the seed evolved by the solution operator times the derivative
of the ramp. -/
@[expose] def insertionForce (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B)
    (Nprev : ℝ) : Layer.Pres2 :=
  Layer.Pres2.smulTime (rampDeriv Pr B Nprev) (Layer.solOp R p.N B.tIn (seedMode Pr p))

/-- The recipe coefficients are exact at the node: `a = a0` and `κ b = κ_C b0` on the stage. -/
@[expose] def ExactSiteCoeffs (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) : Prop :=
  ∀ t ∈ Icc B.tIn B.τ, R.a t = R.a0 t ∧ κ * R.b t = B.kappaC t * R.b0 t

/-- The hypotheses of a ring recipe layer: a well-formed background, the phase in the ring regime
with radius `γ* ℓ`, linear flow and wave vector bounds, `C^k` bounds `P ^ (k + 1)` on the background
near the node, a propagator bound, a bounded window, smooth coefficients, `|∫ μ| ≤ 1`, exact node
coefficients, positive growth, the planar gauge hypotheses, and gauges on `r₀`, `1/r₀` and `μ`. -/
structure RecipeHyp (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) : Prop where
  /-- The background is well formed. -/
  wf : B.WellFormed
  /-- The phase lies in the ring regime with radius `γ* ℓ` at every time. -/
  phase : ∀ t ∈ Icc B.tIn B.τ, PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell)
  /-- The linear flow is bounded by `γ*`. -/
  deform : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ‖R.Phi t s‖ ≤ p.gammaStar
  /-- The normalised wave vector stays between `2 ^ (-1/2)` and `6.5 / ψ0`. -/
  stretch : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ ∧ ‖R.xiN t‖ ≤ 6.5 / p.psi0
  /-- Each background velocity component has `C^k` norm at most `P ^ (k + 1)` on the ball of radius
  2. -/
  taylorU : ∀ t ∈ Icc B.tIn B.τ, ∀ i : Fin 2, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦ B.U t x i) ≤ ENNReal.ofReal (K.P ^ (k + 1))
  /-- The background swirl has `C^k` norm at most `P ^ (k + 1)` on the ball of radius 2. -/
  taylorTh : ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Metric.ball (0 : R2) 2) k (B.Th t) ≤ ENNReal.ofReal (K.P ^ (k + 1))
  /-- The background vorticity has `C^k` norm at most `P ^ (k + 1)` on the ball of radius 2. -/
  taylorOm : ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Metric.ball (0 : R2) 2) k (B.Om t) ≤ ENNReal.ofReal (K.P ^ (k + 1))
  /-- The propagator is bounded relative to the growth: `‖Rhat t s‖ growth s ≤ CR' growth t` for
  `s ≤ t`. -/
  propagator : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, s ≤ t →
    ‖R.Rhat t s‖ * R.growth s ≤ K.CR' * R.growth t
  /-- The window has length at most `T_era`. -/
  eraLength : B.τ - B.tIn ≤ K.Tera
  /-- The coefficients `a`, `b` and the stretching rate are smooth on the window. -/
  coefSmooth : ContDiffOn ℝ ∞ R.ad (Icc B.tIn B.τ) ∧ ContDiffOn ℝ ∞ R.bd (Icc B.tIn B.τ) ∧
    ContDiffOn ℝ ∞ B.mu (Icc B.tIn B.τ)
  /-- The accumulated stretching stays in `[-1, 1]`. -/
  imu_le : ∀ t ∈ Icc B.tIn B.τ, |B.imu t| ≤ 1
  /-- The coefficients are exact at the node. -/
  exact : ExactSiteCoeffs p R
  /-- The growth is positive. -/
  growth_pos : ∀ t ∈ Icc B.tIn B.τ, 0 < R.growth t
  /-- The planar gauge hypotheses hold. -/
  gauge : Layer.GaugeHyp κ p B.toBackground K Nprev Cg
  /-- The ring radius and its inverse are at most the gauge. -/
  r0_gauge : g.r₀ ≤ p.gauge Cg ∧ g.r₀⁻¹ ≤ p.gauge Cg
  /-- The stretching rate is at most the gauge. -/
  mu_gauge : ∀ t ∈ Icc B.tIn B.τ, |B.mu t| ≤ p.gauge Cg

/-- Under the recipe hypotheses `|ŵ| ≤ CR' growth` on the window. -/
theorem RecipeHyp.abs_whatD_le {p : Layer.LayerParams} {R : NodeRecipeKin κ p.M B}
    {K : Layer.S4Const} {Nprev Cg : ℝ} (hH : RecipeHyp p R K Nprev Cg) :
    ∀ t ∈ Icc B.tIn B.τ, |R.whatD t| ≤ K.CR' * R.growth t := by
  intro t ht
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hH.wf.tIn_lt.le
  have h := hH.propagator B.tIn htIn t ht ht.1
  have hG0 : R.growth B.tIn = 1 := by
    unfold NodeRecipeKin.growth; rw [R.prop.init B.tIn htIn]; simp [e]
  rw [hG0, mul_one] at h
  calc |R.whatD t| = |(R.Rhat t B.tIn (e 0)) 1| := rfl
    _ ≤ ‖R.Rhat t B.tIn (e 0)‖ := abs_apply_le_norm _ _
    _ ≤ ‖R.Rhat t B.tIn‖ * ‖(e 0 : R2)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖R.Rhat t B.tIn‖ := by simp [e]
    _ ≤ K.CR' * R.growth t := h

/-- The seed support at time `t`: the points whose back label lies in the support of the scaled seed
profile. -/
@[expose] def seedSupp (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B)
    (t : ℝ) : Set R2 :=
  {x | R.backLabel t B.tIn x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))}

/-- The amplitude terms of an envelope vanishing off a closed set `K` vanish off `K`. -/
theorem lemma47_support_ring_s_asm_1_auxA {K : Set R2} (hK : IsClosed K) {f : R2 → ℝ}
    (hf : ∀ x ∉ K, f x = 0) (rg : RingGeom) (xc : R2) (N : ℝ) (φl : R2 → ℝ) :
    ∀ (k : ℕ), ∀ x ∉ K, aRing rg xc N φl f k x = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simp [aRing, hf x hx]
  | succ k ih =>
      intro x hx
      have h1 : ∀ i, ∀ x ∉ K, Layer.pdC i (aRing rg xc N φl f k) x = 0 := fun i x hx ↦ by
        change fderiv ℝ (aRing rg xc N φl f k) x (e i) = 0
        rw [Layer.fderiv_eq_zero_of_eq_zero_off hK ih x hx]; simp
      have h2 : ∀ i j, ∀ x ∉ K, Layer.pdC i (Layer.pdC j (aRing rg xc N φl f k)) x = 0 :=
        fun i j x hx ↦ by
        change fderiv ℝ (Layer.pdC j (aRing rg xc N φl f k)) x (e i) = 0
        rw [Layer.fderiv_eq_zero_of_eq_zero_off hK (h1 j) x hx]; simp
      simp [aRing, TLop, Layer.parT, Layer.lapC, ih x hx, h1 0 x hx, h1 1 x hx,
          h2 0 0 x hx, h2 1 1 x hx]

/-- The truncated amplitude of such an envelope vanishes off `K`. -/
theorem ARing_eq_zero_off {K : Set R2} (hK : IsClosed K) {f : R2 → ℝ}
    (hf : ∀ x ∉ K, f x = 0) (rg : RingGeom) (xc : R2) (N : ℝ) (φl : R2 → ℝ) (M' : ℕ) :
    ∀ x ∉ K, ARing rg xc N φl f M' x = 0 := fun x hx ↦ by
  unfold ARing
  exact Finset.sum_eq_zero fun k _ ↦ lemma47_support_ring_s_asm_1_auxA hK hf rg xc N φl k x hx

/-- The perpendicular gradient of a function vanishing off a closed set vanishes off it. -/
private theorem lemma47_support_ring_s_asm_1_auxPerp {K : Set R2} (hK : IsClosed K) {h : R2 → ℝ}
    (hh : ∀ x ∉ K, h x = 0) : ∀ x ∉ K, perpGrad h x = 0 := by
  intro x hx
  have hd : fderiv ℝ h x = 0 := Layer.fderiv_eq_zero_of_eq_zero_off hK hh x hx
  simp [perpGrad, pd, hd]

/-- The `sin` and `cos` velocity coefficients of an envelope vanishing off `K` vanish off `K`. -/
theorem vS_vC_ring_eq_zero_off {K : Set R2} (hK : IsClosed K) {f : R2 → ℝ}
    (hf : ∀ x ∉ K, f x = 0) (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ) (X : R2 → ℝ) (M' : ℕ) :
    ∀ x ∉ K, vSRing rg xc N l X f M' x = 0 ∧ vCRing rg xc N l X f M' x = 0 := by
  intro x hx
  have hA := ARing_eq_zero_off hK hf rg xc N (Layer.phiL l X) M'
  have hre : ∀ y ∉ K, (fun y ↦ (ARing rg xc N (Layer.phiL l X) f M' y).re) y = 0 :=
    fun y hy ↦ by cas
  have him : ∀ y ∉ K, (fun y ↦ (ARing rg xc N (Layer.phiL l X) f M' y).im) y = 0 :=
    fun y hy ↦ by cas
  have hp1 := lemma47_support_ring_s_asm_1_auxPerp hK him x hx
  have hp2 := lemma47_support_ring_s_asm_1_auxPerp hK hre x hx
  refine ⟨?_, ?_⟩
  · simp only [vSRing, vParSRing, vPerpSRing, hA x hx, hp1, Complex.zero_re, mul_zero, zero_smul,
      smul_zero, add_zero]
  · simp only [vCRing, vParCRing, vPerpCRing, hA x hx, hp2, Complex.zero_im, mul_zero, zero_smul,
      smul_zero, neg_zero, add_zero]

/-- The model velocity of a presentation vanishing off `K` vanishes off `K`. -/
theorem vMpres_eq_zero_off (rg : RingGeom) (xc : ℝ → R2) {X : ℝ → R2 → ℝ} {N t : ℝ}
    {K : Set R2} (hK : IsClosed K) (M' : ℕ) {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (P).g l sl t x = 0)) (m : Fin 2) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (vMpres rg xc M' X N P m).g l sl t x = 0) := by
  intro l sl x hx
  have hk : ∀ q : Fin 2, vSRing rg (xc t) N l (X t) (P.g l q t) M' x = 0 ∧
      vCRing rg (xc t) N l (X t) (P.g l q t) M' x = 0 :=
    fun q ↦ vS_vC_ring_eq_zero_off hK (h l q) rg (xc t) N l (X t) M' x hx
  change (∑ q : Fin 2, Layer.requad q ((vSRing rg (xc t) N l (X t) (P.g l q t) M' x) m)
      ((vCRing rg (xc t) N l (X t) (P.g l q t) M' x) m) sl) = 0
  rw [Fin.sum_univ_two, (hk 0).1, (hk 0).2, (hk 1).1, (hk 1).2]
  fin_cases sl <;> simp [Layer.requad]

/-- Row O7 vanishes off any set off which the swirl of piece `j` vanishes. -/
private theorem lemma47_support_ring_s_asm_1_auxTqJ {R : NodeRecipeKin κ M B} {N t : ℝ} {K : Set R2}
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Z j).th).g l sl t x = 0)) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_torqueJet B R N Z j).g l sl t x = 0) := by
  intro l sl x hx
  change (∑ q : Fin 2, Layer.requad q 0
      (-((B.PMkappa M t x - B.kappaC t) * ((Z j).th.g l q t x * (N * l * pd 0 (R.X t) x)))) sl) = 0
  rw [Fin.sum_univ_two, h l 0 x hx, h l 1 x hx]
  fin_cases sl <;> simp [Layer.requad]

/-- Row O8 vanishes off any set off which the swirl of piece `j` vanishes. -/
private theorem lemma47_support_ring_s_asm_1_auxTqC {R : NodeRecipeKin κ M B} {N t : ℝ} {K : Set R2}
    {Z : ℕ → Layer.Pres2} {j : ℕ}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Z j).th).g l sl t x = 0)) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_torqueCurv B R N Z j).g l sl t x = 0) := by
  intro l sl x hx
  change (∑ q : Fin 2, Layer.requad q 0
      (-(B.kappaC t * ((Z j).th.g l q t x * (N * l * (pd 0 (R.X t) x - pd 0 (R.X t) 0))))) sl) = 0
  rw [Fin.sum_univ_two, h l 0 x hx, h l 1 x hx]
  fin_cases sl <;> simp [Layer.requad]

/-- Row O9 vanishes off any closed set off which the swirl of piece `j` vanishes. -/
private theorem lemma47_support_ring_s_asm_1_auxTqE {R : NodeRecipeKin κ M B} {N t : ℝ} {K : Set R2}
    (hK : IsClosed K) {Z : ℕ → Layer.Pres2} {j : ℕ}
    (h : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Z j).th).g l sl t x = 0)) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_torqueEnv B R N Z j).g l sl t x = 0) := by
  intro l sl x hx
  have hd : ∀ q : Fin 2, pd 0 ((Z j).th.g l q t) x = 0 := fun q ↦ by
    unfold pd; rw [Layer.fderiv_eq_zero_of_eq_zero_off hK (h l q) x hx]; simp
  change (∑ q : Fin 2, Layer.requad q (-(B.PMkappa M t x * pd 0 ((Z j).th.g l q t) x)) 0 sl) = 0
  rw [Fin.sum_univ_two, hd 0, hd 1]
  fin_cases sl <;> simp [Layer.requad]

/-- The solution operator carries data vanishing off the seed support at time `s` to envelopes
vanishing off the seed support at time `t`. -/
theorem solOp_eq_zero_off_seedSupp_ring (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B) (N s t : ℝ)
    (hcyc : ∀ x, R.Phi B.tIn s (R.Phi s t x) = R.Phi B.tIn t x) {P : Layer.Pres2}
    (hth : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, (P.th).g l sl s x = 0))
    (hom : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, (P.om).g l sl s x = 0)) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t, ((Layer.solOp R N s P).th).g l sl t x = 0) ∧
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      ((Layer.solOp R N s P).om).g l sl t x = 0) := by
  have key : ∀ x ∉ seedSupp Pr p R t, R.backLabel t s x ∉ seedSupp Pr p R s := by
    intro x hx hmem
    apply hx
    change R.Phi B.tIn t x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))
    rw [← hcyc x]
    exact hmem
  constructor
  · intro l q x hx
    simp only [Layer.solOp, Layer.solOpPair]
    rw [Layer.pres_coef_eq_zero_off hth l q _ (key x hx),
        Layer.pres_coef_eq_zero_off hom l q _ (key x hx)]
    simp
  · intro l q x hx
    simp only [Layer.solOp, Layer.solOpPair]
    rw [Layer.pres_coef_eq_zero_off hth l q _ (key x hx),
        Layer.pres_coef_eq_zero_off hom l q _ (key x hx)]
    simp

/-- The Duhamel integral of a source vanishing off the seed support vanishes off it. -/
private theorem lemma47_support_ring_s_asm_1_auxDuh (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B) (N : ℝ)
    (hcyc : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ∀ x,
      R.Phi B.tIn s (R.Phi s t x) = R.Phi B.tIn t x)
    {H : Layer.Pres2}
    (h : ∀ s ∈ Icc B.tIn B.τ,
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, (H.th).g l sl s x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s, (H.om).g l sl s x = 0))
    {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t, ((Layer.duhamel R N H).th).g l sl t x = 0) ∧
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      ((Layer.duhamel R N H).om).g l sl t x = 0) := by
  have hsub : ∀ s ∈ uIcc B.tIn t, s ∈ Icc B.tIn B.τ := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  constructor
  · intro l q x hx
    change (∫ s in B.tIn..t, (Layer.solOp R N s H).th.g l q t x) = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro s hs
    exact (solOp_eq_zero_off_seedSupp_ring Pr p R N s t (hcyc s (hsub s hs) t ht)
      (h s (hsub s hs)).1 (h s (hsub s hs)).2).1 l q x hx
  · intro l q x hx
    change (∫ s in B.tIn..t, (Layer.solOp R N s H).om.g l q t x) = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro s hs
    exact (solOp_eq_zero_off_seedSupp_ring Pr p R N s t (hcyc s (hsub s hs) t ht)
      (h s (hsub s hs)).1 (h s (hsub s hs)).2).2 l q x hx

/-- The seed mode vanishes off the initial seed support when the linear flow starts at the identity.
-/
theorem seedMode_eq_zero_off_seedSupp_ring (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B) (hinit : R.Phi B.tIn B.tIn = ContinuousLinearMap.id ℝ R2) (t : ℝ) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R B.tIn, ((seedMode Pr p).th).g l sl t x = 0) ∧
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R B.tIn, ((seedMode Pr p).om).g l sl t x = 0) := by
  have hK : ∀ x ∉ seedSupp Pr p R B.tIn, x ∉ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) := by
    intro x hx hmem
    apply hx
    change R.Phi B.tIn B.tIn x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))
    rw [hinit]
    exact hmem
  constructor
  · intro l sl x hx
    change (if l = 1 ∧ sl = 0 then -(p.thetaSeed * Pr.f (p.ell⁻¹ • x)) else 0) = 0
    split_ifs
    · rw [image_eq_zero_of_notMem_tsupport (hK x hx)]
      simp
    · rfl
  · exact Layer.pres_zero_eq_zero_off t _

/-- The force of piece `j` vanishes off any closed set off which all pieces vanish. -/
theorem Ft_eq_zero_off_ring (R : NodeRecipeKin κ M B) (N : ℝ) {t : ℝ} {K : Set R2}
    (hK : IsClosed K) {Z : ℕ → Layer.Pres2}
    (hZ : ∀ i, ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Z i).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Z i).om).g l sl t x = 0))) (j : ℕ) :
    ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Def46r.Ft B R N Z j).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((Def46r.Ft B R N Z j).om).g l sl t x = 0)) := by
  have hS : ∀ n, ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((sumTo Z n).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, ((sumTo Z n).om).g l sl t x = 0)) :=
    fun n ↦ Layer.pres2_sum_eq_zero_off (F := fun i ↦ Z (i + 1)) (fun i ↦ hZ (i + 1)) n
  have hUMj : ∀ m, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (vMpres g B.xc M R.X N (Z j).om m).g l sl t x = 0) :=
    fun m ↦ vMpres_eq_zero_off g B.xc hK M (hZ j).2 m
  have hUMs : ∀ m, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (vMpres g B.xc M R.X N (sumTo Z (j - 1)).om m).g l sl t x = 0) :=
    fun m ↦ vMpres_eq_zero_off g B.xc hK M (hS (j - 1)).2 m
  have hW : ∀ m, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K,
      (wMpres g B.xc M R.X N (R.xi N) (Z j).om m).g l sl t x = 0) :=
    fun m ↦ Layer.pres_add_eq_zero_off (hUMj m)
      (Layer.pres_neg_eq_zero_off (Layer.uFrPres_eq_zero_off (hZ j).2 m))
  have hG1 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtG_quad B R N Z j).g l sl t x = 0) :=
    Layer.pres_Ppos_eq_zero_off (Layer.pres_add_eq_zero_off (Layer.pres_dot_eq_zero_off hUMj)
      (Layer.pres_dot_eq_zero_off hUMs))
  have hG2 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtG_taylor B R N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off (Layer.pres_smulFun_eq_zero_off _ (hUMj 0))
      (Layer.pres_smulFun_eq_zero_off _ (hUMj 1))
  have hG3 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtG_frozen B R N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off (Layer.pres_smulFun_eq_zero_off _ (hW 0))
      (Layer.pres_smulFun_eq_zero_off _ (hW 1))
  have hG4 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtG_transport B R N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off
      (Layer.pres_smulFun_eq_zero_off _ (Layer.presGradCoeff_eq_zero_off hK (hZ j).1 0))
      (Layer.pres_smulFun_eq_zero_off _ (Layer.presGradCoeff_eq_zero_off hK (hZ j).1 1))
  have hG : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtG B R N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off
      (Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off hG1 hG2) hG3) hG4
  have hOT : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Layer.omToTrig (Z j).om).g l sl t x = 0) :=
    Layer.omToTrig_eq_zero_off (hZ j).2
  have hO1 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_quad B R N Z j).g l sl t x = 0) :=
    Layer.pres_Ppos_eq_zero_off (Layer.pres_add_eq_zero_off (Layer.pres_dot_eq_zero_off hUMj)
      (Layer.pres_dot_eq_zero_off hUMs))
  have hO2 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_stretchQuad B R N Z j).g l sl t x = 0) :=
    Layer.pres_Ppos_eq_zero_off (Layer.pres_smulFun_eq_zero_off _
      (Layer.pres_add_eq_zero_off (Layer.pres_mul_eq_zero_off (hUMj 1))
        (Layer.pres_mul_eq_zero_off (hUMs 1))))
  have hO3 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_Hline B R N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off
      (Layer.pres_add_eq_zero_off
        (Layer.pres_smulFun_eq_zero_off _ (Layer.uFrPres_eq_zero_off (hZ j).2 0))
        (Layer.pres_smulFun_eq_zero_off _ (Layer.uFrPres_eq_zero_off (hZ j).2 1)))
      (Layer.pres_smulFun_eq_zero_off _ (Layer.uFrPres_eq_zero_off (hZ j).2 1))
  have hOA : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_advectBg B R N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off
      (Layer.pres_add_eq_zero_off (Layer.pres_smulFun_eq_zero_off _ (hUMj 0))
        (Layer.pres_smulFun_eq_zero_off _ (hUMj 1)))
      (Layer.pres_smulFun_eq_zero_off _ (hUMj 1))
  have hO4 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_advTaylor B R N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off hOA (Layer.pres_neg_eq_zero_off hO3)
  have hO5 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_transport B R N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off
      (Layer.pres_smulFun_eq_zero_off _ (Layer.presGradCoeff_eq_zero_off hK hOT 0))
      (Layer.pres_smulFun_eq_zero_off _ (Layer.presGradCoeff_eq_zero_off hK hOT 1))
  have hO6 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_stretchV B R N Z j).g l sl t x = 0) :=
    Layer.pres_smulFun_eq_zero_off _ hOT
  have hO7 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_torqueJet B R N Z j).g l sl t x = 0) :=
    lemma47_support_ring_s_asm_1_auxTqJ (hZ j).1
  have hO8 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_torqueCurv B R N Z j).g l sl t x = 0) :=
    lemma47_support_ring_s_asm_1_auxTqC (hZ j).1
  have hO9 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_torqueEnv B R N Z j).g l sl t x = 0) :=
    lemma47_support_ring_s_asm_1_auxTqE hK (hZ j).1
  have hO10 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_gzNodal B R N Z j).g l sl t x = 0) :=
    Layer.pres_smulFun_eq_zero_off _ (hZ j).1
  have hO11 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_gzTaylor B R N Z j).g l sl t x = 0) :=
    Layer.pres_smulFun_eq_zero_off _ (hZ j).1
  have hO12 : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtO_bilinear B R N Z j).g l sl t x = 0) :=
    Layer.pres_Ppos_eq_zero_off (Layer.pres_smulFun_eq_zero_off _
      (Layer.presGrad_eq_zero_off hK (Layer.pres_mul_eq_zero_off (hZ j).1) 0))
  have hO : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Def46r.FtOTrig B R N Z j).g l sl t x = 0) :=
    Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off
      (Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off
      (Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off
      (Layer.pres_add_eq_zero_off (Layer.pres_add_eq_zero_off hO1 hO2) hO3) hO4) hO5)
        hO6) hO7) hO8) hO9)
      hO10) hO11) hO12
  exact ⟨hG, Layer.trigToOm_eq_zero_off hO⟩

/-- The velocity gradient at the node of a background jointly smooth near the node is continuous on
the window. -/
theorem continuousOn_D_of_contDiffOn (B₀ : Layer.Background)
    (htlt : B₀.tIn < B₀.τ) {V : Set R2}
    (hV : IsOpen V) (h0 : (0 : R2) ∈ V)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B₀.U z.1 z.2) (Icc B₀.tIn B₀.τ ×ˢ V)) :
    ContinuousOn (fun t ↦ B₀.D t) (Icc B₀.tIn B₀.τ) := by
  have hS : UniqueDiffOn ℝ (Icc B₀.tIn B₀.τ ×ˢ V) :=
    (uniqueDiffOn_Icc htlt).prod hV.uniqueDiffOn
  have hcont : ContinuousOn
      (fun z : ℝ × R2 ↦ fderivWithin ℝ (fun z : ℝ × R2 ↦ B₀.U z.1 z.2) (Icc B₀.tIn B₀.τ ×ˢ V) z)
      (Icc B₀.tIn B₀.τ ×ˢ V) :=
    hF.continuousOn_fderivWithin hS (by exact_mod_cast le_top)
  have hslice : ContinuousOn (fun t : ℝ ↦ ((t, (0 : R2)) : ℝ × R2)) (Icc B₀.tIn B₀.τ) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hmaps : MapsTo (fun t : ℝ ↦ ((t, (0 : R2)) : ℝ × R2)) (Icc B₀.tIn B₀.τ)
      (Icc B₀.tIn B₀.τ ×ˢ V) :=
    fun t ht ↦ ⟨ht, h0⟩
  have hcomp := ((ContinuousLinearMap.compL ℝ R2 (ℝ × R2) R2).flip
    (ContinuousLinearMap.inr ℝ ℝ R2)).continuous.comp_continuousOn (hcont.comp hslice hmaps)
  refine hcomp.congr fun t ht ↦ ?_
  have hd : DifferentiableWithinAt ℝ (fun z : ℝ × R2 ↦ B₀.U z.1 z.2)
      (Icc B₀.tIn B₀.τ ×ˢ V) (t, 0) :=
    (hF.differentiableOn (by simp)) (t, 0) ⟨ht, h0⟩
  have hι : HasFDerivWithinAt (fun x : R2 ↦ ((t, x) : ℝ × R2))
      (ContinuousLinearMap.inr ℝ ℝ R2) V 0 :=
    ((hasFDerivAt_const t 0).prodMk (hasFDerivAt_id 0)).hasFDerivWithinAt
  have hc := hd.hasFDerivWithinAt.comp (0 : R2) hι (fun x hx ↦ ⟨ht, hx⟩)
  change B₀.D t = _
  unfold Layer.Background.D
  simp only [Function.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  exact (hc.hasFDerivAt (hV.mem_nhds h0)).fderiv

/-- Lemma 4.7 on the ring, support: under the recipe hypotheses every piece and every piece force is
supported in the seed support, which lies in the ball of radius `γ* ℓ` around the node. -/
theorem layer_tsupport_subset_seedSupp_ring (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) :
    ∀ t ∈ Icc B.tIn B.τ,
      (∀ j, 1 ≤ j → ∀ (l : ℕ) (q : Fin 2),
        tsupport ((piece Pr p R Nprev j).th.g l q t) ⊆ seedSupp Pr p R t ∧
        tsupport ((piece Pr p R Nprev j).om.g l q t) ⊆ seedSupp Pr p R t ∧
        tsupport ((Ftilde Pr p R Nprev j).th.g l q t) ⊆ seedSupp Pr p R t ∧
        tsupport ((Ftilde Pr p R Nprev j).om.g l q t) ⊆ seedSupp Pr p R t) ∧
      seedSupp Pr p R t ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
  have hwf := hH.wf
  have hHPN : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∈ Ring3D.halfPlane (3 * g.r₀ / 4), x ∈
      halfPlaneN g (B.xc s) := by
    intro s hs x hx
    have hn : ‖B.xc s‖ ≤ g.R₀ / 2 := hwf.node_ok s hs
    have h1 : |B.xc s 1| ≤ ‖B.xc s‖ := by
      have := PiLp.norm_apply_le (B.xc s) 1; rwa [Real.norm_eq_abs] at this
    have hx' : -(3 * g.r₀ / 4) < x 1 := hx
    change 0 < g.radN (B.xc s) x
    simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply]
    have := (abs_le.mp h1).1; have := g.R₀_le; have := g.r₀_pos; linarith
  have hUsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact hwf.smoothU.mono (fun z hz ↦ ⟨hz.1, hHPN z.1 hz.1 z.2 hz.2⟩)
  have hDc : ContinuousOn (fun t ↦ B.D t) (Icc B.tIn B.τ) :=
    continuousOn_D_of_contDiffOn B.toBackground hwf.tIn_lt
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)
      (by change -(3 * g.r₀ / 4) < (0 : R2) 1; simp; linarith [g.r₀_pos]) hUsm
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hcyc : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ∀ x,
      R.Phi B.tIn s (R.Phi s t x) = R.Phi B.tIn t x := by
    intro s hs t ht x
    have h := Layer.linPropagator_cocycle (fun t ↦ B.D t) B.tIn B.τ hDc R.Phi R.flow t ht
        s hs B.tIn htIn
    exact DFunLike.congr_fun h x
  have hclosed : ∀ t, IsClosed (seedSupp Pr p R t) := fun t ↦
    (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous
  have hFam : ∀ (j i : ℕ), ∀ s ∈ Icc B.tIn B.τ,
      ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s,
        ((pieceFam Pr p R Nprev j i).th).g l sl s x = 0) ∧
       (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R s,
         ((pieceFam Pr p R Nprev j i).om).g l sl s x = 0)) := by
    intro j
    induction j with
    | zero =>
        intro i s _
        exact ⟨Layer.pres_zero_eq_zero_off s _, Layer.pres_zero_eq_zero_off s _⟩
    | succ j ih =>
        intro i s hs
        simp only [pieceFam]
        split_ifs with h1 h2 h3
        · exact ih i s hs
        · exact Layer.pres2_smulTime_eq_zero_off (ramp Pr B Nprev)
            (solOp_eq_zero_off_seedSupp_ring Pr p R p.N B.tIn s (hcyc B.tIn htIn s hs)
              (seedMode_eq_zero_off_seedSupp_ring Pr p R (R.flow.init B.tIn htIn) B.tIn).1
              (seedMode_eq_zero_off_seedSupp_ring Pr p R (R.flow.init B.tIn htIn) B.tIn).2)
        · exact lemma47_support_ring_s_asm_1_auxDuh Pr p R p.N hcyc
            (fun s' hs' ↦ Layer.pres2_neg_eq_zero_off
              (Ft_eq_zero_off_ring R p.N (hclosed s') (fun i ↦ ih i s' hs') j)) hs
        · exact ⟨Layer.pres_zero_eq_zero_off s _, Layer.pres_zero_eq_zero_off s _⟩
  intro t ht
  have toTs : ∀ {f : R2 → ℝ}, (∀ x ∉ seedSupp Pr p R t, f x = 0) → tsupport f ⊆ seedSupp Pr p R t :=
    fun hf ↦ closure_minimal (fun x hx ↦ by_contra fun hx' ↦ hx (hf x hx')) (hclosed t)
  refine ⟨fun j _ l q ↦ ?_, ?_⟩
  · have hP := hFam j j t ht
    have hF :
        ((∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
          ((Ftilde Pr p R Nprev j).th).g l sl t x = 0) ∧
         (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
           ((Ftilde Pr p R Nprev j).om).g l sl t x = 0)) :=
      Ft_eq_zero_off_ring R p.N (hclosed t) (fun i ↦ hFam j i t ht) j
    exact ⟨toTs (hP.1 l q), toTs (hP.2 l q), toTs (hF.1 l q), toTs (hF.2 l q)⟩
  · exact R.layerKin.seed_tsupport_subset_ball Pr p hwf.tIn_lt hDc hH.deform ht

/-- The velocity law applied to a jointly smooth vorticity supported in a fixed disc of radius
`R₀ < r₀` is jointly smooth on the window times the half-plane. -/
theorem pjw_s_pot_6_aux2_K_closed_era (r₀ : ℝ) (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts r₀ K)
    (a b R₀ : ℝ) (hab : a < b) (hR : R₀ < r₀) (Om : ℝ → R2 → ℝ)
    (hOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Icc a b ×ˢ univ))
    (hsupp : ∀ t ∈ Icc a b, tsupport (Om t) ⊆ Metric.closedBall (0 : R2) R₀) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ K (Om z.1) z.2) (Icc a b ×ˢ Ring3D.halfPlane r₀) := by
  have hmap1 : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ (a + z.1, z.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hOm1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om (a + z.1) z.2) (Ico 0 (b - a) ×ˢ univ) := by
    refine hOm.comp hmap1.contDiffOn ?_
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, mem_univ _⟩
  have hs1 : ∀ s ∈ Ico 0 (b - a), tsupport (Om (a + s)) ⊆ Metric.closedBall (0 : R2) R₀ :=
    fun s hs ↦
    hsupp (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 := (hK.param (b - a) R₀ hR (fun s ↦ Om (a + s)) hOm1 hs1).1
  have hmap2 : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ (b - z.1, z.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hOm2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om (b - z.1) z.2) (Ico 0 (b - a) ×ˢ univ) := by
    refine hOm.comp hmap2.contDiffOn ?_
    intro z hz
    exact ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, mem_univ _⟩
  have hs2 : ∀ s ∈ Ico 0 (b - a), tsupport (Om (b - s)) ⊆ Metric.closedBall (0 : R2) R₀ :=
    fun s hs ↦
    hsupp (b - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h2 := (hK.param (b - a) R₀ hR (fun s ↦ Om (b - s)) hOm2 hs2).1
  have hF1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ K (Om z.1) z.2) (Ico a b ×ˢ Ring3D.halfPlane r₀) := by
    have hm : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ (z.1 - a, z.2)) :=
      (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    have hmt : MapsTo (fun z : ℝ × R2 ↦ (z.1 - a, z.2)) (Ico a b ×ˢ Ring3D.halfPlane r₀)
        (Ico 0 (b - a) ×ˢ Ring3D.halfPlane r₀) := by
      intro z hz
      exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
    have hc := h1.comp hm.contDiffOn hmt
    refine hc.congr fun z _ ↦ ?_
    simp only [Function.comp_apply, add_sub_cancel]
  have hF2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ K (Om z.1) z.2) (Ioc a b ×ˢ Ring3D.halfPlane r₀) := by
    have hm : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ (b - z.1, z.2)) :=
      (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
    have hmt : MapsTo (fun z : ℝ × R2 ↦ (b - z.1, z.2)) (Ioc a b ×ˢ Ring3D.halfPlane r₀)
        (Ico 0 (b - a) ×ˢ Ring3D.halfPlane r₀) := by
      intro z hz
      exact ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩
    have hc := h2.comp hm.contDiffOn hmt
    refine hc.congr fun z _ ↦ ?_
    simp only [Function.comp_apply, sub_sub_cancel]
  intro z hz
  obtain ⟨ht, hx⟩ := hz
  rcases lt_or_ge z.1 b with hlt | hge
  · have hmem : Ico a b ×ˢ Ring3D.halfPlane r₀ ∈ 𝓝[Icc a b ×ˢ Ring3D.halfPlane r₀] z := by
      refine mem_nhdsWithin.mpr ⟨Iio b ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hlt, mem_univ _⟩, ?_⟩
      rintro w ⟨⟨hw1, -⟩, hw2, hw3⟩
      exact ⟨⟨hw2.1, hw1⟩, hw3⟩
    exact (hF1 z ⟨⟨ht.1, hlt⟩, hx⟩).mono_of_mem_nhdsWithin hmem
  · have hgt : a < z.1 := lt_of_lt_of_le hab hge
    have hmem : Ioc a b ×ˢ Ring3D.halfPlane r₀ ∈ 𝓝[Icc a b ×ˢ Ring3D.halfPlane r₀] z := by
      refine mem_nhdsWithin.mpr ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hgt, mem_univ _⟩, ?_⟩
      rintro w ⟨⟨hw1, -⟩, hw2, hw3⟩
      exact ⟨⟨hw1, hw2.2⟩, hw3⟩
    exact (hF2 z ⟨⟨hgt, ht.2⟩, hx⟩).mono_of_mem_nhdsWithin hmem

/-- Facts on the node radius: `r = r_c + x 1`, jointly smooth, `r_c ≥ 7 r₀ / 8`, and membership in
the half-plane `r > 0`. -/
theorem pjw_s_pot_6_aux2_rad {g : RingGeom} (B : NodeBackground g) (hwf : B.WellFormed) :
    ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ) ∧ ContDiffOn ℝ ∞ B.rc (Icc B.tIn B.τ) ∧
    (∀ t, ∀ x : R2, B.rad t x = B.rc t + x 1) ∧
    ContDiffOn ℝ ∞ (Function.uncurry B.rad) (Icc B.tIn B.τ ×ˢ univ) ∧
    (∀ t ∈ Icc B.tIn B.τ, 7 * g.r₀ / 8 ≤ B.rc t) ∧
    (∀ t, ∀ x : R2, x ∈ halfPlaneN g (B.xc t) ↔ 0 < B.rad t x) := by
  have hxc := hwf.smoothxc
  have hrc : ContDiffOn ℝ ∞ B.rc (Icc B.tIn B.τ) := by
    have h1 : ContDiffOn ℝ ∞ (fun t ↦ (B.xc t) 1) (Icc B.tIn B.τ) := by fun_prop
    change ContDiffOn ℝ ∞ (fun t ↦ g.r₀ + (B.xc t) 1) _
    exact contDiffOn_const.add h1
  have hrad : ∀ t, ∀ x : R2, B.rad t x = B.rc t + x 1 := by
    intro t x
    change g.r₀ + (B.xc t + x) 1 = (g.r₀ + (B.xc t) 1) + x 1
    simp only [PiLp.add_apply]; ring
  have hradj : ContDiffOn ℝ ∞ (Function.uncurry B.rad) (Icc B.tIn B.τ ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.rc z.1 + z.2 1) (Icc B.tIn B.τ ×ˢ univ) :=
      (hrc.comp contDiffOn_fst (fun z hz ↦ (mem_prod.1 hz).1)).add
        (Layer.piece_jointSmooth_auxJ_coord _ 1)
    refine h1.congr ?_
    rintro ⟨t, x⟩ _
    exact hrad t x
  have hrc78 : ∀ t ∈ Icc B.tIn B.τ, 7 * g.r₀ / 8 ≤ B.rc t := by
    intro t ht
    have hn : ‖B.xc t‖ ≤ g.R₀ / 2 := hwf.node_ok t ht
    have h1 : |(B.xc t) 1| ≤ ‖B.xc t‖ := by have := PiLp.norm_apply_le (B.xc t) 1; simpa using this
    have := abs_le.mp h1
    have := g.R₀_le
    change 7 * g.r₀ / 8 ≤ g.r₀ + (B.xc t) 1
    linarith
  refine ⟨hxc, hrc, hrad, hradj, hrc78, fun t x ↦ ?_⟩
  rfl

/-- Taylor polynomials at the node of a field jointly smooth near the node are jointly smooth on the
window times the plane. -/
theorem pjw_s_pot_6_aux2_taylor_local {a b : ℝ} {F : ℝ → R2 → ℝ} {U : Set R2} (hU : IsOpen U)
    (h0 : (0 : R2) ∈ U) (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ U)) (k : ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Analysis.taylorTrunc k (F t) x))
      (Icc a b ×ˢ univ) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let χ : ContDiffBump (0 : R2) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  have hχs : ContDiff ℝ ∞ (χ : R2 → ℝ) := χ.contDiff
  have hχ1 : ∀ x ∈ Metric.ball (0 : R2) (ρ / 4), χ x = 1 := fun x hx ↦
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hχ0 : ∀ x : R2, ρ / 2 ≤ ‖x‖ → χ x = 0 := fun x hx ↦ χ.zero_of_le_dist (by simpa using hx)
  set G : ℝ → R2 → ℝ := fun t x ↦ χ x * F t x with hG
  have hGs : ContDiffOn ℝ ∞ (Function.uncurry G) (Icc a b ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    by_cases hx : ‖x‖ < ρ
    · have hxU : x ∈ U := hball (by simpa using hx)
      have hmem : Icc a b ×ˢ U ∈ 𝓝[Icc a b ×ˢ univ] (t, x) := by
        refine mem_nhdsWithin.mpr ⟨univ ×ˢ U, isOpen_univ.prod hU, ⟨mem_univ _, hxU⟩, ?_⟩
        rintro w ⟨⟨-, hw2⟩, hw3, -⟩
        exact ⟨hw3, hw2⟩
      have h1 : ContDiffWithinAt ℝ ∞ (Function.uncurry G) (Icc a b ×ˢ U) (t, x) := by
        have hχ' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χ z.2) (Icc a b ×ˢ U) :=
          (hχs.comp contDiff_snd).contDiffOn
        exact (hχ'.mul hF) (t, x) ⟨ht, hxU⟩
      exact h1.mono_of_mem_nhdsWithin hmem
    · push Not at hx
      have hopen : IsOpen {z : ℝ × R2 | ρ / 2 < ‖z.2‖} :=
        isOpen_lt continuous_const (continuous_snd.norm)
      have hev : Function.uncurry G =ᶠ[𝓝 (t, x)] fun _ ↦ (0 : ℝ) := by
        refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_,
            hopen.mem_nhds (show ρ / 2 < ‖x‖ by linarith), ?_⟩
        rintro ⟨s, y⟩ hy
        change χ y * F s y = 0
        rw [hχ0 y (le_of_lt hy), zero_mul]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have heq : ∀ t, Analysis.taylorTrunc k (F t) = Analysis.taylorTrunc k (G t) := by
    intro t
    have hopen : IsOpen (Metric.ball (0 : R2) (ρ / 4)) := Metric.isOpen_ball
    have hEq : EqOn (F t) (G t) (Metric.ball (0 : R2) (ρ / 4)) := fun y hy ↦ by grind
    have hmp : ∀ w, iteratedPartialDeriv w (F t) 0 = iteratedPartialDeriv w (G t) 0 := fun w ↦
      Evolution.iterPartial_congr hopen hEq w (Metric.mem_ball_self (by positivity))
    funext x
    simp only [Analysis.taylorTrunc, Analysis.mixedPartial, hmp]
  exact Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ heq t)
      (Layer.piece_jointSmooth_auxJ_taylor hGs k)

/-- Geometry of the region where the background lives: openness of its slices, and the slabs
`x 1 > -3 r₀ / 4` and the ball of radius `r₀ / 2` lie inside it. -/
theorem pjw_s_pot_6_aux10_Dgeom {g : RingGeom} (B : NodeBackground g) (hwf : B.WellFormed) :
    UniqueDiffOn ℝ {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
    (∀ z ∈ {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)},
      {x' : R2 | (z.1, x') ∈ {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}} ∈
      𝓝 z.2) ∧
    (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}) ∧
    (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.r₀ / 2) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}) ∧
    (∀ t ∈ Icc B.tIn B.τ, (0 : R2) ∈ halfPlaneN g (B.xc t)) := by
  obtain ⟨_, hrc, hrad, -, hrc78, hhalf⟩ := pjw_s_pot_6_aux2_rad B hwf
  have hr0 := g.r₀_pos
  have hc1 : ∀ y : R2, |y 1| ≤ ‖y‖ := fun y ↦ by have := PiLp.norm_apply_le y 1; simpa using this
  have hmemD : ∀ t x, ((t, x) : ℝ × R2) ∈
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ↔
      t ∈ Icc B.tIn B.τ ∧ 0 < B.rc t + x 1 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, x⟩ hz
    obtain ⟨ht, hpos⟩ := (hmemD t x).mp hz
    set c : ℝ := B.rc t + x 1
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.mp (hrc.continuousOn t ht) (c / 3)
        (by positivity)
    set s : Set (ℝ × R2) := Icc B.tIn B.τ ×ˢ Metric.ball x (c / 3)
    have hsU : UniqueDiffWithinAt ℝ s (t, x) :=
      ((uniqueDiffOn_Icc hwf.tIn_lt).prod Metric.isOpen_ball.uniqueDiffOn) (t, x) ⟨ht,
        Metric.mem_ball_self (by positivity)⟩
    have hN : Metric.ball t δ ×ˢ (univ : Set R2) ∈ 𝓝 ((t, x) : ℝ × R2) :=
      (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self hδ, mem_univ _⟩
    have hsub : Metric.ball t δ ×ˢ (univ : Set R2) ∩ s ⊆
        {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
      rintro ⟨t', x'⟩ ⟨⟨ht'δ, -⟩, ht', hx'⟩
      rw [hmemD]
      refine ⟨ht', ?_⟩
      have h1 : dist (B.rc t') (B.rc t) < c / 3 := hδc ht' ht'δ
      rw [Real.dist_eq] at h1
      have h2 : |x' 1 - x 1| ≤ ‖x' - x‖ := by simpa using hc1 (x' - x)
      have h3 : ‖x' - x‖ < c / 3 := by rwa [Metric.mem_ball, dist_eq_norm] at hx'
      have := abs_lt.mp h1; have := abs_le.mp h2
      linarith
    refine hsU.mono_nhds ?_
    calc 𝓝[s] ((t, x) : ℝ × R2) = 𝓝[Metric.ball t δ ×ˢ (univ : Set R2) ∩ s] (t, x) :=
          (nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hN)).symm
      _ ≤ 𝓝[{z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}] (t, x) :=
        nhdsWithin_mono _ hsub
  · rintro ⟨t, x⟩ hz
    obtain ⟨ht, hpos⟩ := (hmemD t x).mp hz
    have hopen : IsOpen {x' : R2 | 0 < B.rc t + x' 1} :=
      isOpen_lt continuous_const
        (continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
    have heq :
        {x' : R2 | ((t, x') : ℝ × R2) ∈
          {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}} =
        {x' : R2 | 0 < B.rc t + x' 1} := by
      grind
    change {x' : R2 | ((t, x') : ℝ × R2) ∈
           {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}} ∈ 𝓝 x
    rw [heq]; exact hopen.mem_nhds hpos
  · rintro ⟨t, y⟩ ⟨ht, hy⟩
    rw [hmemD]
    have hy' : -(3 * g.r₀ / 4) < y 1 := hy
    have := hrc78 t ht
    exact ⟨ht, by linarith⟩
  · rintro ⟨t, y⟩ ⟨ht, hy⟩
    rw [hmemD]
    rw [mem_ball_zero_iff] at hy
    have := hrc78 t ht; have := abs_le.mp (hc1 y)
    exact ⟨ht, by linarith⟩
  · intro t ht
    have h := (hmemD t 0).mpr ⟨ht, by have := hrc78 t ht; simp; linarith⟩
    exact h.2

/-- For a field jointly smooth on a set with open slices, each time slice has the spatial part of
the joint derivative as its derivative, and the spatial derivative is jointly smooth. -/
private theorem pjw_s_pot_6_aux10_sliceGen {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → X → F) (S : Set (ℝ × X)) (hSU : UniqueDiffOn ℝ S)
    (hfib : ∀ z ∈ S, {x' : X | (z.1, x') ∈ S} ∈ nhds z.2)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × X ↦ g z.1 z.2) S) :
    (∀ z ∈ S, HasFDerivAt (g z.1)
        ((fderivWithin ℝ (fun z : ℝ × X ↦ g z.1 z.2) S z).comp
          (ContinuousLinearMap.inr ℝ ℝ X)) z.2) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × X ↦ fderiv ℝ (g z.1) z.2) S := by
  set G : ℝ × X → F := fun z ↦ g z.1 z.2
  have h1 : ∀ z ∈ S, HasFDerivAt (g z.1)
      ((fderivWithin ℝ G S z).comp (ContinuousLinearMap.inr ℝ ℝ X)) z.2 := by
    rintro ⟨t, x⟩ hz
    have hd : HasFDerivWithinAt G (fderivWithin ℝ G S (t, x)) S (t, x) :=
      (hg.differentiableOn (by simp) (t, x) hz).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun y : X ↦ ((t, y) : ℝ × X)) (ContinuousLinearMap.inr ℝ ℝ X)
        {x' : X | (t, x') ∈ S} x := (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
    have hmt : MapsTo (fun y : X ↦ ((t, y) : ℝ × X)) {x' : X | (t, x') ∈ S} S := fun y hy ↦ hy
    exact (hd.comp x h2 hmt).hasFDerivAt (hfib (t, x) hz)
  refine ⟨h1, ?_⟩
  have hD : ContDiffOn ℝ ∞ (fun z ↦
      (fderivWithin ℝ G S z).comp (ContinuousLinearMap.inr ℝ ℝ X)) S :=
    ((contDiffOn_infty_iff_fderivWithin hSU).1 hg).2.clm_comp contDiffOn_const
  refine hD.congr ?_
  rintro ⟨t, x⟩ hz
  exact (h1 (t, x) hz).fderiv

/-- Spatial partial derivatives preserve joint smoothness on the region of the background. -/
theorem pjw_s_pot_6_aux10_pdD {g : RingGeom} (B : NodeBackground g) (hwf : B.WellFormed)
    {f : ℝ → R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}) (j : Fin 2) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ pd j (f t) x))
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
  obtain ⟨hDU, hfib, -, -, -⟩ := pjw_s_pot_6_aux10_Dgeom B hwf
  have h := (pjw_s_pot_6_aux10_sliceGen f _ hDU hfib hf).2
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (fderiv ℝ (f z.1) z.2) (e j))
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    h.clm_apply contDiffOn_const
  exact h2.congr fun z _ ↦ rfl

/-- Joint smoothness of the background quantities on the window: Taylor polynomials of the vorticity
and swirl, the swirl gradient at the node and the derivatives of the swirl. -/
theorem pjw_s_pot_6_aux2_bg {g : RingGeom} (B : NodeBackground g) (hwf : B.WellFormed) :
    (ContDiffOn ℝ ∞ (Function.uncurry (B.Th))
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}) ∧
    (∀ i : Fin 2, (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.U t x i))
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)})) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry (B.Om))
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}) ∧
    (∀ k : ℕ, (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMTh k t x))
      (Icc B.tIn B.τ ×ˢ univ))) ∧
    (∀ (k : ℕ) (i : Fin 2), (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMU k t x i))
      (Icc B.tIn B.τ ×ˢ univ))) ∧
    (∀ k : ℕ, (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMOm k t x))
      (Icc B.tIn B.τ ×ˢ univ))) ∧
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ B.G t i) (Icc B.tIn B.τ)) ∧
    (∀ (j : Fin 2) (k : ℕ), ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ pd j (B.PMTh k t) x))
      (Icc B.tIn B.τ ×ˢ univ)) ∧
    (∀ j : Fin 2, ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ pd j (B.Th t) x))
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  obtain ⟨_, _, _, hsubB, h0D⟩ := pjw_s_pot_6_aux10_Dgeom B hwf
  have hDsub : {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ⊆
      Icc B.tIn B.τ ×ˢ univ :=
    fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hBo : IsOpen (Metric.ball (0 : R2) (g.r₀ / 2)) := Metric.isOpen_ball
  have hB0 : (0 : R2) ∈ Metric.ball (0 : R2) (g.r₀ / 2) :=
    Metric.mem_ball_self (by have := g.r₀_pos; positivity)
  have hTh : ContDiffOn ℝ ∞ (Function.uncurry (B.Th))
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    exact hwf.smoothTh
  have hUv : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    exact hwf.smoothU
  have hU : ∀ i : Fin 2, (ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.U t x i))
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}) := by
    fun_prop
  have hpdU : ∀ i j : Fin 2,
      ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ pd j (fun y ↦ B.U t y i) x))
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun i j ↦ pjw_s_pot_6_aux10_pdD B hwf (hU i) j
  have hOm : ContDiffOn ℝ ∞ (Function.uncurry (B.Om))
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    have h := (hpdU 1 0).sub (hpdU 0 1)
    refine h.congr ?_
    rintro ⟨t, x⟩ hz
    have hx : x ∈ halfPlaneN g (B.xc t) := hz.2
    have e : B.Om t x = curl2 (B.U t) x := by
      exact hwf.Om_eq t hz.1 x hx
    change B.Om t x = pd 0 (fun y ↦ B.U t y 1) x - pd 1 (fun y ↦ B.U t y 0) x
    rw [e]; rfl
  have hpdTh : ∀ j : Fin 2, ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ pd j (B.Th t) x))
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun j ↦ pjw_s_pot_6_aux10_pdD B hwf hTh j
  have hG : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ B.G t i) (Icc B.tIn B.τ) := by
    have hp : ∀ j : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ pd j (B.Th t) 0) (Icc B.tIn B.τ) := fun j ↦
      (hpdTh j).comp (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ ⟨ht, h0D t ht⟩)
    intro i
    have hfun : (fun t ↦ B.G t i) = fun t ↦ pd i (B.Th t) 0 := by
      funext t
      fin_cases i <;> simp [Layer.Background.G, e]
    rw [hfun]
    exact hp i
  have hPMTh : ∀ k : ℕ, ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMTh k t x))
      (Icc B.tIn B.τ ×ˢ univ) :=
    fun k ↦ pjw_s_pot_6_aux2_taylor_local (F := B.Th) hBo hB0 (hTh.mono hsubB) k
  have hPMOm : ∀ k : ℕ, ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMOm k t x))
      (Icc B.tIn B.τ ×ˢ univ) :=
    fun k ↦ pjw_s_pot_6_aux2_taylor_local (F := B.Om) hBo hB0 (hOm.mono hsubB) k
  have hPMU : ∀ (k : ℕ) (i : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ B.PMU k t x i))
      (Icc B.tIn B.τ ×ˢ univ) := by
    intro k i
    have h := pjw_s_pot_6_aux2_taylor_local (F := fun t x ↦ B.U t x i) hBo hB0 ((hU i).mono hsubB) k
    refine h.congr ?_
    rintro ⟨t, x⟩ _
    fin_cases i <;> simp [Layer.Background.PMU, Analysis.taylorTruncVec]
  exact ⟨hTh, hU, hOm, hPMTh, hPMU, hPMOm, hG, fun j k ↦
      Layer.piece_jointSmooth_auxJ_pderiv hAU j (hPMTh k), hpdTh⟩

/-- The stretching rate of a well-formed background is smooth on the window. -/
theorem pjw_s_pot_6_aux2_mu {g : RingGeom} (B : NodeBackground g) (hwf : B.WellFormed) :
    ContDiffOn ℝ ∞ B.mu (Icc B.tIn B.τ) := by
  obtain ⟨-, hU, -⟩ := pjw_s_pot_6_aux2_bg B hwf
  obtain ⟨-, -, -, -, h0D⟩ := pjw_s_pot_6_aux10_Dgeom B hwf
  have hp : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ pd i (fun x ↦ B.U t x i) 0)
      (Icc B.tIn B.τ) := fun i ↦
    (pjw_s_pot_6_aux10_pdD B hwf (hU i) i).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun t ht ↦ ⟨ht, h0D t ht⟩)
  have h : ContDiffOn ℝ ∞ (fun t ↦ -(pd 0 (fun x ↦ B.U t x 0) 0 + pd 1 (fun x ↦ B.U t x 1) 0))
      (Icc B.tIn B.τ) :=
    ((hp 0).add (hp 1)).neg
  refine h.congr fun t ht ↦ ?_
  have := hwf.trD t ht
  simp only [div2] at this
  linarith

end Layer
end Ring
end EulerBlowup
