/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FreqTr.Statements
public import NavierStokes.Unforced.FreqTr.Phi
public import NavierStokes.Unforced.FreqTr.WeakInX
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Inequalities.Basic
public import PDE.Analysis.Scalar.Powers

/-!
# A weak solution with decay is a mild solution on the Fourier side

A curve of smooth divergence-free fields with decay that solves the Navier–Stokes equations against
test fields becomes, after embedding, a mild solution in `X`. This is `Breakdown.Freq.mildOfWeak`:
from `WeakInX`, `TestDenseGraph` and eleven further statements (three more are not used),
`IsWeakSolution v a b` with `a < b` gives `IsMildX (fun t => embedX (v t)) a b`.
`NavierStokes.Unforced.FreqTr.Realization` closes it as `Breakdown.Freq.mild_holds`, which gives the
field `mild_of_weak` of `Breakdown.Freq.realization`.

## Motivation

A profile gives a classical solution of the Navier–Stokes equations, and the transfer theorem
works with mild solutions in the space `X`. The notion of a realization asks for the bridge
(field `mild_of_weak` of `Breakdown.Realization`): a curve of decay fields that solves the
equations against test fields is a mild solution after embedding. The module proves it for the
model on the Fourier side (step 1 of the chain; question `unforced`). Every headline chain
reaches it.

## The idea

Write `u(t) = embedX (v t)`. The weak equation is known against test fields. By the density of
test fields in the graph of `-Δ`, it extends to all pairs `(χ, h)` in `X` with `h = -Δχ`:
`d/ds ⟨u(s), χ⟩ = -⟨u(s), h⟩ - T(u(s), u(s), velocity h)`. Take `χ = e^{(t - s + ε)Δ} ψ`, which
depends on `s` and has the derivative `-Δχ` in `s`. Then
`d/ds ⟨u(s), e^{(t - s + ε)Δ} ψ⟩ = ⟨K(t - s + ε)(u(s), u(s)), ψ⟩`, the linear terms cancel.
Integration from `a` to `t` gives the Duhamel formula tested against `e^{εΔ} ψ`. Let `Z` be the
difference of the two sides of the mild equation at time `t`. The formula with `ψ = Z` gives
`⟨Z, e^{εΔ} Z⟩ = 0` for all `ε > 0`, and `ε → 0` gives `Z = 0`.

## Main results

* **all** `Breakdown.Freq.mildOfWeak`: if `v` is a weak solution on `[a, b]` with `a < b`
  (`IsWeakSolution`), then `t ↦ embedX (v t)` is a mild solution on `[a, b]` (`IsMildX`).
  Hypotheses: `WeakInX`, `TestDenseGraph`, `FieldOpRealized`, `HeatSemigroup`, `BilinExists`,
  `BilinBound`, `BilinContinuous`, `BilinShift`, `PhiVelocity`, `TrilinearBound`,
  `VelocityInvertsHalfSsp`, `VelocityExists` and `EmbedNegSsp`; three further ones are not
  used.
* **all** `Breakdown.Freq.Internal.MildOfWeak.varConst_inner`: the Duhamel formula tested
  against `heatX ε ψ`, for `ε > 0`.
* **all** `Breakdown.Freq.Internal.MildOfWeak.weak_ext`,
  `Breakdown.Freq.Internal.MildOfWeak.weak_deriv`: the weak equation in integral form and in
  differential form against every `χ` in `X` that has `h = -Δχ` in `X`.
* **all** `Breakdown.Freq.Internal.MildOfWeak.heat_hasDerivAt`: at `τ > 0` the derivative of
  `r ↦ heatX r ψ` is `-sspHeatX τ ψ`.
* **definition** `Breakdown.Freq.Internal.MildOfWeak.sspHeatX`: the operator on `X` with the
  multiplier `4π²|ξ|² exp(-4π² τ |ξ|²)`, that is, `-Δ e^{τΔ}`.
* **all** `Breakdown.Freq.Internal.MildOfWeak.isSspOf_heat`: `sspHeatX τ ψ` is `-Δ` of
  `heatX τ ψ`.
* **all** `Breakdown.Freq.Internal.MildOfWeak.tri_bound`:
  `|T(u, v, velocity h)| ≤ K ‖u‖ ‖v‖ (‖χ‖ + ‖h‖)` when `h = -Δχ`.
* **all** `Breakdown.Freq.Internal.MildOfWeak.bilin_intervalIntegrable`: for a continuous
  curve `u` in `X`, `s ↦ bilinX (t - s) (u s) (u s)` is integrable on `[a, t]`.

There are 29 further lemmas and definitions.

## Relations

The module imports `NavierStokes.Unforced.FreqTr.Phi` and `NavierStokes.Unforced.FreqTr.WeakInX`.
`NavierStokes.Unforced.FreqTr.Realization` closes the theorem as `Breakdown.Freq.mild_holds` and
uses it for the field `mild_of_weak` of `Breakdown.Freq.realization`. The lemmas are reused in
`NavierStokes.Unforced.Weak.VarConstInner`, `NavierStokes.Unforced.Weak.GoodTimes`,
`NavierStokes.Unforced.Weak.MildFromGood`, `NavierStokes.Unforced.CertTorus.PicardDerivBound`,
`NavierStokes.Unforced.Frac.RMildOfWeak` and `NavierStokes.Unforced.FracCert.MildProfileOrbit`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses. The
theorem is for curves of smooth fields with decay; the folder `Weak` treats weak profiles with
less regularity.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.MildOfWeak

open Internal.Phi Internal.WeakInX

/-- The operator on `X` with the multiplier `sspFactor ξ · heatFactor τ ξ`, which is
`4π²|ξ|² exp(-4π² τ |ξ|²)` for `τ ≥ 0`. It stands for `-Δ e^{τΔ}`. -/
def sspHeatX (τ : ℝ) : X →L[ℝ] X :=
  restrictX (fieldOp id (fun ξ => (sspFactor ξ * heatFactor τ ξ) • ContinuousLinearMap.id ℝ Coef))

def halfFactor (ξ : Space) : ℝ := 2 * π * ‖ξ‖ / (1 + sspFactor ξ)

def halfX : X →L[ℝ] X :=
  restrictX (fieldOp id (fun ξ => halfFactor ξ • ContinuousLinearMap.id ℝ Coef))

theorem sspFactor_nonneg (ξ : Space) : 0 ≤ sspFactor ξ := by unfold sspFactor; positivity

theorem continuous_halfFactor : Continuous halfFactor := by
  unfold halfFactor sspFactor
  exact (by fun_prop : Continuous fun ξ : Space => 2 * π * ‖ξ‖).div (by fun_prop)
    (fun ξ => by positivity)

theorem abs_halfFactor_le (ξ : Space) : |halfFactor ξ| ≤ 1 := by
  have hp : 0 < 1 + sspFactor ξ := by have := sspFactor_nonneg ξ; linarith
  unfold halfFactor
  rw [abs_of_nonneg (div_nonneg (by positivity) hp.le), div_le_one hp]
  unfold sspFactor
  nlinarith [sq_nonneg (2 * π * ‖ξ‖ - 1), mul_nonneg pi_pos.le (norm_nonneg ξ)]

theorem halfFactor_neg (ξ : Space) : halfFactor (-ξ) = halfFactor ξ := by
  simp [halfFactor, sspFactor, norm_neg]

theorem halfX_coe (h1 : FieldOpRealized) (x : X) :
    (halfX x : L2C) = fieldOp id (fun ξ => halfFactor ξ • ContinuousLinearMap.id ℝ Coef) x := by
  unfold halfX restrictX
  rw [dite_eq_left (fun y hy => scalarOp_mem h1 continuous_halfFactor abs_halfFactor_le halfFactor_neg hy)]
  rfl

theorem halfX_ae (h1 : FieldOpRealized) (x : X) :
    (halfX x : Space → Coef) =ᵐ[volume] fun ξ => halfFactor ξ • (x : L2C) ξ := by
  rw [halfX_coe h1]
  exact scalar_ae h1 continuous_halfFactor abs_halfFactor_le _

theorem norm_halfX_le (h1 : FieldOpRealized) (x : X) : ‖halfX x‖ ≤ ‖x‖ := by
  have h := scalarOp_norm_le h1 continuous_halfFactor abs_halfFactor_le (x : L2C)
  rw [← halfX_coe h1, one_mul] at h
  exact h

theorem isHalfSspOf_half (h1 : FieldOpRealized) {χ h : X} (hl : IsSspOf χ h) :
    IsHalfSspOf (halfX (χ + h)) h := by
  have hc : ((χ + h : X) : L2C) = (χ : L2C) + (h : L2C) := rfl
  filter_upwards [halfX_ae h1 (χ + h), hl, Lp.coeFn_add (χ : L2C) (h : L2C)] with ξ hg hh hadd
  rw [hg, hc, hadd, Pi.add_apply, hh,
    show (χ : L2C) ξ + sspFactor ξ • (χ : L2C) ξ = (1 + sspFactor ξ) • (χ : L2C) ξ by
      rw [add_smul, one_smul], smul_smul, smul_smul]
  congr 1
  have hp : 0 < 1 + sspFactor ξ := by have := sspFactor_nonneg ξ; linarith
  unfold halfFactor
  field_simp
  unfold sspFactor
  ring

theorem vel_two (h1 : FieldOpRealized) (h13 : VelocityInvertsHalfSsp) {χ h : X} (hl : IsSspOf χ h) :
    MemLp (velocity h : Space → Space) 2 volume ∧
      (eLpNorm (velocity h : Space → Space) 2 volume).toReal ≤ ‖toPhys‖ * (‖χ‖ + ‖h‖) := by
  have hv := h13 _ _ (isHalfSspOf_half h1 hl)
  refine ⟨(Lp.memLp (toPhys (halfX (χ + h)))).ae_eq hv.symm, ?_⟩
  rw [eLpNorm_congr_ae hv, ← Lp.norm_def]
  calc ‖toPhys (halfX (χ + h))‖ ≤ ‖toPhys‖ * ‖halfX (χ + h)‖ := toPhys.le_opNorm _
    _ ≤ ‖toPhys‖ * (‖χ‖ + ‖h‖) :=
      mul_le_mul_of_nonneg_left ((norm_halfX_le h1 _).trans (norm_add_le _ _)) (norm_nonneg _)

theorem vel_six (h : X) :
    MemLp (velocity h : Space → Space) 6 volume ∧
      (eLpNorm (velocity h : Space → Space) 6 volume).toReal ≤ ‖velocity‖ * ‖h‖ := by
  refine ⟨Lp.memLp _, ?_⟩
  rw [← Lp.norm_def]
  exact velocity.le_opNorm h

/-- If `FieldOpRealized`, `TrilinearBound` and `VelocityInvertsHalfSsp` hold, then
`|trilinear u v (velocity h)| ≤ K ‖u‖ ‖v‖ (‖χ‖ + ‖h‖)` when `h = -Δχ`. Here `K ≥ 0` is a constant
that does not depend on `u`, `v`, `χ`, `h` in `X`, and `h = -Δχ` means `IsSspOf χ h`. -/
theorem tri_bound (h1 : FieldOpRealized) (h12 : TrilinearBound) (h13 : VelocityInvertsHalfSsp) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v χ h : X, IsSspOf χ h →
      |trilinear u v (velocity h)| ≤ K * ‖u‖ * ‖v‖ * (‖χ‖ + ‖h‖) := by
  obtain ⟨C, hC⟩ := h12
  refine ⟨max C 0 * Real.sqrt (‖toPhys‖ * ‖velocity‖),
    mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _), fun u v χ h hl => ?_⟩
  obtain ⟨m2, b2⟩ := vel_two h1 h13 hl
  obtain ⟨m6, b6⟩ := vel_six h
  exact abs_le_max_mul_sqrt_of_le ENNReal.toReal_nonneg (norm_nonneg _) (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _) (norm_nonneg _) b2
    (b6.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg χ)) (norm_nonneg _)))
    (hC u v _ m2 m6).2

theorem tri_sub_third (h1 : FieldOpRealized) (h12 : TrilinearBound) (h13 : VelocityInvertsHalfSsp)
    (u v : X) {χ h χ' h' : X} (hl : IsSspOf χ h) (hl' : IsSspOf χ' h') :
    trilinear u v (velocity (h - h')) = trilinear u v (velocity h) - trilinear u v (velocity h') := by
  obtain ⟨C, hC⟩ := h12
  unfold trilinear
  rw [← integral_sub (hC u v _ (vel_two h1 h13 hl).1 (vel_six h).1).1
    (hC u v _ (vel_two h1 h13 hl').1 (vel_six h').1).1]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (velocity h) (velocity h')] with x hx
  simp only [map_sub]
  rw [hx]
  simp [inner_sub_right, mul_sub, Finset.sum_sub_distrib]

theorem isSspOf_sub {χ h χ' h' : X} (hl : IsSspOf χ h) (hl' : IsSspOf χ' h') :
    IsSspOf (χ - χ') (h - h') := by
  have e1 : ((χ - χ' : X) : L2C) = (χ : L2C) - (χ' : L2C) := rfl
  have e2 : ((h - h' : X) : L2C) = (h : L2C) - (h' : L2C) := rfl
  filter_upwards [hl, hl', Lp.coeFn_sub (χ : L2C) (χ' : L2C), Lp.coeFn_sub (h : L2C) (h' : L2C)]
    with ξ a b c d
  rw [e1, e2, c, d, Pi.sub_apply, Pi.sub_apply, a, b, smul_sub]

theorem velocity_negSsp (h14 : VelocityExists) {φ : Space → Space} (hφ : IsTestField φ) :
    (velocity (embedX (negSsp φ)) : Space → Space) =ᵐ[volume] negSsp φ := by
  have ht := negSsp_isTestField hφ
  have hm : MemLp (negSsp φ) 6 volume :=
    ht.1.continuous.memLp_of_hasCompactSupport ht.2.1
  rw [velocity_spec h14 _ ht]
  unfold toLpOrZero
  rw [dite_eq_left hm]
  exact hm.coeFn_toLp

theorem sspHeat_neg (τ : ℝ) (ξ : Space) :
    sspFactor (-ξ) * heatFactor τ (-ξ) = sspFactor ξ * heatFactor τ ξ := by
  simp [sspFactor, heatFactor, norm_neg]

theorem sspHeatX_coe (h1 : FieldOpRealized) {τ : ℝ} (hτ : 0 < τ) (x : X) :
    (sspHeatX τ x : L2C) =
      fieldOp id (fun ξ => (sspFactor ξ * heatFactor τ ξ) • ContinuousLinearMap.id ℝ Coef) x := by
  unfold sspHeatX restrictX
  rw [dite_eq_left (fun y hy => scalarOp_mem h1 (continuous_sspHeat τ) (sspHeat_le hτ) (sspHeat_neg τ) hy)]
  rfl

/-- If `FieldOpRealized` and `HeatSemigroup` hold, then for `τ > 0` and `ψ` in `X`, `sspHeatX τ ψ`
is `-Δ` of `heatX τ ψ`: `IsSspOf (heatX τ ψ) (sspHeatX τ ψ)`. -/
theorem isSspOf_heat (h1 : FieldOpRealized) (h5 : HeatSemigroup) {τ : ℝ} (hτ : 0 < τ) (ψ : X) :
    IsSspOf (heatX τ ψ) (sspHeatX τ ψ) := by
  have ha := scalar_ae h1 (continuous_sspHeat τ) (sspHeat_le hτ) (ψ : L2C)
  have hb := scalar_ae h1 (continuous_heatFactor τ) (heatFactor_le τ) (ψ : L2C)
  rw [← sspHeatX_coe h1 hτ] at ha
  have e : (heatX τ ψ : L2C) =
      fieldOp id (fun ξ => heatFactor τ ξ • ContinuousLinearMap.id ℝ Coef) ψ := h5.2.2.2.2.2 τ ψ
  rw [← e] at hb
  filter_upwards [ha, hb] with ξ a b
  rw [a, b, smul_smul]

theorem hasDerivAt_inner_moving {u w : ℝ → X} {s d : ℝ} {w' : X} (hu : ContinuousAt u s)
    (hw : HasDerivAt w w' s) (hd : HasDerivAt (fun r => inner ℝ (u r) (w s)) d s) :
    HasDerivAt (fun r => inner ℝ (u r) (w r)) (d + inner ℝ (u s) w') s := by
  have e : (fun r => inner ℝ (u r) (w r)) = fun r => inner ℝ (u r) (w s) +
      inner ℝ (u s) (w r - w s) + inner ℝ (u r - u s) (w r - w s) := by
    funext r
    simp only [inner_sub_left, inner_sub_right]
    ring
  have h2 : HasDerivAt (fun r => inner ℝ (u s) (w r - w s)) (inner ℝ (u s) w') s := by
    have := HasDerivAt.inner ℝ (hasDerivAt_const s (u s)) (hw.sub_const (w s))
    rwa [inner_zero_left, add_zero] at this
  have h3 : HasDerivAt (fun r => inner ℝ (u r - u s) (w r - w s)) 0 s := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [sub_self, inner_zero_left, sub_zero, smul_zero]
    have hO := hw.isBigO_sub
    have ho : (fun r => u r - u s) =o[nhds s] (fun _ => (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      exact tendsto_sub_nhds_zero_iff.2 hu
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun r => ‖u r - u s‖ * ‖w r - w s‖) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun r => ?_)
      rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact abs_real_inner_le_norm _ _
    · simpa using ho.norm_left.mul_isBigO hO.norm_left
  have := (hd.add h2).add h3
  rw [add_zero] at this
  rw [e]
  exact this

theorem tri_continuousOn (h1 : FieldOpRealized) (h12 : TrilinearBound) (h13 : VelocityInvertsHalfSsp)
    {u : ℝ → X} {S : Set ℝ} (hu : ContinuousOn u S) {χ h : X} (hl : IsSspOf χ h) :
    ContinuousOn (fun s => trilinear (u s) (u s) (velocity h)) S :=
  (continuous_trilinear_diag h12 _ (vel_two h1 h13 hl).1 (vel_six h).1).comp_continuousOn hu

theorem weak_ext (h1 : FieldOpRealized) (hW : WeakInX) (h2 : TestDenseGraph) (h12 : TrilinearBound)
    (h13 : VelocityInvertsHalfSsp) (h14 : VelocityExists) (h15 : EmbedNegSsp)
    {v : ℝ → Space → Space} {a b : ℝ} (hab : a < b) (W : IsWeakSolution v a b)
    {χ h : X} (hl : IsSspOf χ h) {t : ℝ} (ht : t ∈ Icc a b) :
    inner ℝ (embedX (v t)) χ = inner ℝ (embedX (v a)) χ -
      ∫ s in a..t, (inner ℝ (embedX (v s)) h +
        trilinear (embedX (v s)) (embedX (v s)) (velocity h)) := by
  have hu : ContinuousOn (fun s => embedX (v s)) (Icc a b) := W.2.1
  obtain ⟨K, hK0, hK⟩ := tri_bound h1 h12 h13
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  set M' := max M 0 with hM'
  have hM0 : 0 ≤ M' := le_max_right _ _
  have hsub : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
  have hFc : ∀ {χ' h' : X}, IsSspOf χ' h' → IntervalIntegrable (fun s => inner ℝ (embedX (v s)) h' +
      trilinear (embedX (v s)) (embedX (v s)) (velocity h')) volume a t := fun hl' =>
    (((hu.inner continuousOn_const).add (tri_continuousOn h1 h12 h13 hu hl')).mono hsub).intervalIntegrable
  choose φ hφ hχ hh using fun n : ℕ => h2 χ h hl (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hssp : ∀ n, IsSspOf (embedX (φ n)) (embedX (negSsp (φ n))) := fun n => h15 _ (hφ n)
  have hw : ∀ n, inner ℝ (embedX (v t)) (embedX (φ n)) = inner ℝ (embedX (v a)) (embedX (φ n)) -
      ∫ s in a..t, (inner ℝ (embedX (v s)) (embedX (negSsp (φ n))) +
        trilinear (embedX (v s)) (embedX (v s)) (velocity (embedX (negSsp (φ n))))) := by
    intro n
    have e := (hW v a b hab W (φ n) (hφ n) t ht).2
    have htri : ∀ s, trilinear (embedX (v s)) (embedX (v s)) (negSsp (φ n)) =
        trilinear (embedX (v s)) (embedX (v s)) (velocity (embedX (negSsp (φ n)))) :=
      fun s => trilinear_congr _ _ (velocity_negSsp h14 (hφ n)).symm
    simp_rw [htri] at e
    exact e
  have e_lim : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hχlim : Filter.Tendsto (fun n => embedX (φ n)) Filter.atTop (nhds χ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hχ n).le) e_lim
  have hbound : ∀ n, ∀ s ∈ Set.uIoc a t,
      ‖(inner ℝ (embedX (v s)) (embedX (negSsp (φ n))) +
        trilinear (embedX (v s)) (embedX (v s)) (velocity (embedX (negSsp (φ n))))) -
        (inner ℝ (embedX (v s)) h + trilinear (embedX (v s)) (embedX (v s)) (velocity h))‖ ≤
        (M' + 2 * K * M' * M') * (1 / ((n : ℝ) + 1)) := by
    intro n s hs
    rw [uIoc_of_le ht.1] at hs
    have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hus : ‖embedX (v s)‖ ≤ M' := (hM s hs').trans (le_max_left _ _)
    have e : (inner ℝ (embedX (v s)) (embedX (negSsp (φ n))) +
        trilinear (embedX (v s)) (embedX (v s)) (velocity (embedX (negSsp (φ n))))) -
        (inner ℝ (embedX (v s)) h + trilinear (embedX (v s)) (embedX (v s)) (velocity h)) =
        inner ℝ (embedX (v s)) (embedX (negSsp (φ n)) - h) +
          trilinear (embedX (v s)) (embedX (v s)) (velocity (embedX (negSsp (φ n)) - h)) := by
      rw [tri_sub_third h1 h12 h13 _ _ (hssp n) hl, inner_sub_right]
      ring
    have hc1 := (hχ n).le
    have hc2 := (hh n).le
    have hi : |inner ℝ (embedX (v s)) (embedX (negSsp (φ n)) - h)| ≤ M' * (1 / ((n : ℝ) + 1)) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hus hc2 (norm_nonneg _) hM0)
    have ht3 : |trilinear (embedX (v s)) (embedX (v s)) (velocity (embedX (negSsp (φ n)) - h))| ≤
        K * M' * M' * (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) := by
      refine (hK _ _ _ _ (isSspOf_sub (hssp n) hl)).trans ?_
      gcongr
    rw [e, Real.norm_eq_abs]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ M' * (1 / ((n : ℝ) + 1)) + K * M' * M' * (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) :=
          add_le_add hi ht3
      _ = (M' + 2 * K * M' * M') * (1 / ((n : ℝ) + 1)) := by ring
  have hI : Filter.Tendsto (fun n => ∫ s in a..t, (inner ℝ (embedX (v s)) (embedX (negSsp (φ n))) +
        trilinear (embedX (v s)) (embedX (v s)) (velocity (embedX (negSsp (φ n))))))
      Filter.atTop (nhds (∫ s in a..t, (inner ℝ (embedX (v s)) h +
        trilinear (embedX (v s)) (embedX (v s)) (velocity h)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (((e_lim.const_mul (M' + 2 * K * M' * M')).mul_const |t - a|).trans (by simp))
    rw [← intervalIntegral.integral_sub (hFc (hssp n)) (hFc hl)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (hbound n)
  have hR := (Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := embedX (v a))) hχlim).sub hI
  have hL := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := embedX (v t))) hχlim
  exact tendsto_nhds_unique hL (hR.congr (fun n => (hw n).symm))

theorem weak_deriv (h1 : FieldOpRealized) (hW : WeakInX) (h2 : TestDenseGraph) (h12 : TrilinearBound)
    (h13 : VelocityInvertsHalfSsp) (h14 : VelocityExists) (h15 : EmbedNegSsp)
    {v : ℝ → Space → Space} {a b : ℝ} (hab : a < b) (W : IsWeakSolution v a b)
    {χ h : X} (hl : IsSspOf χ h) {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt (fun r => inner ℝ (embedX (v r)) χ)
      (-(inner ℝ (embedX (v s)) h + trilinear (embedX (v s)) (embedX (v s)) (velocity h))) s := by
  have hu : ContinuousOn (fun s => embedX (v s)) (Icc a b) := W.2.1
  have hF : ContinuousOn (fun s => inner ℝ (embedX (v s)) h +
      trilinear (embedX (v s)) (embedX (v s)) (velocity h)) (Icc a b) :=
    (hu.inner continuousOn_const).add (tri_continuousOn h1 h12 h13 hu hl)
  have hnhds : Icc a b ∈ nhds s := Icc_mem_nhds hs.1 hs.2
  have hd := (intervalIntegral.integral_hasDerivAt_right
    ((hF.mono (by rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable)
    ((hF.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hF.continuousAt hnhds)).const_sub (inner ℝ (embedX (v a)) χ)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with r hr
  exact weak_ext h1 hW h2 h12 h13 h14 h15 hab W hl hr

theorem bilin_diff (B : X →L[ℝ] X →L[ℝ] X) (x y : X) :
    B x x - B y y = B (x - y) x + B y (x - y) := by
  have h3 : B (x - y) x = B x x - B y x := B.map_sub₂ x y x
  have h4 : B y (x - y) = B y x - B y y := (B y).map_sub x y
  exact (by abel : B x x - B y y = (B x x - B y x) + (B y x - B y y)).trans
    (congrArg₂ (· + ·) h3.symm h4.symm)

theorem bilin_curve_continuousOn (h7 : BilinBound) (h8 : BilinContinuous) {u : ℝ → X} {g : ℝ → ℝ}
    {S : Set ℝ} (hu : ContinuousOn u S) (hg : ContinuousOn g S) (hpos : ∀ s ∈ S, 0 < g s) :
    ContinuousOn (fun s => bilinX (g s) (u s) (u s)) S := by
  obtain ⟨C, _, hC⟩ := h7
  intro s₀ hs₀
  have hD : ContinuousWithinAt (fun s => bilinX (g s) (u s₀) (u s₀)) S s₀ :=
    (h8 (u s₀) (u s₀) (g s₀) (hpos s₀ hs₀)).comp (hg s₀ hs₀) (fun s hs => hpos s hs)
  have hr : ContinuousOn (fun s => g s ^ (-(3 / 4 : ℝ))) S :=
    hg.rpow_const (fun s hs => Or.inl (hpos s hs).ne')
  have hB : ContinuousWithinAt (fun s => C * g s ^ (-(3 / 4 : ℝ)) *
      (‖u s - u s₀‖ * ‖u s‖ + ‖u s₀‖ * ‖u s - u s₀‖)) S s₀ :=
    (continuousWithinAt_const.mul (hr s₀ hs₀)).mul
      ((((hu s₀ hs₀).sub continuousWithinAt_const).norm.mul (hu s₀ hs₀).norm).add
        (continuousWithinAt_const.mul ((hu s₀ hs₀).sub continuousWithinAt_const).norm))
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Filter.Tendsto (fun s => C * g s ^ (-(3 / 4 : ℝ)) *
      (‖u s - u s₀‖ * ‖u s‖ + ‖u s₀‖ * ‖u s - u s₀‖) +
      ‖bilinX (g s) (u s₀) (u s₀) - bilinX (g s₀) (u s₀) (u s₀)‖) (nhdsWithin s₀ S) (nhds 0) := by
    have := hB.tendsto.add (tendsto_iff_norm_sub_tendsto_zero.1 hD.tendsto)
    simpa only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] using this
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  have e : bilinX (g s) (u s) (u s) - bilinX (g s₀) (u s₀) (u s₀) =
      (bilinX (g s) (u s - u s₀) (u s) + bilinX (g s) (u s₀) (u s - u s₀)) +
        (bilinX (g s) (u s₀) (u s₀) - bilinX (g s₀) (u s₀) (u s₀)) :=
    (by abel : bilinX (g s) (u s) (u s) - bilinX (g s₀) (u s₀) (u s₀) =
      (bilinX (g s) (u s) (u s) - bilinX (g s) (u s₀) (u s₀)) +
        (bilinX (g s) (u s₀) (u s₀) - bilinX (g s₀) (u s₀) (u s₀))).trans
      (congrArg₂ (· + ·) (bilin_diff (bilinX (g s)) (u s) (u s₀)) rfl)
  refine (congrArg norm e).le.trans ?_
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
  have hh := hC (g s) (hpos s hs)
  calc ‖bilinX (g s) (u s - u s₀) (u s)‖ + ‖bilinX (g s) (u s₀) (u s - u s₀)‖ ≤
      C * g s ^ (-(3 / 4 : ℝ)) * ‖u s - u s₀‖ * ‖u s‖ +
        C * g s ^ (-(3 / 4 : ℝ)) * ‖u s₀‖ * ‖u s - u s₀‖ := add_le_add (hh _ _) (hh _ _)
    _ = _ := by ring

/-- If `BilinBound` and `BilinContinuous` hold, `s ↦ bilinX (t - s) (u s) (u s)` is integrable on
`[a, t]` for a continuous curve `u` in `X`. Here `u` is continuous on `[a, b]` and `t` is in
`[a, b]`. `BilinBound` is the bound `‖bilinX τ u v‖ ≤ C τ^{-3/4} ‖u‖ ‖v‖` for `τ > 0`, and
`BilinContinuous` the continuity of `τ ↦ bilinX τ u v` on `(0, ∞)`. -/
theorem bilin_intervalIntegrable (h7 : BilinBound) (h8 : BilinContinuous) {u : ℝ → X} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun s => bilinX (t - s) (u s) (u s)) volume a t := by
  obtain ⟨C, hC0, hC⟩ := h7
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hcont : ContinuousOn (fun s => bilinX (t - s) (u s) (u s)) (Ioo a t) :=
    bilin_curve_continuousOn ⟨C, hC0, hC⟩ h8
      (hu.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)))
      (continuousOn_const.sub continuousOn_id) (fun s hs => sub_pos.2 hs.2)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
  have hpow : IntegrableOn (fun s => (t - s) ^ (-(3 / 4 : ℝ))) (Ioo a t) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (r := -(3 / 4 : ℝ)) (by norm_num)
      (a := 0) (b := t - a)).comp_sub_left t
    rw [sub_zero, sub_sub_cancel] at this
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).1 this.symm
  refine Integrable.mono' (hpow.const_mul (C * max M 0 ^ 2))
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun s hs => ?_)
  have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hus : ‖u s‖ ≤ max M 0 := (hM s hs').trans (le_max_left _ _)
  have hp : 0 ≤ C * (t - s) ^ (-(3 / 4 : ℝ)) :=
    mul_nonneg hC0 (Real.rpow_nonneg (sub_pos.2 hs.2).le _)
  calc ‖bilinX (t - s) (u s) (u s)‖ ≤ C * (t - s) ^ (-(3 / 4 : ℝ)) * ‖u s‖ * ‖u s‖ :=
        hC _ (sub_pos.2 hs.2) _ _
    _ ≤ C * (t - s) ^ (-(3 / 4 : ℝ)) * max M 0 * max M 0 := by
        rw [mul_assoc _ ‖u s‖, mul_assoc _ (max M 0)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hus hus (norm_nonneg _) (le_max_right _ _)) hp
    _ = C * max M 0 ^ 2 * (t - s) ^ (-(3 / 4 : ℝ)) := by ring

set_option maxHeartbeats 1000000 in
theorem heat_expansion_norm (h1 : FieldOpRealized) (h5 : HeatSemigroup) {τ r : ℝ} (hτ : 0 < τ)
    (hr : |r - τ| ≤ τ / 2) (ψ : X) :
    ‖heatX r ψ - heatX τ ψ - (r - τ) • (-(sspHeatX τ ψ))‖ ≤ 16 / τ ^ 2 * (r - τ) ^ 2 * ‖ψ‖ := by
  have hr0 : 0 < r := by have := neg_abs_le (r - τ); linarith
  have ha := scalar_ae h1 (continuous_heatFactor r) (heatFactor_le r) (ψ : L2C)
  have hb := scalar_ae h1 (continuous_heatFactor τ) (heatFactor_le τ) (ψ : L2C)
  have hc := scalar_ae h1 (continuous_sspHeat τ) (sspHeat_le hτ) (ψ : L2C)
  have ea : (heatX r ψ : L2C) =
      fieldOp id (fun ξ => heatFactor r ξ • ContinuousLinearMap.id ℝ Coef) ψ := h5.2.2.2.2.2 r ψ
  have eb : (heatX τ ψ : L2C) =
      fieldOp id (fun ξ => heatFactor τ ξ • ContinuousLinearMap.id ℝ Coef) ψ := h5.2.2.2.2.2 τ ψ
  rw [← ea] at ha
  rw [← eb] at hb
  rw [← sspHeatX_coe h1 hτ] at hc
  have hn : ‖heatX r ψ - heatX τ ψ - (r - τ) • (-(sspHeatX τ ψ))‖ =
      ‖(heatX r ψ : L2C) - (heatX τ ψ : L2C) - (r - τ) • (-(sspHeatX τ ψ : L2C))‖ := rfl
  rw [hn]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ha, hb, hc,
    Lp.coeFn_sub ((heatX r ψ : L2C) - (heatX τ ψ : L2C)) ((r - τ) • (-(sspHeatX τ ψ : L2C))),
    Lp.coeFn_sub (heatX r ψ : L2C) (heatX τ ψ : L2C),
    Lp.coeFn_smul (r - τ) (-(sspHeatX τ ψ : L2C)), Lp.coeFn_neg (sspHeatX τ ψ : L2C)]
    with ξ h_a h_b h_c s1 s2 s3 s4
  rw [s1, Pi.sub_apply, s2, Pi.sub_apply, s3, Pi.smul_apply, s4, Pi.neg_apply, h_a, h_b, h_c,
    smul_neg, sub_neg_eq_add, smul_smul, ← sub_smul, ← add_smul, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have := abs_exp_neg_mul_sub_add_le hτ hr (sspFactor_nonneg ξ)
  have hx : ∀ t, -(4 * π ^ 2 * t * ‖ξ‖ ^ 2) = -(t * sspFactor ξ) := fun t => by unfold sspFactor; ring
  unfold heatFactor
  rw [max_eq_left hr0.le, max_eq_left hτ.le, hx r, hx τ]
  exact this

set_option maxHeartbeats 1000000 in
/-- If `FieldOpRealized` and `HeatSemigroup` hold, then at `τ > 0` the derivative of `r ↦ heatX r ψ`
is `-sspHeatX τ ψ`, for every `ψ` in `X`. -/
theorem heat_hasDerivAt (h1 : FieldOpRealized) (h5 : HeatSemigroup) {τ : ℝ} (hτ : 0 < τ) (ψ : X) :
    HasDerivAt (fun r => heatX r ψ) (-(sspHeatX τ ψ)) τ := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun r => ‖r - τ‖ ^ 2) ?_
    (Asymptotics.isLittleO_pow_sub_sub τ one_lt_two)
  refine Asymptotics.IsBigO.of_bound (16 / τ ^ 2 * ‖ψ‖) ?_
  have hev : ∀ᶠ r in nhds τ, |r - τ| ≤ τ / 2 := by
    filter_upwards [Metric.ball_mem_nhds τ (half_pos hτ)] with r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    exact hr.le
  filter_upwards [hev] with r hr
  have := heat_expansion_norm h1 h5 hτ hr ψ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), sq_abs]
  refine this.trans (le_of_eq ?_)
  ring

theorem inner_bilinX (h6 : BilinExists) {τ : ℝ} (hτ : 0 < τ) (x y ψ : X) :
    inner ℝ (bilinX τ x y) ψ = bilinForm τ x y ψ := by
  have hh : 0 < τ ∧ ∃ B, BilinSpec τ B := ⟨hτ, h6 τ hτ⟩
  unfold bilinX
  rw [dite_eq_left hh]
  exact hh.2.choose_spec x y ψ

theorem inner_intervalIntegral {F : ℝ → X} {a t : ℝ} (hF : IntervalIntegrable F volume a t) (χ : X) :
    inner ℝ (∫ s in a..t, F s) χ = ∫ s in a..t, inner ℝ (F s) χ := by
  have := (innerSL ℝ χ).intervalIntegral_comp_comm hF
  simp only [innerSL_apply_apply] at this
  rw [real_inner_comm, ← this]
  congr 1
  funext s
  exact real_inner_comm _ _

/-- If twelve statements on the Fourier side hold, a weak solution `v` on `[a, b]` satisfies the
Duhamel formula tested against `heatX ε ψ`, for `ε > 0`. With `u s = embedX (v s)` and `t` in
`[a, b]`, `⟨u t, heatX ε ψ⟩ = ⟨u a, heatX (t - a + ε) ψ⟩ + ∫ₐᵗ ⟨bilinX (t - s + ε) (u s) (u s), ψ⟩
ds`. The statements are `FieldOpRealized`, `WeakInX`, `TestDenseGraph`, `HeatSemigroup`,
`BilinExists`, `BilinBound`, `BilinContinuous`, `PhiVelocity`, `TrilinearBound`,
`VelocityInvertsHalfSsp`, `VelocityExists` and `EmbedNegSsp`. -/
theorem varConst_inner (h1 : FieldOpRealized) (hW : WeakInX) (h2 : TestDenseGraph)
    (h5 : HeatSemigroup) (h6 : BilinExists) (h7 : BilinBound) (h8 : BilinContinuous)
    (h10 : PhiVelocity) (h12 : TrilinearBound) (h13 : VelocityInvertsHalfSsp)
    (h14 : VelocityExists) (h15 : EmbedNegSsp)
    {v : ℝ → Space → Space} {a b : ℝ} (hab : a < b) (W : IsWeakSolution v a b)
    {t : ℝ} (ht : t ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) (ψ : X) :
    inner ℝ (embedX (v t)) (heatX ε ψ) = inner ℝ (embedX (v a)) (heatX (t - a + ε) ψ) +
      ∫ s in a..t, inner ℝ (bilinX (t - s + ε) (embedX (v s)) (embedX (v s))) ψ := by
  have hu : ContinuousOn (fun s => embedX (v s)) (Icc a b) := W.2.1
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hwc : ContinuousOn (fun s => heatX (t - s + ε) ψ) (Icc a t) := by
    refine (h5.2.2.2.1 ψ).comp (by fun_prop : Continuous fun s : ℝ => t - s + ε).continuousOn ?_
    intro s hs
    simp only [mem_Ici]
    linarith [hs.2]
  have hG : ContinuousOn (fun s => inner ℝ (embedX (v s)) (heatX (t - s + ε) ψ)) (Icc a t) :=
    (hu.mono hsub).inner hwc
  have hG' : ContinuousOn (fun s => inner ℝ (bilinX (t - s + ε) (embedX (v s)) (embedX (v s))) ψ)
      (Icc a t) :=
    (bilin_curve_continuousOn h7 h8 (hu.mono hsub) (by fun_prop)
      (fun s hs => by linarith [hs.2])).inner continuousOn_const
  have hderiv : ∀ s ∈ Ioo a t, HasDerivAt (fun s => inner ℝ (embedX (v s)) (heatX (t - s + ε) ψ))
      (inner ℝ (bilinX (t - s + ε) (embedX (v s)) (embedX (v s))) ψ) s := by
    intro s hs
    have hτ : 0 < t - s + ε := by linarith [hs.2]
    have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hw : HasDerivAt (fun r => heatX (t - r + ε) ψ) (sspHeatX (t - s + ε) ψ) s := by
      have h0 : HasDerivAt (fun r : ℝ => t - r + ε) (-1) s :=
        ((hasDerivAt_id' s).const_sub t).add_const ε
      have := (heat_hasDerivAt h1 h5 hτ ψ).scomp s h0
      simpa [Function.comp_def] using this
    have hd := weak_deriv h1 hW h2 h12 h13 h14 h15 hab W (isSspOf_heat h1 h5 hτ ψ) hs'
    have hm := hasDerivAt_inner_moving (hu.continuousAt (Icc_mem_nhds hs'.1 hs'.2)) hw hd
    convert hm using 1
    rw [inner_bilinX h6 hτ]
    unfold bilinForm
    rw [trilinear_congr _ _ (h10 _ hτ ψ _ (isSspOf_heat h1 h5 hτ ψ))]
    ring
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hG hderiv
    (hG'.intervalIntegrable_of_Icc ht.1)
  rw [this]
  simp only [sub_self, zero_add]
  ring

end Internal.MildOfWeak

open Internal.MildOfWeak in
/-- If sixteen statements on the Fourier side hold, a weak solution `v` on `[a, b]`, `a < b`, gives
the mild solution `t ↦ embedX (v t)` on `[a, b]`. That is the proposition `MildOfWeak`:
`IsWeakSolution v a b` implies `IsMildX (fun t => embedX (v t)) a b`. The proof uses `WeakInX`,
`TestDenseGraph`, `FieldOpRealized`, `HeatSemigroup`, `BilinExists`, `BilinBound`,
`BilinContinuous`, `BilinShift`, `PhiVelocity`, `TrilinearBound`, `VelocityInvertsHalfSsp`,
`VelocityExists` and `EmbedNegSsp`; the hypotheses `TestDense`, `PhiBounds` and `EmbedLinear` are
not used. -/
theorem mildOfWeak (h1 : WeakInX) (h2 : TestDenseGraph) (_h3 : TestDense) (h4 : FieldOpRealized)
    (h5 : HeatSemigroup) (h6 : BilinExists) (h7 : BilinBound) (h8 : BilinContinuous)
    (h9 : BilinShift) (h10 : PhiVelocity) (_h11 : PhiBounds) (h12 : TrilinearBound)
    (h13 : VelocityInvertsHalfSsp) (h14 : VelocityExists) (h15 : EmbedNegSsp) (_h16 : EmbedLinear) :
    MildOfWeak := by
  intro v a b hab W
  refine ⟨W.2.1, fun t ht => ⟨bilin_intervalIntegrable h7 h8 W.2.1 ht, ?_⟩⟩
  beta_reduce
  have hint : IntervalIntegrable (fun s => bilinX (t - s) (embedX (v s)) (embedX (v s))) volume a t :=
    bilin_intervalIntegrable h7 h8 W.2.1 ht
  obtain ⟨Z, hZ⟩ : ∃ Z : X, Z = embedX (v t) - heatX (t - a) (embedX (v a)) -
      ∫ s in a..t, bilinX (t - s) (embedX (v s)) (embedX (v s)) := ⟨_, rfl⟩
  have key : ∀ ε, 0 < ε → inner ℝ Z (heatX ε Z) = 0 := by
    intro ε hε
    have hd := varConst_inner h4 h1 h2 h5 h6 h7 h8 h10 h12 h13 h14 h15 hab W ht hε Z
    have e1 : inner ℝ (heatX (t - a) (embedX (v a))) (heatX ε Z) =
        inner ℝ (embedX (v a)) (heatX (t - a + ε) Z) := by
      refine (h5.2.2.2.2.1 _ _ _).trans ?_
      rw [h5.2.1 (t - a) ε (sub_nonneg.2 ht.1) hε.le, ContinuousLinearMap.comp_apply]
    have e2 : inner ℝ (∫ s in a..t, bilinX (t - s) (embedX (v s)) (embedX (v s))) (heatX ε Z) =
        ∫ s in a..t, inner ℝ (bilinX (t - s + ε) (embedX (v s)) (embedX (v s))) Z := by
      refine (inner_intervalIntegral hint (heatX ε Z)).trans ?_
      apply intervalIntegral.integral_congr_ae
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton t)] with s hs hs'
      rw [uIoc_of_le ht.1] at hs'
      have hlt : s < t := lt_of_le_of_ne hs'.2 hs
      refine (h5.2.2.2.2.1 ε _ Z).symm.trans ?_
      have hb := h9 ε (t - s) hε.le (sub_pos.2 hlt) (embedX (v s)) (embedX (v s))
      rw [add_comm ε (t - s)] at hb
      exact congrArg (fun q => inner ℝ q Z) hb
    have s0 : inner ℝ Z (heatX ε Z) = inner ℝ (embedX (v t) - heatX (t - a) (embedX (v a)) -
        ∫ s in a..t, bilinX (t - s) (embedX (v s)) (embedX (v s))) (heatX ε Z) :=
      congrArg (fun q => inner ℝ q (heatX ε Z)) hZ
    have s1 := inner_sub_left (𝕜 := ℝ) (embedX (v t) - heatX (t - a) (embedX (v a)))
      (∫ s in a..t, bilinX (t - s) (embedX (v s)) (embedX (v s))) (heatX ε Z)
    have s2 := inner_sub_left (𝕜 := ℝ) (embedX (v t)) (heatX (t - a) (embedX (v a))) (heatX ε Z)
    linarith [s0, s1, s2, e1, e2, hd]
  have hZ0 : Z = 0 := by
    have hc : ContinuousWithinAt (fun ε => heatX ε Z) (Ici 0) 0 := h5.2.2.2.1 Z 0 (mem_Ici.2 (le_refl (0 : ℝ)))
    have hlim : Filter.Tendsto (fun ε => inner ℝ Z (heatX ε Z)) (nhdsWithin 0 (Ioi 0))
        (nhds (inner ℝ Z (heatX 0 Z))) :=
      Filter.Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds (hc.mono Ioi_subset_Ici_self).tendsto
    rw [h5.1, ContinuousLinearMap.id_apply] at hlim
    have h0 : Filter.Tendsto (fun ε => inner ℝ Z (heatX ε Z)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε hε => (key ε hε).symm)
    exact inner_self_eq_zero.1 (tendsto_nhds_unique hlim h0)
  rw [hZ, sub_sub, sub_eq_zero] at hZ0
  exact hZ0

end Breakdown.Freq
