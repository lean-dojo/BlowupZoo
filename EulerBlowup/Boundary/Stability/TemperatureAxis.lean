/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.StateEvolution
public import EulerBlowup.Boundary.Stability.Rate
public import PDE.Analysis.Evolution.ODE.Linear.OffCountable
public import BoussinesqBlowup.Boundary.Stability.StrainRegularity
public import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The temperature gradient on the inner part of the axis

## Motivation

The inner weights of the component `ξ₁ = θ_y` of the energy have the factor `|x₁|^{-1/2}`, so
the energy is finite only if `θ_y` vanishes on the axis `x = 0` inside the circle `|x| = ν/2`.
The data have this property. Does the Euler solution keep it at later times? (step 4 of the
Euler outline, the modified energy of Part I (6.74)-(6.75); questions `bb-steps` and
`bb-euler`)

## The idea

For 3D Euler the truncated profile `θ̄₀ = χ_ν (m_ν + θ̄)` of Part I (6.64) need not have
`∂_y θ̄₀(0, y) = 0` in the transition `ν ≤ y ≤ 2ν` of the cutoff, so `ξ = θ_y` need not vanish
on the axis `x = 0` there. The modified energy `E_{4,m}` (Part I (6.74)-(6.75)) keeps the
weights `φ₃`, `φ_{g,3}` with the factor `|x₁|^{-1/2}` only inside the circle `|x| = ν/2`, and
there the data satisfy `∂_y θ₀(0, y) = 0` (`IsAdmissibleData.temperature_axis`). This module
shows that the condition persists along a bootstrap history: `∂_y θ(0, y, t) = 0` for
`0 ≤ y < ν/2` and `t ∈ [0, T₀]`.

On the axis `θ_x = 0` (the temperature is even in `x`) and the particle field of the history
is tangent to the axis, so `g(t, y) = θ_y(0, y, t)` solves the transport equation
`g_t + w g_y = (c_θ - ∂_y w) g` along the axis, `w = v_y` the vertical component of the
particle field: the term `∂_y v · ∇θ` reduces to `∂_y w g`. The backward characteristics of
the particle field from a point `(0, y)` with `0 < y < ν/2` stay on the axis (the horizontal
velocity vanishes there) and inside the circle: the field points outward at `(0, ν/2)`
(Assumption 2, with the particle field equal to the transport field `c_l x + u_tot` there by
Assumption 1'), so a characteristic cannot have entered through `y = ν/2` (last exit). Along
them `g` solves a linear equation with a bounded coefficient and starts from `0`, so it
vanishes (`PDE.Analysis.Evolution.eqOn_zero_of_norm_deriv_le_off_countable`).

## Main results

* `SplitHistory.IsBootstrapHistory.partialDeriv_temperature_eq_zero_of_axis`:
  `∂_y θ(0, y, t) = 0` for `0 ≤ y < ν/2` and every `t` of the horizon `[0, T₀]` (all bootstrap
  histories; no hypothesis on the profile or on the bundle).

## Relations

The condition of the data is `IsAdmissibleData.temperature_axis`
(`Interfaces/Statements.lean`). The particle field `IsRescaledParticleField` is defined in
`RescaledParticleField.lean`, and the joint derivative of the temperature gradient is
`SplitHistory.IsSupportedHistory.hasFDerivAt_partialDeriv_temperature`
(`StateEvolution.lean`). The uniqueness for the linear equation is
`PDE.Analysis.Evolution.eqOn_zero_of_norm_deriv_le_off_countable` of PDEAtlas.

`EnergyRegularity.lean` uses the result for the vanishing of `ξ₁` on the axis inside
`|x| = ν/2`, and `OriginJetEvolution.lean` for the jets of the temperature at the origin.

## What stays open

Nothing in this module. The statement is for `0 ≤ y < ν/2` only: beyond the circle `θ_y` need
not vanish on the axis.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.64), (6.71), (6.74),
  Section 6.5.
-/

@[expose] public noncomputable section

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Analysis
  PDE.Hyperbolic.Transport
open Boussinesq.HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

namespace SplitHistory

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ} {ν ν₂ δ : ℝ}

/-- A continuous function on the plane vanishing at the points `(0, y)`, `0 < y < c`, vanishes at
every `(0, y)` with `0 ≤ y < c` (the wall point by continuity). -/
private theorem eq_zero_of_forall_axis_pos {g : ℝ^2 → ℝ} (hc : Continuous g) {c : ℝ}
    (key : ∀ y : ℝ, 0 < y → y < c → g (EuclideanSpace.single 1 y) = 0) {x : ℝ^2}
    (hx0 : x 0 = 0) (hx1 : 0 ≤ x 1) (hxν : x 1 < c) : g x = 0 := by
  have hxe : x = EuclideanSpace.single (1 : Fin 2) (x 1) := by
    ext i; fin_cases i <;> simp [hx0]
  rcases hx1.lt_or_eq with hpos | hzero
  · rw [hxe]; exact key _ hpos hxν
  · have hx : x = 0 := by rw [hxe, ← hzero]; simp
    subst hx
    have hν0 : 0 < c := hzero ▸ hxν
    have hlim : Tendsto (fun y : ℝ ↦ EuclideanSpace.single (1 : Fin 2) y) (𝓝[>] 0)
        (𝓝 (0 : ℝ^2)) := by
      have hfun : (fun y : ℝ ↦ EuclideanSpace.single (1 : Fin 2) y) =
          fun y : ℝ ↦ y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        funext y; ext i; fin_cases i <;> simp
      have : Continuous fun y : ℝ ↦ y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
        continuous_id.smul continuous_const
      rw [hfun]
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), g (EuclideanSpace.single 1 y) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hν0] with y hy
      exact key y hy.1 hy.2
    exact tendsto_nhds_unique ((hc.tendsto 0).comp hlim)
      (tendsto_const_nhds.congr' (hev.mono fun y hy ↦ hy.symm))

/-- **The backward characteristic from the axis stays on the axis and above the wall**: a
characteristic `γ` of the particle field on `[0, t]` ending at `(0, y)`, `y > 0`, has `γ(s)₀ = 0`
and `γ(s)₁ > 0` (the faces are tangent and the field is Lipschitz). -/
private theorem characteristic_mem_axis {sol : VorticityStreamFields} {scale cl : ℝ → ℝ}
    {T : ℝ≥0∞} {v : ℝ → ℝ^2 → ℝ^2} (hv : IsRescaledParticleField sol scale cl T v) {t y : ℝ}
    (ht : 0 ≤ t) (hlife : ∀ s ∈ Icc 0 t, s ∈ lifeSpan T) {K : ℝ≥0}
    (hK : IsTangentLipschitzField univ v 0 t K) {γ : ℝ → ℝ^2}
    (hγ : ∀ s ∈ Icc 0 t, γ s ∈ closedOrthant univ ∧ HasDerivAt γ (v s (γ s)) s)
    (hγt : γ t = EuclideanSpace.single 1 y) (hy : 0 < y) :
    ∀ s ∈ Icc 0 t, γ s 0 = 0 ∧ 0 < γ s 1 := by
  have hγC : ∀ s ∈ Icc 0 t, 0 ≤ γ s 0 ∧ 0 ≤ γ s 1 := fun s hs ↦
    ⟨(hγ s hs).1 0 (mem_univ _), (hγ s hs).1 1 (mem_univ _)⟩
  have hγd (i : Fin 2) : ∀ s ∈ Icc 0 t, HasDerivAt (fun s ↦ γ s i) (v s (γ s) i) s :=
    fun s hs ↦ (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hγ s hs).2
  have hγ0 : ∀ s ∈ Icc 0 t, γ s 0 = 0 := by
    have hb : ∀ s ∈ Icc 0 t, |v s (γ s) 0| ≤ K * |γ s 0| := by
      intro s hs
      set q : ℝ^2 := EuclideanSpace.single (1 : Fin 2) (γ s 1)
      have hqC : q ∈ closedOrthant (univ : Set (Fin 2)) := by
        intro j _
        fin_cases j <;> simp [q, (hγC s hs).2]
      have hvq : v s q 0 = 0 :=
        hv.tangent_axis s (hlife s hs) q (by simp [q, (hγC s hs).2]) (by simp [q])
      have hL := (hK.lipschitzOnWith s hs).norm_sub_le (hγ s hs).1 hqC
      have h1 : |v s (γ s) 0 - v s q 0| ≤ ‖v s (γ s) - v s q‖ := by
        simpa using abs_apply_le_norm (v s (γ s) - v s q) 0
      rw [norm_sub_single_one] at hL
      rw [hvq, sub_zero] at h1
      exact h1.trans hL
    exact fun s hs ↦ eqOn_zero_of_abs_deriv_le (hγd 0) hb (right_mem_Icc.2 ht)
      (by rw [hγt]; simp) hs
  have hb : ∀ s ∈ Icc 0 t, |v s (γ s) 1| ≤ K * |γ s 1| := by
    intro s hs
    have h0C : (0 : ℝ^2) ∈ closedOrthant (univ : Set (Fin 2)) := fun j _ ↦ by simp
    have hv0 : v s 0 1 = 0 := hv.tangent_wall s (hlife s hs) 0 (by simp)
    have hL := (hK.lipschitzOnWith s hs).norm_sub_le (hγ s hs).1 h0C
    have h1 : |v s (γ s) 1 - v s 0 1| ≤ ‖v s (γ s) - v s 0‖ := by
      simpa using abs_apply_le_norm (v s (γ s) - v s 0) 1
    have hn : ‖γ s - 0‖ = |γ s 1| := by
      rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two, hγ0 s hs]
      simp [Real.sqrt_sq_eq_abs]
    rw [hv0, sub_zero] at h1
    rw [hn] at hL
    exact h1.trans hL
  exact fun s hs ↦ ⟨hγ0 s hs, pos_of_abs_deriv_le (hγd 1) hb (right_mem_Icc.2 ht)
    (by rw [hγt]; simpa using hy) s hs⟩

/-- **The last exit is outgoing**: a function on `[0, t]` with `f t < c`, whose derivative is
positive wherever `f = c`, stays below `c` on `[0, t]`. -/
private theorem lt_of_hasDerivAt_pos_of_eq {f f' : ℝ → ℝ} {t c : ℝ}
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt f (f' s) s) (hft : f t < c)
    (hout : ∀ s ∈ Icc 0 t, f s = c → 0 < f' s) : ∀ s ∈ Icc 0 t, f s < c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s₀, hs₀, hs₀ν⟩ := hcon
  set A : Set ℝ := {s | s ∈ Icc 0 t ∧ c ≤ f s} with hAdef
  have hγc : ContinuousOn f (Icc 0 t) := fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt
  have hAc : IsClosed A := by
    have := hγc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := c))
    simpa [hAdef, preimage, Set.inter_def] using this
  have hAne : A.Nonempty := ⟨s₀, hs₀, hs₀ν⟩
  have hAb : BddAbove A := ⟨t, fun s hs ↦ hs.1.2⟩
  set s₁ := sSup A with hs₁def
  have hs₁A : s₁ ∈ A := hAc.csSup_mem hAne hAb
  have hs₁t : s₁ < t := by
    refine lt_of_le_of_ne hs₁A.1.2 fun he ↦ ?_
    have := hs₁A.2
    rw [he] at this
    linarith
  have hafter : ∀ s ∈ Ioc s₁ t, f s < c := by
    intro s hs
    by_contra hle
    push Not at hle
    have := le_csSup hAb ⟨⟨hs₁A.1.1.trans hs.1.le, hs.2⟩, hle⟩
    linarith [hs.1]
  have hs₁eq : f s₁ = c := by
    refine le_antisymm ?_ hs₁A.2
    have hlim : Tendsto f (𝓝[>] s₁) (𝓝 (f s₁)) :=
      (hd s₁ hs₁A.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hs₁t] with s hs
    exact (hafter s ⟨hs.1, hs.2.le⟩).le
  -- the derivative is positive there, so `f > c` just after `s₁`
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hd s₁ hs₁A.1)).eventually
    (lt_mem_nhds (hout s₁ hs₁A.1 hs₁eq))
  have hev : ∀ᶠ s in 𝓝[>] s₁, 0 < slope f s₁ s ∧ s ∈ Ioo s₁ t :=
    (hslope.filter_mono (nhdsGT_le_nhdsNE s₁)).and (Ioo_mem_nhdsGT hs₁t)
  obtain ⟨s, hs, hsI⟩ := hev.exists
  rw [slope_def_field] at hs
  have hpos : 0 < f s - f s₁ := by
    have hd : 0 < s - s₁ := sub_pos.2 hsI.1
    exact (div_pos_iff_of_pos_right hd).1 hs
  have := hafter s ⟨hsI.1, hsI.2.le⟩
  linarith

/-- **The vertical temperature gradient vanishes on the inner part of the axis** along a bootstrap
history: `∂_y θ(0, y, t) = 0` for `0 ≤ y < ν/2` and `t ∈ [0, T₀]`, from the condition of the data
(`IsAdmissibleData.temperature_axis`), the transport along the axis by the particle field and the
outgoing condition at `(0, ν/2)` (Assumption 2). It matters because the inner weights of `ξ₁`
are singular on the axis. Proof: `θ_y` solves a linear equation along the backward
characteristic on the axis, which stays inside the circle, and its value at time zero is `0`. -/
theorem IsBootstrapHistory.partialDeriv_temperature_eq_zero_of_axis
    (h : S.IsBootstrapHistory P D χ ν ν₂ δ) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) {x : ℝ^2}
    (hx0 : x 0 = 0) (hx1 : 0 ≤ x 1) (hxν : x 1 < ν / 2) :
    (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z t) x = 0 := by
  obtain ⟨S₀, k, α, ω₀, θ₀, T, hA, hT⟩ := h.admissible
  obtain ⟨v, hv⟩ := hA.particleField
  have hsub := Icc_subset_lifeSpan hT
  have hk := hA.order
  have hθ2 : ∀ s ∈ Icc 0 S.horizon, ContDiff ℝ 2 (fun z ↦ S.sol.temperature z s) := fun s hs ↦
    ((hA.slices s (hsub hs)).2.1).of_le (by exact_mod_cast (show 2 ≤ k + 1 by omega))
  -- the inner circle lies in the disc where the particle field is the transport field
  have hscale : ∀ s ∈ Icc 0 S.horizon, ν / 2 < 1 / (8 * S.scale s) := by
    intro s hs
    have hsm := (h.support s hs).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hνS := h.support_ge.trans (S.support_zero_le s)
    have hc := hA.solution.scale_pos s (hsub hs)
    change S.scale s * (1 + S.support s) < 1 / 4 ^ 6 at hsm
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  -- the points of the axis strictly above the wall suffice
  suffices key : ∀ y : ℝ, 0 < y → y < ν / 2 →
      (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z t) (EuclideanSpace.single 1 y) = 0 from
    eq_zero_of_forall_axis_pos (((hθ2 t ht).of_le (by norm_num)).continuous_partialDeriv 1) key
      hx0 hx1 hxν
  intro y hy0 hyν
  set p : ℝ^2 := EuclideanSpace.single (1 : Fin 2) y with hp
  have hp0 : p 0 = 0 := by simp [hp]
  have hp1 : p 1 = y := by simp [hp]
  -- the data at time zero, near a point of the open upper half-plane
  have hdata : ∀ q : ℝ^2, q 0 = 0 → 0 < q 1 → q 1 < ν / 2 →
      (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z 0) q = 0 := by
    intro q hq0 hq1 hqν
    have heq : (fun z ↦ S.sol.temperature z 0) =ᶠ[𝓝 q] θ₀ := by
      filter_upwards [isOpen_upperHalfPlane.mem_nhds (show q ∈ upperHalfPlane from hq1)]
        with z hz
      exact (hA.initial z (le_of_lt hz)).2
    rw [(heq.partialDeriv 1).eq_of_nhds]
    exact hA.data.temperature_axis q hq0 hq1.le hqν
  rcases ht.1.lt_or_eq with htpos | ht0
  swap
  · subst ht0
    exact hdata p hp0 (by rw [hp1]; exact hy0) (by rw [hp1]; exact hyν)
  -- the backward characteristic of the particle field from `p`
  have htL : t ∈ lifeSpan T := hsub ht
  have hsub' : Icc 0 t ⊆ Icc 0 S.horizon := Icc_subset_Icc_right ht.2
  obtain ⟨K, hK⟩ := hv.exists_isTangentLipschitzField le_rfl htL
  have hpC : p ∈ closedOrthant (univ : Set (Fin 2)) := by
    intro j _
    fin_cases j <;> simp [hp, hy0.le]
  obtain ⟨γ, hγt, hγ, -⟩ := hK.exists_backward_characteristic (right_mem_Icc.2 ht.1) hpC
  have hγC : ∀ s ∈ Icc 0 t, 0 ≤ γ s 0 ∧ 0 ≤ γ s 1 := fun s hs ↦
    ⟨(hγ s hs).1 0 (mem_univ _), (hγ s hs).1 1 (mem_univ _)⟩
  have hγd (i : Fin 2) : ∀ s ∈ Icc 0 t, HasDerivAt (fun s ↦ γ s i) (v s (γ s) i) s :=
    fun s hs ↦ (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hγ s hs).2
  -- the characteristic stays on the axis and above the wall
  have hax := characteristic_mem_axis hv ht.1 (fun s hs ↦ hsub (hsub' hs)) hK hγ hγt hy0
  have hγ0 : ∀ s ∈ Icc 0 t, γ s 0 = 0 := fun s hs ↦ (hax s hs).1
  have hγ1 : ∀ s ∈ Icc 0 t, 0 < γ s 1 := fun s hs ↦ (hax s hs).2
  have hγn : ∀ s ∈ Icc 0 t, ‖γ s‖ = γ s 1 := by
    intro s hs
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hγ0 s hs]
    simp [Real.sqrt_sq_eq_abs, abs_of_pos (hγ1 s hs)]
  -- and inside the circle `|x| = ν/2`: the last exit through the circle is outgoing
  have hγν : ∀ s ∈ Icc 0 t, γ s 1 < ν / 2 := by
    refine lt_of_hasDerivAt_pos_of_eq (f := fun s ↦ γ s 1) (hγd 1)
      (show γ t 1 < ν / 2 by rw [hγt, hp1]; exact hyν) fun s₁ hs₁ hs₁eq ↦ ?_
    change γ s₁ 1 = ν / 2 at hs₁eq
    change 0 < v s₁ (γ s₁) 1
    have hs₁I : s₁ ∈ Icc 0 S.horizon := hsub' hs₁
    have hnorm : ‖γ s₁‖ = ν / 2 := by rw [hγn s₁ hs₁, hs₁eq]
    have hvx := hv.eq_transportField s₁ (hsub hs₁I) (γ s₁) (hγC s₁ hs₁).2
      (by rw [hnorm]; exact hscale s₁ hs₁I)
    have hout := h.outgoing s₁ hs₁I (γ s₁) (hγC s₁ hs₁).2 hnorm
    rw [hγ0 s₁ hs₁, hs₁eq] at hout
    have hν0 : 0 < ν / 2 := hs₁eq ▸ hγ1 s₁ hs₁
    rw [hvx]
    simp only [transportField, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hs₁eq]
    nlinarith
  -- `θ_y` along the characteristic
  set F : ℝ → ℝ := fun s ↦ (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z s) (γ s) with hFdef
  have hFc : ContinuousOn F (Icc 0 t) := by
    have hc := (hA.continuousOn_partialDeriv_temperature 1).comp
      (f := fun s : ℝ ↦ (γ s, s))
      ((continuousOn_of_forall_continuousAt fun s hs ↦ (hγ s hs).2.continuousAt).prodMk
        continuousOn_id) fun s hs ↦ ⟨mem_univ _, hsub (hsub' hs)⟩
    exact hc
  have hF0 : F 0 = 0 :=
    hdata (γ 0) (hγ0 0 (left_mem_Icc.2 ht.1)) (hγ1 0 (left_mem_Icc.2 ht.1))
      (hγν 0 (left_mem_Icc.2 ht.1))
  -- bounds of the rate and of the gradient of the particle field
  have hcl : ContinuousOn S.cl (Icc 0 t) :=
    continuousOn_const.congr fun s hs ↦ hA.spatialRate s (hsub (hsub' hs))
  have hcθ : ContinuousOn S.cθ (Icc 0 t) :=
    (hcl.add (continuousOn_const.mul (hv.continuousOn_vorticityRate hA.solution htL hcl))).congr
      fun s hs ↦ (hA.solution.normalization s (hsub (hsub' hs))).2.2.2
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcθ
  have hDv : ContinuousOn (fun q : ℝ × ℝ^2 ↦ fderiv ℝ (v q.1) q.2) (Icc 0 t ×ˢ univ) :=
    isSmoothFamilyOn_zero_iff.mp
      (isSmoothFamilyOn_succ_iff.mp ((hv.smooth t htL).mono (n := 1) (by norm_num))).2.2
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : ℝ^2) ν))
    |>.exists_bound_of_continuousOn (hDv.mono (prod_mono subset_rfl (subset_univ _)))
  -- the equation along the characteristic
  have hFd : ∀ s ∈ Ioo 0 t \ ∅, ∃ F', HasDerivAt F F' s ∧ ‖F'‖ ≤ (M₁ + M₂) * ‖F s‖ := by
    intro s hs
    have hsI : s ∈ Icc 0 t := Ioo_subset_Icc_self hs.1
    have hsH : s ∈ Ioo 0 S.horizon := ⟨hs.1.1, hs.1.2.trans_le ht.2⟩
    have hsI' : s ∈ Icc 0 S.horizon := hsub' hsI
    have hsL := hsub hsI'
    set q := γ s with hq
    have hq0 : q 0 = 0 := hγ0 s hsI
    have hq1 : 0 < q 1 := hγ1 s hsI
    have hqν : ‖q‖ < 1 / (8 * S.scale s) := by
      rw [hγn s hsI]; exact (hγν s hsI).trans (hscale s hsI')
    have hΘ := h.toIsSupportedHistory.hasFDerivAt_partialDeriv_temperature hsH hq1 1
    have hpath : HasDerivAt (fun r ↦ (γ r, r)) (v s q, (1 : ℝ)) s :=
      (hγ s hsI).2.prodMk (hasDerivAt_id s)
    have hcomp := hΘ.comp_hasDerivAt (f := fun r ↦ (γ r, r)) s hpath
    refine ⟨_, hcomp, ?_⟩
    -- the tendency with the particle field near `q`
    have hopen : IsOpen {z : ℝ^2 | 0 < z 1 ∧ ‖z‖ < 1 / (8 * S.scale s)} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) :
        ℝ^2 →L[ℝ] ℝ).continuous).inter (isOpen_lt continuous_norm continuous_const)
    have hnhds := hopen.mem_nhds ⟨hq1, hqν⟩
    have hv2 : ContDiff ℝ 2 (v s) := (hv.smooth t htL).contDiff hsI
    have hθ := hθ2 s hsI'
    have hDΘ : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ S.sol.temperature z s)) q :=
      (hθ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero q
    have hΘd : DifferentiableAt ℝ (fun z ↦ S.sol.temperature z s) q :=
      hθ.differentiable (by norm_num) q
    have hsymm := (hθ.contDiffAt (x := q)).isSymmSndFDerivAt (by norm_num)
    set e : ℝ^2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ) with he
    have hTeq : S.temperatureTendency s =ᶠ[𝓝 q] fun z ↦
        S.cθ s * S.sol.temperature z s -
          fderiv ℝ (fun z ↦ S.sol.temperature z s) z (v s z) := by
      filter_upwards [hnhds] with z hz
      rw [temperatureTendency, hv.eq_transportField s hsL z hz.1.le hz.2]
    have hFt : HasFDerivAt (fun z ↦
        S.cθ s * S.sol.temperature z s - fderiv ℝ (fun z ↦ S.sol.temperature z s) z (v s z))
        (S.cθ s • fderiv ℝ (fun z ↦ S.sol.temperature z s) q -
          ((fderiv ℝ (fun z ↦ S.sol.temperature z s) q).comp (fderiv ℝ (v s) q) +
            (fderiv ℝ (fderiv ℝ (fun z ↦ S.sol.temperature z s)) q).flip (v s q))) q :=
      (hΘd.hasFDerivAt.const_mul (S.cθ s)).sub
        (hDΘ.hasFDerivAt.clm_apply ((hv2.differentiable (by norm_num)) q).hasFDerivAt)
    have hT1 : (∂[(1 : Fin 2)] (S.temperatureTendency s)) q =
        S.cθ s * F s - fderiv ℝ (fun z ↦ S.sol.temperature z s) q (fderiv ℝ (v s) q e) -
          fderiv ℝ (fderiv ℝ (fun z ↦ S.sol.temperature z s)) q e (v s q) := by
      rw [(hTeq.partialDeriv 1).eq_of_nhds]
      change fderiv ℝ _ q e = _
      rw [hFt.fderiv]
      simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, smul_eq_mul]
      have hFs : F s = fderiv ℝ (fun z ↦ S.sol.temperature z s) q e := rfl
      rw [hFs]
      ring
    have hdθ1 : fderiv ℝ (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z s) q (v s q) =
        fderiv ℝ (fderiv ℝ (fun z ↦ S.sol.temperature z s)) q e (v s q) := by
      have h1 : HasFDerivAt (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z s)
          ((fderiv ℝ (fun z ↦ S.sol.temperature z s) q).comp (0 : ℝ^2 →L[ℝ] ℝ^2) +
            (fderiv ℝ (fderiv ℝ (fun z ↦ S.sol.temperature z s)) q).flip e) q :=
        hDΘ.hasFDerivAt.clm_apply (hasFDerivAt_const _ q)
      rw [h1.fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
        ContinuousLinearMap.flip_apply]
      exact hsymm.eq _ _
    -- `θ_x = 0` on the axis
    have hθx : (∂[(0 : Fin 2)] fun z ↦ S.sol.temperature z s) q = 0 :=
      (hA.symmetric s hsL).2.partialDeriv_zero_eq_zero hq0 hq1.le hΘd
    have hcoord : fderiv ℝ (fun z ↦ S.sol.temperature z s) q (fderiv ℝ (v s) q e) =
        F s * fderiv ℝ (v s) q e 1 := by
      rw [fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two, hθx, zero_mul, zero_add]
    have hval : (((fderiv ℝ (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z s) q).comp
          (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ) +
        ((∂[(1 : Fin 2)] (S.temperatureTendency s)) q • (1 : ℝ →L[ℝ] ℝ)).comp
          (ContinuousLinearMap.snd ℝ (ℝ^2) ℝ)) (v s q, 1)) =
        (S.cθ s - fderiv ℝ (v s) q e 1) * F s := by
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
      rw [hdθ1, hT1, hcoord]
      ring
    rw [hval, norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hqB : q ∈ closedBall (0 : ℝ^2) ν := by
      rw [mem_closedBall_zero_iff, hγn s hsI]
      linarith [hγν s hsI]
    have h₁ : |S.cθ s| ≤ M₁ := by simpa using hM₁ s hsI
    have h₂ : ‖fderiv ℝ (v s) q‖ ≤ M₂ := hM₂ (s, q) ⟨hsI, hqB⟩
    have h₃ : |fderiv ℝ (v s) q e 1| ≤ ‖fderiv ℝ (v s) q‖ := by
      have := abs_apply_le_norm (fderiv ℝ (v s) q e) 1
      refine this.trans ?_
      simpa [he] using (fderiv ℝ (v s) q).le_opNorm e
    calc |S.cθ s - fderiv ℝ (v s) q e 1| ≤ |S.cθ s| + |fderiv ℝ (v s) q e 1| := abs_sub _ _
      _ ≤ M₁ + M₂ := add_le_add h₁ (h₃.trans h₂)
  have hzero := PDE.Analysis.Evolution.eqOn_zero_of_norm_deriv_le_off_countable (E := ℝ)
    countable_empty hFc hF0 hFd
  have := hzero (right_mem_Icc.2 ht.1)
  simpa [hFdef, hγt] using this

end SplitHistory

end Euler.BoundaryBlowup
