/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ProfileVelocityHolder
public import EulerBlowup.Boundary.Stability.AxisBounds
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets

/-!
# The coupling of `η` to `ξ₁` through the Boussinesq profile velocity beyond `|x| = ν/2`

## Motivation

The Boussinesq estimate of `η₁`, used at the planar state of the Euler split, contains the term
`-v̄_x ξ₁` with the Boussinesq profile velocity. Beyond the circle `|x| = ν/2` the Euler energy
controls `ξ₁` only with the far weights. Is this term still small in the weights of `η`? (step 4
of the Euler outline, Part I, Section 6.4.8; questions `bb-steps` and `bb-euler`)

## The idea

In the one-point estimates of `η₁` for 3D Euler beyond `|x| = ν/2` (Chen and Hou, Part I,
Section 6.4.8), the energy `E_{4,m}` controls `ξ₁` only with the far weights
`ρ_{3,m} = p₆₅ |x|^{1/7}` and `p₉₂ |x|^{α_{g,n}}`, and the `η`-forcing of the Boussinesq estimates
at the planar state contains `-v̄_x ξ₁` with the derivative `v̄_x = ψ̄_xx` of the Boussinesq
profile velocity. This module proves the field `farXiProfile` of `OnePointComparisons`,
`ρ |v̄_x| |ξ₁| ≤ K (δ + ν^{-γ})` for `ρ = φ₂, φ_{g,2}`, `ν/2 ≤ |x| ≤ 2 S(t)` and `γ ≤ 1/32`.

The field `farXi` of `InnerComparisons` (`exists_farXiComparison`) bounds the coupling through the
3D velocity `v̄^E` of the truncated profile at the scale `C_l`. The difference `Δ = v̄^E_x - v̄_x`
is small by the comparisons of the profile velocities (`exists_profileVelocityComparison`,
`exists_profileVelocityHolderComparison`), and with the weights:

* `ρ ≤ 64 (ρ_far + |x₀|^{-1/2} ψ₁)` beyond the unit disc (`decayWeight_one_le_farWeight`);
* `ρ_far |ξ₁| ≤ E_*/μ_{g,3}` (`abs_remainder_xi_mul_farWeight_le`) and `|Δ| ≤ K σ`;
* `|x₀|^{-1/2} ψ₁ |Δ| ≤ K σ`: both `v̄^E_x = ∂₀²Ψ̄` and `v̄_x = ∂₀²ψ̄` are odd in `x₀`, so `Δ`
  vanishes at the foot `(0, x₁)`, and the weighted two-point comparison (6.62b) at the points
  `(s, x₁)`, `s → 0`, gives `ψ₁ |Δ| ≤ K σ x₀^{1/2}` (`abs_mul_axisWeight_le_of_far`; the foot is
  at distance at least `1` from the origin when `x₀ < 1`, `|x| ≥ 2`); for `x₀ ≥ 1` the one-point
  bound suffices;
* `|ξ₁| ≤ E_*/(μ_{g,3} p₉₂)` beyond the unit disc (`farWeight_ge`).

## Main results

* `exists_farXiProfileComparison`: the field `farXiProfile`. For `γ ≤ 1/32` there are `K ≥ 0`
  and `ν₁ ≥ 1`, chosen before `ν`, `δ`, the history and the time, such that under the bootstrap
  premise on `[0, t]`, at the points of the quadrant with `ν/2 ≤ |x| ≤ 2 S(t)` and for
  `ρ = φ₂, φ_{g,2}`, `ρ |v̄_x| |ξ₁| ≤ K (δ + ν^{-γ})` (all profiles with `P.Spec`, all data and
  budgets with the bundle and the vorticity budgets of the modes, all cutoffs and histories).

## Relations

The module uses `exists_farXiComparison` and `partialDeriv_rescaledVelocity_one_eq_zero`
(`FarCouplingComparison.lean`), `exists_profileVelocityComparison` (`InnerComparisons.lean`),
`exists_profileVelocityHolderComparison` (`ProfileVelocityHolder.lean`),
`abs_mul_axisWeight_le_of_far` (`AxisBounds.lean`) and the weight comparisons
`decayWeight_one_le_farWeight`, `farWeight_ge` (`InnerComparisons.lean`).
`exists_onePointComparisons` (`InnerInputs.lean`) uses the result for the field `farXiProfile`
of `OnePointComparisons` (`OnePointComparisons.lean`); with the field `farXi` it bounds the
coupling `ρ₂ |v̄_x + v_x| |ξ₁|` of the Euler forcing.

## What stays open

The vorticity budgets of the modes (`ModeVorticityCertificates`) are a hypothesis, with `P.Spec`
and the bundle. The constants `K` and `ν₁` are not computed. If `χ` is not a truncation cutoff
there is no bootstrap history and the statement holds with `K = 0`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.62), (6.74), Section 6.4.8.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Common
open scoped Topology

set_option linter.missingDocs true

/-- **`ψ̄_xx` vanishes on the axis**: for `f` `C²` on the open upper half-plane and odd in `x₀`
there, `∂₀²f(0, y) = 0` for `y > 0`. -/
private theorem partialDeriv_zero_zero_eq_zero_of_odd {f : ℝ^2 → ℝ}
    (hf : ContDiffOn ℝ 2 f upperHalfPlane)
    (hodd : IsReflectionEigenfunctionOn upperHalfPlane 0 (-1) f)
    {p : ℝ^2} (hp0 : p 0 = 0) (hp1 : 0 < p 1) : (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] f)) p = 0 := by
  have hUo : IsOpen upperHalfPlane := isOpen_upperHalfPlane
  have hσ : ∀ x ∈ upperHalfPlane, coordinateReflection 0 x ∈ upperHalfPlane := fun x hx ↦ by
    change 0 < (coordinateReflection 0 x) 1
    rw [coordinateReflection_zero_apply_one]; exact hx
  have h1 := hodd.partialDeriv_same hUo hσ (hf.differentiableOn (by norm_num))
  have hd1 : DifferentiableOn ℝ (∂[(0 : Fin 2)] f) upperHalfPlane :=
    (hf.partialDeriv 0 hUo (k := 1) (by norm_num)).differentiableOn (by norm_num)
  have h2 := h1.partialDeriv_same hUo hσ hd1
  rw [neg_neg] at h2
  exact IsReflectionEigenfunctionOn.eq_zero_of_apply_eq_zero
    (show IsReflectionEigenfunctionOn upperHalfPlane 0 (-1) _ from h2) hp1 hp0

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ}

/-- On the open upper half-plane the derivative `∂₀ū₁` of the profile velocity is `ψ̄_xx`. -/
private theorem partialDeriv_velocity_one_eq {y : ℝ^2} (hy : y ∈ upperHalfPlane) :
    (∂[(0 : Fin 2)] fun z ↦ P.velocity z 1) y =
      (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] P.streamFunction)) y := by
  have h := P.velocityDeriv_zero_one hy
  rwa [FrozenProfile.velocityDeriv, PDE.partialDerivWithin_of_mem_nhds _
    (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)] at h

/-- **The field `farXiProfile` of `OnePointComparisons`**, Part I, Section 6.4.8: from `P.Spec`,
the certificate bundle and the vorticity budgets of the modes, for `γ ≤ 1/32`, under the bootstrap
premise on `[0, t]`, at the points of the quadrant with `ν/2 ≤ |x| ≤ 2 S(t)` and for
`ρ = φ₂, φ_{g,2}`, `ρ |v̄_x| |ξ₁| ≤ K (δ + ν^{-γ})` with the derivative `v̄_x = ψ̄_xx` of the
Boussinesq profile velocity. The one-point estimates of `η₁` need it where the energy has only
the far weights of `ξ₁`. Proof: `|v̄_x| ≤ |v̄^E_x| + |Δ|` with the 3D velocity `v̄^E` of the
truncated profile; the first term is the field `farXi`; for the second, `ρ` is at most
`64 (ρ_far + |x₀|^{-1/2} ψ₁)`, the far weight is paid by the energy of `ξ₁`, and the axis weight
by the vanishing of `Δ` on the axis with its weighted two-point bound. -/
theorem exists_farXiProfileComparison (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D b) {ν₂ γ : ℝ} (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ x ∈ quadrant, ν / 2 ≤ ‖x‖ →
        ‖x‖ ≤ 2 * S.support t → ∀ ρ ∈ ({decayWeight 1, growWeight 1} : Set (ℝ^2 → ℝ)),
          ρ x * |P.velocityDeriv 0 1 x| * |(S.remainder t).xi x| ≤ K * (δ + ν ^ (-γ)) := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, 1, le_rfl, le_rfl, fun ν _ δ _ S t ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨K₁, ν₁a, hK₁, hν₁a, hfar⟩ := exists_farXiComparison hP C hV (χ := χ) (ν₂ := ν₂) hγ
  obtain ⟨K₂, ν₁b, hK₂, hν₁b, hpv⟩ :=
    exists_profileVelocityComparison (D := D) hP (χ := χ) (ν₂ := ν₂) hγ
  obtain ⟨K₃, ν₁c, hK₃, hν₁c, hph⟩ := exists_profileVelocityHolderComparison (D := D) (B := B)
    hP (χ := χ) (ν₂ := ν₂) (γ := γ) (by linarith)
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  have hg2 := growScale_pos 2
  set Eg := E / growScale 2 with hEg
  have hEg0 : 0 ≤ Eg := by positivity
  set p : ℝ := (growCoeff 2 1 : ℝ) with hp
  have hp0 : 0 < p := by norm_num [hp, growCoeff]
  set K₄ := max (2 * K₂) K₃ with hK₄
  have hK₄0 : 0 ≤ K₄ := (by positivity : (0 : ℝ) ≤ 2 * K₂).trans (le_max_left _ _)
  set K := K₁ + 64 * (Eg * K₂ + Eg / p * K₄) with hK
  have hK0 : 0 ≤ K := by positivity
  set ν₁ := max (max ν₁a ν₁b) (max ν₁c 4) with hν₁def
  have ha : ν₁a ≤ ν₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hb : ν₁b ≤ ν₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hc' : ν₁c ≤ ν₁ := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : 4 ≤ ν₁ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, ν₁, hK0, by linarith, fun ν hν δ hδ S t ht x hx hxν hxS ρ hρ ↦ ?_⟩
  have hν4 : 4 ≤ ν := h4.trans hν
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hinv : ∀ a, 0 < a → a ≤ ν₁ → δ ≤ a⁻¹ := fun a ha0 hal ↦
    hδ.trans (inv_anti₀ ha0 hal)
  have hσ0 : 0 ≤ δ + ν ^ (-γ) := add_nonneg hδ0.le (Real.rpow_nonneg hν0.le _)
  -- the comparison time
  have hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t
      ⟨ht.mem.1, le_rfl⟩).trans ht.energy_lt.le
  have htc : S.IsComparisonTime P D χ ν ν₂ δ t := ⟨ht.history, ht.mem, hEt⟩
  -- the scale and the radii
  set c := S.scale t with hcdef
  have hIP := hS.isSupportedRescaledStream_profile hP hν1 ht.mem
  have hc : 0 < c := hIP.scale_pos
  have hcS6 : c * (1 + S.support t) < 1 / 4 ^ 6 :=
    (hS.support t ht.mem).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have hxR4 : ‖x‖ < cutoffRadius c 4 := by
    refine lt_cutoffRadius_of_mul_lt hc ?_
    have h1 : c * ‖x‖ ≤ c * (2 * (1 + S.support t)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    have h256 : ((4 : ℝ) ^ 4)⁻¹ = 1 / 256 := by norm_num
    rw [h256]
    nlinarith
  have hxA : ‖x‖ ≤ S.activeRadius B t := by
    simp only [SplitHistory.activeRadius]
    have := le_max_right B.spaceTime.support 0
    linarith
  -- the point
  have hx0 : 0 < x 0 := hx.1
  have hx1 : 0 < x 1 := hx.2
  set r := ‖x‖ with hr
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hψ0 : 0 ≤ holderWeight 0 x := (holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)).le
  have hax0 : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  -- the energy bounds of `ξ₁`
  have hxo : x ∈ outerDomain ν := ⟨hx, hxν⟩
  have hξ : ∀ j, |(S.remainder t).xi x| * farWeight j x ≤ Eg := fun j ↦
    SplitHistory.abs_remainder_xi_mul_farWeight_le hEt j hxo
  have hξp : |(S.remainder t).xi x| ≤ Eg / p := by
    have hfar0 := farWeight_ge hr1 0
    have hr7 : 1 ≤ r ^ (1 / 7 : ℝ) := Real.one_le_rpow hr1 (by norm_num)
    have h' : |(S.remainder t).xi x| * p ≤ Eg := by
      have : p ≤ farWeight 0 x := by nlinarith
      exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans (hξ 0)
    rw [le_div_iff₀ hp0]; exact h'
  -- the velocities
  set vE := (∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c (S.profileStream t) y 1) with hvE
  set vB := (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] P.streamFunction)) with hvB
  have hvx : P.velocityDeriv 0 1 x = vB x := P.velocityDeriv_zero_one hx1
  set σ := δ + ν ^ (-γ) with hσ
  -- the one-point comparison
  have hΔ : |vE x - vB x| ≤ K₂ * σ := by
    have h := ((hpv ν (hb.trans hν) δ (hinv ν₁b (by linarith) hb) S t htc).1 x hx
      hxR4).partialDeriv 0 1
    rwa [partialDeriv_velocity_one_eq hx1] at h
  -- the axis bound of the difference
  have hΔa : |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * |vE x - vB x| ≤ K₄ * σ := by
    set q : ℝ^2 := EuclideanSpace.single 1 (x 1) with hqdef
    have hq0 : q 0 = 0 := by simp [hqdef]
    have hq1 : q 1 = x 1 := by simp [hqdef]
    have hqU : q ∈ upperHalfPlane := by change 0 < q 1; rw [hq1]; exact hx1
    have hΨ : ContDiff ℝ 2 (S.profileStream t) := hIP.stream.contDiff
    have hvEc : Continuous vE := by
      have h : vE = ∂[(0 : Fin 2)] (∂[(0 : Fin 2)] (S.profileStream t)) := by
        rw [hvE]; congr 1
      rw [h]
      exact ((hΨ.partialDeriv 0 (k := 1)).partialDeriv 0 (k := 0)).continuous
    have hψc : ContDiffAt ℝ 4 P.streamFunction q :=
      hP.streamFunction_regular.contDiffAt
        (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hqU)
    have hvBc : ContinuousAt vB q :=
      ((hψc.partialDeriv 0 (k := 3) (by norm_num)).partialDeriv 0 (k := 0)
        (by norm_num)).continuousAt
    have hvE0 : vE q = 0 :=
      partialDeriv_rescaledVelocity_one_eq_zero hΨ hIP.stream.odd hq0 (by rw [hq1]; exact hx1)
    have hvB0 : vB q = 0 :=
      partialDeriv_zero_zero_eq_zero_of_odd
        ((hP.streamFunction_regular.mono
          Boussinesq.upperHalfPlane_subset_closed).of_le (by norm_num))
        hP.isJetStream.odd hq0 hqU
    have hfar : ∀ z ∈ quadrant, 1 ≤ ‖z‖ → ‖z‖ ≤ ‖x‖ →
        |holderWeight 0 x * (vE x - vB x) - holderWeight 0 z * (vE z - vB z)| ≤
          K₃ * σ * ‖x - z‖ ^ (1 / 2 : ℝ) := fun z hz hz1 hzx ↦ by
      have h := (hph ν (hc'.trans hν) δ (hinv ν₁c (by linarith) hc') S t htc x hx z hz hxA
        (hzx.trans hxA)).far hr1 hz1 0 1
      rwa [partialDeriv_velocity_one_eq hx1, partialDeriv_velocity_one_eq hz.2] at h
    refine (abs_mul_axisWeight_le_of_far (d := fun y ↦ vE y - vB y) hx (by linarith)
      (hvEc.continuousAt.sub hvBc) (show vE q - vB q = 0 by rw [hvE0, hvB0, sub_self]) hΔ
      hfar).trans ?_
    rw [hK₄, max_mul_of_nonneg _ _ hσ0, mul_assoc]
  -- the coupling through the 3D velocity, field `farXi`
  have hρ0 : 0 ≤ ρ x := by
    rcases hρ with rfl | hρ
    · exact (decayWeight_pos 1 hx).le
    · rw [Set.mem_singleton_iff] at hρ; subst hρ; exact (growWeight_pos 1 hx).le
  have hF := hfar ν (ha.trans hν) δ (hinv ν₁a (by linarith) ha) S t ht x hx hxν ρ hρ
  have hF' : ρ x * |vE x| * |(S.remainder t).xi x| ≤ K₁ * σ := by
    refine le_trans ?_ hF
    have h1 : |vE x| ≤ |(∂[(0 : Fin 2)] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y 1) x| +
        |vE x| := le_add_of_nonneg_left (abs_nonneg _)
    have h2 : |(S.remainder t).xi x| ≤ |(S.remainder t).xi x| +
        |(∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x| := le_add_of_nonneg_right (abs_nonneg _)
    gcongr
  -- the weight
  obtain ⟨hwd, hwg⟩ := decayWeight_one_le_farWeight hr1
  have haψ0 : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x := mul_nonneg hax0 hψ0
  have hρw : ∃ j, ρ x ≤ 64 * (farWeight j x + |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x) := by
    rcases hρ with rfl | hρ
    · refine ⟨0, hwd.trans ?_⟩
      have : 0 ≤ farWeight 0 x + |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x :=
        add_nonneg (farWeight_nonneg 0 x) haψ0
      linarith
    · rw [Set.mem_singleton_iff] at hρ
      subst hρ
      exact ⟨1, hwg⟩
  obtain ⟨j, hρj⟩ := hρw
  -- the assembly
  set X := |(S.remainder t).xi x| with hX
  have hX0 : 0 ≤ X := abs_nonneg _
  have hD0 : 0 ≤ |vE x - vB x| := abs_nonneg _
  have htri : |vB x| ≤ |vE x| + |vE x - vB x| := by
    have := abs_sub_abs_le_abs_sub (vE x) (vB x)
    have := abs_sub_comm (vE x) (vB x)
    linarith [abs_sub_abs_le_abs_sub (vB x) (vE x), abs_sub_comm (vB x) (vE x)]
  have hfj := farWeight_nonneg j x
  rw [hvx]
  calc ρ x * |vB x| * X ≤ ρ x * (|vE x| + |vE x - vB x|) * X := by gcongr
    _ = ρ x * |vE x| * X + ρ x * (|vE x - vB x| * X) := by ring
    _ ≤ K₁ * σ + 64 * (farWeight j x + |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x) *
          (|vE x - vB x| * X) := by
        gcongr
    _ = K₁ * σ + 64 * ((X * farWeight j x) * |vE x - vB x| +
          (|x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * |vE x - vB x|) * X) := by ring
    _ ≤ K₁ * σ + 64 * (Eg * (K₂ * σ) + K₄ * σ * (Eg / p)) := by
        have t1 : (X * farWeight j x) * |vE x - vB x| ≤ Eg * (K₂ * σ) :=
          mul_le_mul (hξ j) hΔ hD0 hEg0
        have t2 : (|x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * |vE x - vB x|) * X ≤
            K₄ * σ * (Eg / p) :=
          mul_le_mul hΔa hξp hX0 (mul_nonneg hK₄0 hσ0)
        linarith
    _ = K * σ := by rw [hK]; ring

end Euler.BoundaryBlowup
