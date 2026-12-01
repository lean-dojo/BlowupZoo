/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.SelfSimilar.BaseZoom
import Questions.NavierStokes

/-!
# The zoom with two lengths: the base flow along the scaling of the similarity variables

## Motivation

What does a zoom into the singular point see when it uses the two lengths of the core of the
flow, `√(1 - t)` across the axis and `(1 - t)^(1/2 - h)` along it? This is a part of
question `zoom` (Hou's fifth question) and of the thought experiment `zoom` of the site (zoom
into the singular point). At these lengths and the speed `(1 - t)^(-(1/2 + h))` the base flow
converges to a profile that, by its definition, depends on all three coordinates; its axial
velocity and `r` times its swirl have error bounds of order `(1 - t)^(2h)`. For the velocity
of the construction only the vector statement, with the bound `C (1 - t)^h`, is proved, off
the active cone. No lower bound for an error is proved.

## The idea

The similarity variables `(X, η)` are invariant under the scaling
`(τ, s, z) ↦ (Q τ, Q s, Q^D z)` of the remaining time `τ = 1 - t`, the variable `s = r² / 2` and
the height `z`, with `D = 1/2 - h`, and the similarity scale `q` is multiplied by `Q`. So a
physical profile `q^b ·` (cut series) is, up to the factor `Q^b`, its coefficient of order zero
plus a correction of size at most `C Q^(2h) q^(b + 2h)`: along this scaling the axial velocity
and `r` times the swirl of the base flow have error bounds of order `Q^(2h)`, with no loss from
the similarity angle.

In space the scaling is the dilation `dilate h τ y = (√τ y₀, √τ y₁, τ^D y₂)`. The limits are
the leading fields at the time `0`, which depend on `y₂`. The zoom of `BaseZoom.lean` uses the
length `√τ` in every direction; it is this dilation at the height `τ^h y₂`, which tends to `0`,
and that is why its limit is columnar and its bound is `C τ^h`. The radial velocity is at most
`C τ^(-1/2)`, below the speed `τ^(-(1/2 + h))` by `τ^h`: in the vector statement it is an error
term, which gives the vector error bound `C τ^h`. No lower bound or optimality is proved here.

## Main results

Here `(q₁, X₁, η₁)` are the similarity variables of `(0, y)`, `X_max` is
`AnnularSlowBase.boxRadius W upper` and `u_B` is a base flow of Section 5.

* **definition** `NavierStokes.SelfSimilar.AnisotropicZoom.dilate`: the point
  `dilate h τ y = (√τ y₀, √τ y₁, τ^D y₂)`, `D = 1/2 - h`.
* **definition** `NavierStokes.SelfSimilar.AnisotropicZoom.leadingField`: the leading field
  `V₁ (y) = Ω₁ (-y₁, y₀, 0) + U₁ e_z` of a base flow at the time `0`.
* **general lemma** `NavierStokes.SelfSimilar.AnisotropicZoom.exists_physicalProfile_scale`: for
  every family of smooth coefficients with an admissible schedule and `0 < h < 1/2`, on the
  rectangle `0 ≤ X ≤ κ`,
  `|Q^(-b) · physicalProfile a h b f (physicalScale h Q p) - q^b f₀ (X, η)| ≤
  C Q^(2h) q^(b + 2h)` at every profile point `p` with `t < 1`, `Q q ≤ 1` and `X ≤ κ`, for
  every power `b` and every `Q > 0`.
* **family** `NavierStokes.SelfSimilar.AnisotropicZoom.exists_axial_dilate`: for every base flow
  of Section 5,
  `|τ^(1/2 + h) u_B (1 - τ, dilate h τ y) 2 - q₁^(-(1/2 + h)) U₀ (X₁, η₁)| ≤ C τ^(2h)` for
  every `τ > 0` and every `y` with `τ q₁ ≤ 1` and `X₁ ≤ X_max`.
* **family** `NavierStokes.SelfSimilar.AnisotropicZoom.exists_swirl_dilate`: the same for
  `y₀ u₁ - y₁ u₀`, that is `r_y` times the swirl, with the limit
  `r_y² C₀⁻¹ q₁^(-(1 + h)) φ₀ (X₁, η₁)` and the bound `C r_y² τ^(2h) / 2`.
* **family** `NavierStokes.SelfSimilar.AnisotropicZoom.exists_norm_dilate_sub_le`: for every
  base flow of Section 5 and every `R` there is `C > 0`, which depends on `R`, with
  `‖τ^(1/2 + h) • u_B (1 - τ, dilate h τ y) - V₁ (y)‖ ≤ C τ^h` for every `τ > 0` and every `y`
  with `|y₀|, |y₁| ≤ R`, `τ q₁ ≤ 1` and `X₁ ≤ X_max`. This is an upper bound: the rate `τ^h`
  is not shown to be optimal.
* **family** `NavierStokes.SelfSimilar.AnisotropicZoom.leadingField_eq_limitProfile`: for every
  base flow of Section 5, on the plane `y₂ = 0` the field `V₁` is the limit profile `V₀` of the
  zoom of `BaseZoom.lean`.
* **family** `NavierStokes.SelfSimilar.AnisotropicZoom.exists_norm_dilate_fields_sub_le`: for
  the named field `StageWindow.velocity B N0 hN a` at viscosity one, with every strictly
  increasing schedule `a` with `a₀ > 0`: the vector bound `C τ^h` at the points with
  `X₁ < X_a` or `X_b < X₁ ≤ 2 X_b` (off the active cone `[X_a, X_b]`), near the singular point.
  `C` and the radius `ε` of the neighbourhood are existential. There is no statement with the
  rate `τ^(2h)` for the construction.

## Relations

* Uses `NavierStokes.SimilarityHomogeneity.q_physicalScale` and
  `NavierStokes.SimilarityHomogeneity.inner_physicalScale` (the homogeneity of the similarity
  variables), lemmas of `NavierStokes/SelfSimilar/ProfileZoom.lean`
  (`BaseZoom.exists_abs_slowSum_sub_le`, `BaseZoom.exists_partialZ_physicalProfile_le`) and of
  `NavierStokes/SelfSimilar/BaseZoom.lean` (`BaseZoom.baseVelocity_apply_zero`,
  `BaseZoom.baseVelocity_apply_one`), and
  `NavierStokes.LeiRen.HeatExterior.exists_fields_cylinder`.
* The statements for the base flow are the analogue of `BaseZoom.exists_norm_zoom_sub_le` for
  the two-length dilation: the rate `τ^(2h)` instead of `τ^h` for the swirl and the axial
  velocity, and a limit that keeps the dependence on the height.
  `leadingField_eq_limitProfile` says that the two limits agree on the plane `y₂ = 0`, and on
  that plane `exists_norm_dilate_sub_le` gives the conclusion of
  `BaseZoom.exists_norm_zoom_sub_le` (`exists_norm_zoom_sub_le_of_plane` of
  `NavierStokes/SelfSimilar/Relations.lean`). Off the plane no implication between the two is
  proved. The estimates with the rate `τ^(2h)` are the expansions
  `BaseZoom.exists_axial_expansion` and `BaseZoom.exists_swirl_expansion`, with the error
  `q^(2h)`, read at the dilated point; they are proved here again from the same lemmas, not
  deduced from those statements.
* `exists_norm_dilate_sub_le` uses `exists_axial_dilate` for its axial component, and
  `exists_norm_dilate_fields_sub_le` is `exists_norm_dilate_sub_le` at the points where the
  velocity of the construction is the base velocity.
* On the axis the dilated velocity does not move: `base_axis_selfSimilarOn` of
  `NavierStokes/SelfSimilar/Zoom.lean` says that there it equals `u_B (0, y)` for every `τ`.
  That `u_B (0, y)` is the leading field on the axis is not stated.
* The gradient at the origin (`gradient_of_coreIsBase` of
  `NavierStokes/SelfSimilar/OriginGradient.lean`) has the same two lengths and two speeds.
* Used by `NavierStokes/SelfSimilar/Relations.lean` only.

## What stays open

The statements for `u_B` are for the base flow alone, for
`X₁ ≤ X_max = AnnularSlowBase.boxRadius W upper`. For the velocity of the construction the
statement is off the active cone only; nothing is proved in the cone `X_a ≤ X₁ ≤ X_b`, where
the waves are. The rate `τ^h` of the vector statements comes from the bound for the radial
velocity; no leading term of the radial velocity is given, so the limit of the radial velocity
at its own speed `τ^(-1/2)` is not identified. The field `V₁` is not shown to solve an
equation. The constants are existential. The statement for the velocity of the construction is
at viscosity one.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The similarity variables (4.1); Section 2.1: the two lengths of the core; Section 5: the cut
  series (5.34).
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.SelfSimilar.AnisotropicZoom

open ProblemStatement AxisymmetricFields

/-! ## Physical profiles along the scaling -/

section Profiles

variable {a : ℕ → ℕ} {h κ : ℝ} {f : ℕ → SlowBorelBase.Inner → ℝ}

/-- **A physical profile along the scaling of the similarity variables.** Let `0 < h < 1/2`, let
the coefficients `f j` be smooth and the schedule admissible on the box `0 ≤ X ≤ κ`, `|η| ≤ 1`.
There is `C > 0` such that for every power `b`, every `Q > 0` and every profile point
`p = (t, s, z)` with `t < 1`, `Q q ≤ 1` and similarity point in the box,

`|Q^(-b) · physicalProfile a h b f (1 - Q (1 - t), Q s, Q^D z) - q^b f₀ (X, η)| ≤
  C Q^(2h) q^(b + 2h)`,

where `q`, `X`, `η` are the similarity variables of `p`, and `q^b f₀ (X, η)` is
`SimilarityProfile.pullback h b (f 0) p`.

Why it matters: the statements for the axial velocity and for the swirl of the base flow along
the scaling are this estimate for two families of coefficients.
Idea of the proof: the scaling keeps the similarity point `(X, η)` and multiplies `q` by `Q`,
so the cut series is read at the same point with the scale `Q q`; there it differs from its
coefficient of order zero by at most `C (Q q)^(2h)` (`BaseZoom.exists_abs_slowSum_sub_le`). -/
theorem exists_physicalProfile_scale (hh : 0 < h) (hh1 : h < 1 / 2)
    (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (ha : SlowBorelBase.AdmissibleScales h f (SlowBorelBase.innerBox 0 κ) a) :
    ∃ C : ℝ, 0 < C ∧ ∀ b Q : ℝ, 0 < Q → ∀ p : SlowBorelBase.Chart, p.1 < 1 →
      Q * SimilarityProfile.q h p ≤ 1 →
      SimilarityProfile.inner h p ∈ SlowBorelBase.innerBox 0 κ →
      |Q ^ (-b) * SlowBorelBase.physicalProfile a h b f
            (SimilarityHomogeneity.physicalScale h Q p) -
          SimilarityProfile.pullback h b (f 0) p| ≤
        C * Q ^ (2 * h) * SimilarityProfile.q h p ^ (b + 2 * h) := by
  obtain ⟨C, hC, hCb⟩ := BaseZoom.exists_abs_slowSum_sub_le hh hf
    (SlowBorelBase.innerBox_isCompact 0 κ) ha
  refine ⟨C, hC, fun b Q hQ p hp hq1 hw ↦ ?_⟩
  have hq : 0 < SimilarityProfile.q h p := SimilarityProfile.q_pos hh hh1 hp
  have hcorr := hCb _ (mul_pos hQ hq) hq1 _ hw
  have hprof : SlowBorelBase.physicalProfile a h b f
      (SimilarityHomogeneity.physicalScale h Q p) =
      (Q * SimilarityProfile.q h p) ^ b * SlowBorelBase.slowSum a h f
        (Q * SimilarityProfile.q h p, SimilarityProfile.inner h p) := by
    rw [← SimilarityHomogeneity.q_physicalScale hh hh1 hQ hp,
      ← SimilarityHomogeneity.inner_physicalScale hh hh1 hQ hp]
    rfl
  have hQb : Q ^ (-b) * Q ^ b = 1 := by
    rw [← Real.rpow_add hQ, neg_add_cancel, Real.rpow_zero]
  have hid : Q ^ (-b) * ((Q * SimilarityProfile.q h p) ^ b * SlowBorelBase.slowSum a h f
      (Q * SimilarityProfile.q h p, SimilarityProfile.inner h p)) -
      SimilarityProfile.pullback h b (f 0) p =
      SimilarityProfile.q h p ^ b * (SlowBorelBase.slowSum a h f
        (Q * SimilarityProfile.q h p, SimilarityProfile.inner h p) -
          f 0 (SimilarityProfile.inner h p)) := by
    rw [Real.mul_rpow hQ.le hq.le]
    unfold SimilarityProfile.pullback
    linear_combination (SimilarityProfile.q h p ^ b * SlowBorelBase.slowSum a h f
      (Q * SimilarityProfile.q h p, SimilarityProfile.inner h p)) * hQb
  rw [hprof, hid, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq _)]
  refine (mul_le_mul_of_nonneg_left hcorr (Real.rpow_nonneg hq.le _)).trans_eq ?_
  rw [Real.mul_rpow hQ.le hq.le, Real.rpow_add hq]
  ring

end Profiles

/-! ## The dilation with two lengths -/

/-- The dilation of `ℝ³` with the length `√τ` across the axis and the length `τ^D` along it,
`D = 1/2 - h`: `dilate h τ y = (√τ y₀, √τ y₁, τ^D y₂)`. -/
def dilate (h τ : ℝ) (y : ℝ^3) : ℝ^3 :=
  AxisymmetricResidual.pack (τ ^ (1 / 2 : ℝ) * y 0) (τ ^ (1 / 2 : ℝ) * y 1)
    (τ ^ CoordinateAlgebra.D h * y 2)

/-- The squared radial variable of a dilated point: `s (dilate h τ y) = τ s (y)` for `τ ≥ 0`. -/
theorem radialEnergy_dilate (h : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (y : ℝ^3) :
    radialEnergy (dilate h τ y) = τ * radialEnergy y := by
  have hpow : (τ ^ (1 / 2 : ℝ)) ^ 2 = τ := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hτ]
  simp only [radialEnergy, dilate, AxisymmetricResidual.pack_zero,
    AxisymmetricResidual.pack_one]
  rw [mul_pow, mul_pow, hpow]
  ring

/-- For `τ > 0`, the profile point of `(1 - τ, dilate h τ y)` is the scaling by `τ` of the
profile point of `(0, y)`. -/
theorem profilePoint_dilate (h : ℝ) {τ : ℝ} (hτ : 0 < τ) (y : ℝ^3) :
    profilePoint (1 - τ) (dilate h τ y) =
      SimilarityHomogeneity.physicalScale h τ (profilePoint 0 y) := by
  change (1 - τ, (radialEnergy (dilate h τ y), dilate h τ y 2)) =
    (1 - τ * (1 - 0), (τ * radialEnergy y, τ ^ CoordinateAlgebra.D h * y 2))
  rw [radialEnergy_dilate h hτ.le y, dilate, AxisymmetricResidual.pack_two, sub_zero, mul_one]

/-! ## The base flow along the scaling -/

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- **The axial velocity of the base flow along the scaling.** For every base flow of Section 5
there is `C > 0` such that for every `τ > 0` and every `y ∈ ℝ³` with `τ q₁ ≤ 1` and
`r_y²/2 ≤ X_max q₁`, where `(q₁, X₁, η₁)` are the similarity variables of `(0, y)` and
`X_max = AnnularSlowBase.boxRadius W upper`,

`|τ^(1/2 + h) u_B (1 - τ, dilate h τ y) 2 - q₁^(-(1/2 + h)) U₀ (X₁, η₁)| ≤ C τ^(2h)`,

with `U₀ = (AnnularSlowBase.coefficients H v).axial 0`. The limit is
`SimilarityProfile.pullback h (-(1/2 + h)) U₀` at the profile point of `(0, y)`.

Why it matters: along the dilation with two lengths the axial velocity has an error bound of
order `τ^(2h)`, where the vector statement `exists_norm_dilate_sub_le` has `τ^h`, and the limit
keeps its dependence on the height `y₂`.
Idea of the proof: the axial velocity of the base flow is the physical profile of the axial
coefficients with the power `-(1/2 + h)` (`SlowBorelBase.baseVelocity_axial`), so
`exists_physicalProfile_scale` applies with `Q = τ` at the profile point of `(0, y)`; the
factor `q₁^(-(1/2 + h) + 2h)` of its bound is at most one because `q₁ ≥ 1`. -/
theorem exists_axial_dilate (upper : ℝ) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → ∀ y : ℝ^3,
      τ * PhysicalWaveSum.physicalQ F.data.h (0, y) ≤ 1 →
      radialEnergy y ≤
        AnnularSlowBase.boxRadius W upper * PhysicalWaveSum.physicalQ F.data.h (0, y) →
      |τ ^ (1 / 2 + F.data.h) *
            AnnularSlowBase.velocity H v upper B (1 - τ, dilate F.data.h τ y) 2 -
          SimilarityProfile.pullback F.data.h (-(1 / 2 + F.data.h))
            ((AnnularSlowBase.coefficients H v).axial 0) (profilePoint 0 y)| ≤
        C * τ ^ (2 * F.data.h) := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  have hd := AnnularSlowBase.coefficients_smooth H v
  have hax : SlowBorelBase.AdmissibleScales F.data.h (AnnularSlowBase.coefficients H v).axial
      (SlowBorelBase.innerBox 0 (AnnularSlowBase.boxRadius W upper))
      (AnnularSlowBase.scales H v upper B) :=
    SlowBorelBase.admissible_component hd (AnnularSlowBase.scales_admissible H v upper B) 5
  obtain ⟨C, hC, hCb⟩ := exists_physicalProfile_scale hh hh1 hd.axial hax
  refine ⟨C, hC, fun τ hτ y hq1 hrad ↦ ?_⟩
  have hvel : AnnularSlowBase.velocity H v upper B (1 - τ, dilate F.data.h τ y) 2 =
      SlowBorelBase.physicalProfile (AnnularSlowBase.scales H v upper B) F.data.h
        (-(1 / 2 + F.data.h)) (AnnularSlowBase.coefficients H v).axial
        (profilePoint (1 - τ) (dilate F.data.h τ y)) :=
    SlowBorelBase.baseVelocity_axial (AnnularSlowBase.scales_strictMono H v upper B) hh hh1 hd
      W.axis.normalization (by linarith) (dilate F.data.h τ y)
  have hb := hCb (-(1 / 2 + F.data.h)) τ hτ (profilePoint 0 y) zero_lt_one hq1
    (BaseZoom.inner_mem_innerBox hh hh1 zero_lt_one hrad)
  rw [neg_neg, ← profilePoint_dilate F.data.h hτ y, ← hvel] at hb
  refine hb.trans ?_
  have hq1' : 1 ≤ SimilarityProfile.q F.data.h (profilePoint 0 y) := by
    have h2 := LocalScaleGeometry.time_dist_le hh hh1 (w := (0, y)) zero_lt_one
    rw [zero_sub, abs_neg, abs_one] at h2
    exact h2
  have hpow : SimilarityProfile.q F.data.h (profilePoint 0 y) ^
      (-(1 / 2 + F.data.h) + 2 * F.data.h) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq1' (by linarith)
  have hτh : 0 ≤ C * τ ^ (2 * F.data.h) := mul_nonneg hC.le (Real.rpow_nonneg hτ.le _)
  exact (mul_le_mul_of_nonneg_left hpow hτh).trans_eq (mul_one _)

/-- **The swirl of the base flow along the scaling.** For every base flow of Section 5 there is
`C > 0` such that for every `τ > 0` and every `y ∈ ℝ³` with `τ q₁ ≤ 1` and
`r_y²/2 ≤ X_max q₁`, where `(q₁, X₁, η₁)` are the similarity variables of `(0, y)` and
`X_max = AnnularSlowBase.boxRadius W upper`, the velocity `u = u_B (1 - τ, dilate h τ y)`
satisfies

`|τ^(1/2 + h) (y₀ u 1 - y₁ u 0) - r_y² C₀⁻¹ q₁^(-(1 + h)) φ₀ (X₁, η₁)| ≤ C (r_y²/2) τ^(2h)`,

with `C₀ = W.axis.normalization` and `φ₀ = (AnnularSlowBase.coefficients H v).phi 0`. Here
`y₀ u 1 - y₁ u 0` is `r_y` times the swirl.

Why it matters: `r` times the swirl has an error bound of order `τ^(2h)` too, with a constant
proportional to `r_y²` and no bound on `y` other than the two conditions above.
Idea of the proof: for the base flow `x₀ u 1 - x₁ u 0 = r² Ω`, where the angular velocity `Ω`
is `C₀⁻¹` times the physical profile of the swirl coefficients with the power `-(1 + h)`
(`BaseZoom.baseVelocity_apply_zero`, `BaseZoom.baseVelocity_apply_one`). Then
`exists_physicalProfile_scale` applies with `Q = τ`, as for the axial velocity. -/
theorem exists_swirl_dilate (upper : ℝ) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → ∀ y : ℝ^3,
      τ * PhysicalWaveSum.physicalQ F.data.h (0, y) ≤ 1 →
      radialEnergy y ≤
        AnnularSlowBase.boxRadius W upper * PhysicalWaveSum.physicalQ F.data.h (0, y) →
      |τ ^ (1 / 2 + F.data.h) *
            (y 0 * AnnularSlowBase.velocity H v upper B (1 - τ, dilate F.data.h τ y) 1 -
              y 1 * AnnularSlowBase.velocity H v upper B (1 - τ, dilate F.data.h τ y) 0) -
          2 * radialEnergy y * (W.axis.normalization⁻¹ *
            SimilarityProfile.pullback F.data.h (-(1 + F.data.h))
              ((AnnularSlowBase.coefficients H v).phi 0) (profilePoint 0 y))| ≤
        C * radialEnergy y * τ ^ (2 * F.data.h) := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  have hd := AnnularSlowBase.coefficients_smooth H v
  have hC₀ : 0 < W.axis.normalization⁻¹ := inv_pos.2 W.axis.normalization_pos
  have hmono := AnnularSlowBase.scales_strictMono H v upper B
  have hphi : SlowBorelBase.AdmissibleScales F.data.h (AnnularSlowBase.coefficients H v).phi
      (SlowBorelBase.innerBox 0 (AnnularSlowBase.boxRadius W upper))
      (AnnularSlowBase.scales H v upper B) :=
    SlowBorelBase.admissible_component hd (AnnularSlowBase.scales_admissible H v upper B) 6
  -- the estimate along the scaling for the profile of the swirl coefficients
  obtain ⟨C, hC, hCb⟩ := exists_physicalProfile_scale hh hh1 hd.phi hphi
  refine ⟨2 * W.axis.normalization⁻¹ * C, mul_pos (mul_pos two_pos hC₀) hC,
    fun τ hτ y hq1 hrad ↦ ?_⟩
  -- the horizontal components of the velocity at the dilated point
  have hexp : -CoordinateAlgebra.A F.data.h - 1 / 2 = -(1 + F.data.h) := by
    unfold CoordinateAlgebra.A
    ring
  have h0 : AnnularSlowBase.velocity H v upper B (1 - τ, dilate F.data.h τ y) 0 = _ :=
    BaseZoom.baseVelocity_apply_zero hmono hh hh1 hd W.axis.normalization
      (show 1 - τ < 1 by linarith) (dilate F.data.h τ y)
  have h1 : AnnularSlowBase.velocity H v upper B (1 - τ, dilate F.data.h τ y) 1 = _ :=
    BaseZoom.baseVelocity_apply_one hmono hh hh1 hd W.axis.normalization
      (show 1 - τ < 1 by linarith) (dilate F.data.h τ y)
  have hx0 : dilate F.data.h τ y 0 = τ ^ (1 / 2 : ℝ) * y 0 := AxisymmetricResidual.pack_zero _ _ _
  have hx1 : dilate F.data.h τ y 1 = τ ^ (1 / 2 : ℝ) * y 1 := AxisymmetricResidual.pack_one _ _ _
  rw [hexp, hx0, hx1, profilePoint_dilate F.data.h hτ y] at h0 h1
  -- the profile estimate at the profile point of `(0, y)`, with the factor `τ`
  have hb := hCb (-(1 + F.data.h)) τ hτ (profilePoint 0 y) zero_lt_one hq1
    (BaseZoom.inner_mem_innerBox hh hh1 zero_lt_one hrad)
  rw [neg_neg] at hb
  have hTs : τ ^ (1 / 2 + F.data.h) * τ ^ (1 / 2 : ℝ) = τ ^ (1 + F.data.h) := by
    rw [← Real.rpow_add hτ]
    congr 1
    ring
  have hs : 0 ≤ 2 * radialEnergy y * W.axis.normalization⁻¹ :=
    mul_nonneg (mul_nonneg zero_le_two (radialEnergy_nonneg y)) hC₀.le
  -- the difference to the limit is `r_y² C₀⁻¹` times the error of the profile
  have hid : τ ^ (1 / 2 + F.data.h) *
      (y 0 * AnnularSlowBase.velocity H v upper B (1 - τ, dilate F.data.h τ y) 1 -
        y 1 * AnnularSlowBase.velocity H v upper B (1 - τ, dilate F.data.h τ y) 0) -
      2 * radialEnergy y * (W.axis.normalization⁻¹ *
        SimilarityProfile.pullback F.data.h (-(1 + F.data.h))
          ((AnnularSlowBase.coefficients H v).phi 0) (profilePoint 0 y)) =
      2 * radialEnergy y * W.axis.normalization⁻¹ *
        (τ ^ (1 + F.data.h) * SlowBorelBase.physicalProfile
            (AnnularSlowBase.scales H v upper B) F.data.h (-(1 + F.data.h))
            (AnnularSlowBase.coefficients H v).phi
            (SimilarityHomogeneity.physicalScale F.data.h τ (profilePoint 0 y)) -
          SimilarityProfile.pullback F.data.h (-(1 + F.data.h))
            ((AnnularSlowBase.coefficients H v).phi 0) (profilePoint 0 y)) := by
    rw [h0, h1, ← hTs]
    unfold radialEnergy
    ring
  rw [hid, abs_mul, abs_of_nonneg hs]
  -- the similarity scale of `(0, y)` is at least one, so its power in the bound is at most one
  have hq1' : 1 ≤ SimilarityProfile.q F.data.h (profilePoint 0 y) := by
    have h2 := LocalScaleGeometry.time_dist_le hh hh1 (w := (0, y)) zero_lt_one
    rw [zero_sub, abs_neg, abs_one] at h2
    exact h2
  have hpow : SimilarityProfile.q F.data.h (profilePoint 0 y) ^
      (-(1 + F.data.h) + 2 * F.data.h) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq1' (by linarith)
  have hτh : 0 ≤ C * τ ^ (2 * F.data.h) := mul_nonneg hC.le (Real.rpow_nonneg hτ.le _)
  have hb' := hb.trans ((mul_le_mul_of_nonneg_left hpow hτh).trans_eq (mul_one _))
  refine (mul_le_mul_of_nonneg_left hb' hs).trans_eq ?_
  ring

/-- **The leading field of the base flow at the time `0`.** The field

`V₁ (y) = Ω₁ (y) (-y₁, y₀, 0) + U₁ (y) e_z`, `Ω₁ = C₀⁻¹ q₁^(-(1 + h)) φ₀ (X₁, η₁)`,
`U₁ = q₁^(-(1/2 + h)) U₀ (X₁, η₁)`,

where `(q₁, X₁, η₁)` are the similarity variables of `(0, y)`, `C₀ = W.axis.normalization` and
`φ₀`, `U₀` are the swirl and axial coefficients of order zero. It depends on `y₂` through
`q₁` and `η₁`. On the plane `y₂ = 0` it is `BaseZoom.limitProfile H v`
(`leadingField_eq_limitProfile`). -/
def leadingField (y : ℝ^3) : ℝ^3 :=
  AxisymmetricResidual.pack
    (-(W.axis.normalization⁻¹ * SimilarityProfile.pullback F.data.h (-(1 + F.data.h))
      ((AnnularSlowBase.coefficients H v).phi 0) (profilePoint 0 y) * y 1))
    (W.axis.normalization⁻¹ * SimilarityProfile.pullback F.data.h (-(1 + F.data.h))
      ((AnnularSlowBase.coefficients H v).phi 0) (profilePoint 0 y) * y 0)
    (SimilarityProfile.pullback F.data.h (-(1 / 2 + F.data.h))
      ((AnnularSlowBase.coefficients H v).axial 0) (profilePoint 0 y))

/-- **On the plane `y₂ = 0` the leading field is the limit profile of the zoom.** For every base
flow of Section 5 and every `y` with `y₂ = 0`, the leading field at the time `0` is
`BaseZoom.limitProfile H v y`.

Why it matters: it joins the zoom with two lengths to the zoom with the single length `√τ`:
the two limits agree on that plane.
Idea of the proof: on the plane the similarity variables of `(0, y)` are `q₁ = 1`, `η₁ = 0`
and `X₁ = r_y²/2`. -/
theorem leadingField_eq_limitProfile {y : ℝ^3} (hy : y 2 = 0) :
    leadingField H v y = BaseZoom.limitProfile H v y := by
  have hq : SimilarityProfile.q F.data.h (profilePoint 0 y) = 1 := by
    have h1 := NaturalCore.physicalQ_at_zero_z F.data.h_pos F.data.h_lt_half
      (t := 0) zero_lt_one (radialEnergy y)
    rw [sub_zero] at h1
    change SimilarityProfile.q F.data.h (0, (radialEnergy y, y 2)) = 1
    rw [hy]
    exact h1
  have hin : SimilarityProfile.inner F.data.h (profilePoint 0 y) = (radialEnergy y, 0) := by
    have h2 : SimilarityProfile.eta F.data.h (profilePoint 0 y) = 0 := by
      change SimilarityProfile.eta F.data.h (0, (radialEnergy y, y 2)) = 0
      rw [hy]
      exact NaturalCore.physicalEta_at_zero_z F.data.h 0 (radialEnergy y)
    have h3 : SimilarityProfile.X F.data.h (profilePoint 0 y) = radialEnergy y := by
      change radialEnergy y / SimilarityProfile.q F.data.h (profilePoint 0 y) = radialEnergy y
      rw [hq, div_one]
    exact Prod.ext h3 h2
  unfold leadingField BaseZoom.limitProfile SimilarityProfile.pullback
  rw [hq, hin, Real.one_rpow, Real.one_rpow, one_mul, one_mul]

/-- **The base flow along the scaling of the similarity variables.** For every base flow of
Section 5 and every `R` there is `C > 0` such that for every `τ > 0` and every `y ∈ ℝ³` with
`|y₀| ≤ R`, `|y₁| ≤ R`, `τ q₁ ≤ 1` and `r_y²/2 ≤ X_max q₁`, where `(q₁, X₁, η₁)` are the
similarity variables of `(0, y)` and `X_max = AnnularSlowBase.boxRadius W upper`,

`‖τ^(1/2 + h) • u_B (1 - τ, dilate h τ y) - V₁ (y)‖ ≤ C τ^h`,

with `V₁ = leadingField H v`. There is no condition on `y₂` other than `τ q₁ ≤ 1`. The swirl and
the axial component have bounds of order `τ^(2h)` (`exists_swirl_dilate`, `exists_axial_dilate`);
the radial-velocity estimate gives the vector bound `C τ^h`. No lower bound is proved here.

Why it matters: with the length `√τ` across the axis and the longer length `τ^(1/2 - h)` along it,
the zoom keeps the dependence on the height that the zoom at the single length `√τ` loses.
Idea of the proof: the similarity variables of the dilated point at the time `1 - τ` are those
of `(0, y)`, with the scale `q` multiplied by `τ` (`SimilarityHomogeneity.inner_physicalScale`,
`SimilarityHomogeneity.q_physicalScale`), so the expansions of the base flow apply at a fixed
point of the profile. -/
@[answers zoom : family]
theorem exists_norm_dilate_sub_le (upper : ℝ) (B : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → ∀ y : ℝ^3, |y 0| ≤ R → |y 1| ≤ R →
      τ * PhysicalWaveSum.physicalQ F.data.h (0, y) ≤ 1 →
      radialEnergy y ≤
        AnnularSlowBase.boxRadius W upper * PhysicalWaveSum.physicalQ F.data.h (0, y) →
      ‖τ ^ (1 / 2 + F.data.h) •
          AnnularSlowBase.velocity H v upper B (1 - τ, dilate F.data.h τ y) -
        leadingField H v y‖ ≤ C * τ ^ F.data.h := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  have hd := AnnularSlowBase.coefficients_smooth H v
  have hC₀ : 0 < W.axis.normalization⁻¹ := inv_pos.2 W.axis.normalization_pos
  have hκ : 0 ≤ AnnularSlowBase.boxRadius W upper := (BaseZoom.boxRadius_pos upper).le
  have hmono := AnnularSlowBase.scales_strictMono H v upper B
  have hadm := AnnularSlowBase.scales_admissible H v upper B
  have hphi : SlowBorelBase.AdmissibleScales F.data.h (AnnularSlowBase.coefficients H v).phi
      (SlowBorelBase.innerBox 0 (AnnularSlowBase.boxRadius W upper))
      (AnnularSlowBase.scales H v upper B) := SlowBorelBase.admissible_component hd hadm 6
  obtain ⟨Ca, hCa, hax⟩ := exists_axial_dilate H v upper B
  obtain ⟨Cs, hCs, hsw⟩ := exists_physicalProfile_scale hh hh1 hd.phi hphi
  obtain ⟨Cr, hCr, hrad⟩ := BaseZoom.exists_partialZ_physicalProfile_le hh hh1 hκ
    (SlowBorelBase.bundleComponent_smooth hd W.axis.normalization 0)
    (SlowBorelBase.admissible_component hd hadm 0) (-CoordinateAlgebra.A F.data.h)
  have hC1 : 0 ≤ |R| * Cr := mul_nonneg (abs_nonneg R) hCr.le
  have hC2 : 0 ≤ 2 * |R| * (W.axis.normalization⁻¹ * Cs) :=
    mul_nonneg (mul_nonneg zero_le_two (abs_nonneg R)) (mul_nonneg hC₀.le hCs.le)
  refine ⟨|R| * Cr + 2 * |R| * (W.axis.normalization⁻¹ * Cs) + Ca, by linarith,
    fun τ hτ y hy0 hy1 hq1 hrad0 ↦ ?_⟩
  have hq₁ : 1 ≤ SimilarityProfile.q F.data.h (profilePoint 0 y) := by
    have h2 := LocalScaleGeometry.time_dist_le hh hh1 (w := (0, y)) zero_lt_one
    rw [zero_sub, abs_neg, abs_one] at h2
    exact h2
  have hq₁0 : 0 < SimilarityProfile.q F.data.h (profilePoint 0 y) := zero_lt_one.trans_le hq₁
  have hτq : τ ≤ τ * SimilarityProfile.q F.data.h (profilePoint 0 y) :=
    le_mul_of_one_le_right hτ.le hq₁
  have hτ1 : τ ≤ 1 := hτq.trans hq1
  have hτh : 0 ≤ τ ^ F.data.h := Real.rpow_nonneg hτ.le _
  have hτ2h : τ ^ (2 * F.data.h) ≤ τ ^ F.data.h :=
    Real.rpow_le_rpow_of_exponent_ge hτ hτ1 (by linarith)
  have hw := BaseZoom.inner_mem_innerBox hh hh1 zero_lt_one hrad0
  have hqs : SimilarityProfile.q F.data.h
      (SimilarityHomogeneity.physicalScale F.data.h τ (profilePoint 0 y)) =
      τ * SimilarityProfile.q F.data.h (profilePoint 0 y) :=
    SimilarityHomogeneity.q_physicalScale hh hh1 hτ zero_lt_one
  -- the components of the velocity at the dilated point
  have hexp : -CoordinateAlgebra.A F.data.h - 1 / 2 = -(1 + F.data.h) := by
    unfold CoordinateAlgebra.A
    ring
  have h0 : AnnularSlowBase.velocity H v upper B (1 - τ, dilate F.data.h τ y) 0 = _ :=
    BaseZoom.baseVelocity_apply_zero hmono hh hh1 hd W.axis.normalization
      (show 1 - τ < 1 by linarith) (dilate F.data.h τ y)
  have h1 : AnnularSlowBase.velocity H v upper B (1 - τ, dilate F.data.h τ y) 1 = _ :=
    BaseZoom.baseVelocity_apply_one hmono hh hh1 hd W.axis.normalization
      (show 1 - τ < 1 by linarith) (dilate F.data.h τ y)
  have hx0 : dilate F.data.h τ y 0 = τ ^ (1 / 2 : ℝ) * y 0 := AxisymmetricResidual.pack_zero _ _ _
  have hx1 : dilate F.data.h τ y 1 = τ ^ (1 / 2 : ℝ) * y 1 := AxisymmetricResidual.pack_one _ _ _
  rw [hexp, hx0, hx1, profilePoint_dilate F.data.h hτ y] at h0 h1
  -- the radial part
  have hZ : |partialZ (SlowBorelBase.streamFactor (AnnularSlowBase.scales H v upper B) F.data.h
      W.axis.normalization (AnnularSlowBase.coefficients H v))
      (SimilarityHomogeneity.physicalScale F.data.h τ (profilePoint 0 y))| ≤
      Cr * SimilarityProfile.q F.data.h
        (SimilarityHomogeneity.physicalScale F.data.h τ (profilePoint 0 y)) ^
        (-CoordinateAlgebra.A F.data.h - CoordinateAlgebra.D F.data.h) := by
    refine hrad _ ?_ ?_ ?_
    · change 1 - τ * (1 - 0) < 1
      linarith
    · rw [hqs]
      exact hq1
    · rw [SimilarityHomogeneity.inner_physicalScale hh hh1 hτ zero_lt_one]
      exact hw
  have hexp' : -CoordinateAlgebra.A F.data.h - CoordinateAlgebra.D F.data.h = -1 := by
    unfold CoordinateAlgebra.A CoordinateAlgebra.D
    ring
  rw [hexp', Real.rpow_neg_one, hqs] at hZ
  have hTs : τ ^ (1 / 2 + F.data.h) * τ ^ (1 / 2 : ℝ) = τ ^ (1 + F.data.h) := by
    rw [← Real.rpow_add hτ]
    congr 1
    ring
  have hT' : τ ^ (1 + F.data.h) = τ * τ ^ F.data.h := by
    rw [Real.rpow_add hτ, Real.rpow_one]
  have hZ' : |τ ^ (1 + F.data.h) * partialZ (SlowBorelBase.streamFactor
      (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
      (AnnularSlowBase.coefficients H v))
      (SimilarityHomogeneity.physicalScale F.data.h τ (profilePoint 0 y))| ≤
      Cr * τ ^ F.data.h := by
    have h2 : (τ * SimilarityProfile.q F.data.h (profilePoint 0 y))⁻¹ ≤ τ⁻¹ :=
      inv_anti₀ hτ hτq
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _), hT']
    calc _ ≤ τ * τ ^ F.data.h * (Cr * τ⁻¹) :=
          mul_le_mul_of_nonneg_left (hZ.trans (mul_le_mul_of_nonneg_left h2 hCr.le))
            (mul_nonneg hτ.le hτh)
      _ = Cr * τ ^ F.data.h * (τ * τ⁻¹) := by ring
      _ = Cr * τ ^ F.data.h := by rw [mul_inv_cancel₀ hτ.ne', mul_one]
  -- the swirl
  have hS := hsw (-(1 + F.data.h)) τ hτ (profilePoint 0 y) zero_lt_one hq1 hw
  rw [neg_neg] at hS
  have hpow : SimilarityProfile.q F.data.h (profilePoint 0 y) ^
      (-(1 + F.data.h) + 2 * F.data.h) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq₁ (by linarith)
  have hS' := hS.trans ((mul_le_mul_of_nonneg_left hpow
    (mul_nonneg hCs.le (Real.rpow_nonneg hτ.le _))).trans_eq (mul_one _))
  have key : ∀ P φ : ℝ, τ ^ (1 + F.data.h) * (W.axis.normalization⁻¹ * P) -
      W.axis.normalization⁻¹ * φ = W.axis.normalization⁻¹ * (τ ^ (1 + F.data.h) * P - φ) :=
    fun P φ ↦ by ring
  have hΩ : |τ ^ (1 + F.data.h) * (W.axis.normalization⁻¹ *
      SlowBorelBase.physicalProfile (AnnularSlowBase.scales H v upper B) F.data.h
        (-(1 + F.data.h)) (AnnularSlowBase.coefficients H v).phi
        (SimilarityHomogeneity.physicalScale F.data.h τ (profilePoint 0 y))) -
      W.axis.normalization⁻¹ * SimilarityProfile.pullback F.data.h (-(1 + F.data.h))
        ((AnnularSlowBase.coefficients H v).phi 0) (profilePoint 0 y)| ≤
      W.axis.normalization⁻¹ * (Cs * τ ^ F.data.h) := by
    rw [key, abs_mul, abs_of_pos hC₀]
    exact mul_le_mul_of_nonneg_left
      (hS'.trans (mul_le_mul_of_nonneg_left hτ2h hCs.le)) hC₀.le
  -- the axial part
  have hA : |τ ^ (1 / 2 + F.data.h) *
      AnnularSlowBase.velocity H v upper B (1 - τ, dilate F.data.h τ y) 2 -
      leadingField H v y 2| ≤ Ca * τ ^ F.data.h := by
    rw [leadingField, AxisymmetricResidual.pack_two]
    exact (hax τ hτ y hq1 hrad0).trans (mul_le_mul_of_nonneg_left hτ2h hCa.le)
  have hfin := BaseZoom.norm_smul_sub_le_of_components h0 h1 hTs
    (AxisymmetricResidual.pack_zero _ _ _) (AxisymmetricResidual.pack_one _ _ _)
    (hy0.trans (le_abs_self R)) (hy1.trans (le_abs_self R)) hZ' hΩ hA
  exact hfin.trans_eq (by ring)

end Base

/-! ## The flow of the construction off the active cone -/

section Fields

open CorrectionInitialization

variable (B : ℕ) {N0 : ℕ} (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {a : ℕ → ℕ}

/-- **The flow of the construction along the scaling, off the active cone.** Named field: the
compact velocity `u = StageWindow.velocity B N0 hN a`, for a strictly increasing schedule `a`
with `a₀ > 0`. For every `R` there are `C, ε > 0` such that for `0 < τ < ε` and every `y ∈ ℝ³`
with `|y₀| ≤ R`, `|y₁| ≤ R`, `‖dilate h τ y‖ < ε`, `τ q₁ ≤ 1` and

`X₁ < X_a` or `X_b < X₁ ≤ 2 X_b`,

where `(q₁, X₁, η₁)` are the similarity variables of `(0, y)`, `h = SelectedPrimary.h` and
`[X_a, X_b]` is the active cone of the profile of the construction,

`‖τ^(1/2 + h) • u (1 - τ, dilate h τ y) - V₁ (y)‖ ≤ C τ^h`,

with `V₁ = leadingField SelectedPrimary.certificate SelectedPrimary.modulation`. The conditions
on `X₁` are written `r_y²/2 < X_a q₁` and `X_b q₁ < r_y²/2 ≤ 2 X_b q₁`. `C` and `ε` are
existential.

Why it matters: it is the only statement of this file about the velocity of the construction,
and it holds on both sides of the active cone, not in it.
Idea of the proof: the similarity radius `X` of the dilated point is `X₁` exactly, so the point
is off the active cone, where the velocity is the base velocity
(`LeiRen.HeatExterior.exists_fields_cylinder`); there `exists_norm_dilate_sub_le` applies. -/
theorem exists_norm_dilate_fields_sub_le (hmono : StrictMono a) (ha0 : 0 < a 0) (R : ℝ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ τ : ℝ, 0 < τ → τ < ε → ∀ y : ℝ^3, |y 0| ≤ R → |y 1| ≤ R →
      ‖dilate SelectedPrimary.h τ y‖ < ε →
      τ * PhysicalWaveSum.physicalQ SelectedPrimary.h (0, y) ≤ 1 →
      (radialEnergy y < NominalConeAssembly.activeLeft SelectedPrimary.nominal *
          PhysicalWaveSum.physicalQ SelectedPrimary.h (0, y) ∨
        NominalConeAssembly.activeRight SelectedPrimary.nominal *
            PhysicalWaveSum.physicalQ SelectedPrimary.h (0, y) < radialEnergy y ∧
          radialEnergy y ≤ 2 * NominalConeAssembly.activeRight SelectedPrimary.nominal *
            PhysicalWaveSum.physicalQ SelectedPrimary.h (0, y)) →
      ‖τ ^ (1 / 2 + SelectedPrimary.h) •
          StageWindow.velocity B N0 hN a (1 - τ, dilate SelectedPrimary.h τ y) -
        leadingField SelectedPrimary.certificate SelectedPrimary.modulation y‖ ≤
        C * τ ^ SelectedPrimary.h := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have hXa := NominalConeAssembly.activeLeft_pos SelectedPrimary.nominal
  have hXb := LeadingStressWeights.activeRight_pos SelectedPrimary.nominal
  have hXab := LeadingStressWeights.activeLeft_lt_activeRight SelectedPrimary.nominal
  -- near the singular point the velocity is the base velocity off the active cone
  obtain ⟨ε, hε, hcyl⟩ := LeiRen.HeatExterior.exists_fields_cylinder B hN hmono ha0
  -- the statement for the base flow of the construction
  obtain ⟨C, hC, hb⟩ := exists_norm_dilate_sub_le SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.upper B R
  refine ⟨C, ε, hC, hε, fun τ hτ hτε y hy0 hy1 hnorm hq1 hX ↦ ?_⟩
  have hq₁ : 0 < PhysicalWaveSum.physicalQ SelectedPrimary.h (0, y) :=
    PhysicalWaveSum.physicalQ_pos hh hh1 (w := (0, y)) (show (0 : ℝ) < 1 from zero_lt_one)
  -- the similarity scale of the dilated point is `τ q₁`, so its similarity radius is `X₁`
  have hqs : PhysicalWaveSum.physicalQ SelectedPrimary.h
      (1 - τ, dilate SelectedPrimary.h τ y) =
      τ * PhysicalWaveSum.physicalQ SelectedPrimary.h (0, y) := by
    change SimilarityProfile.q SelectedPrimary.h
      (profilePoint (1 - τ) (dilate SelectedPrimary.h τ y)) = _
    rw [profilePoint_dilate SelectedPrimary.h hτ y]
    exact SimilarityHomogeneity.q_physicalScale hh hh1 hτ zero_lt_one
  -- the dilated point is off the active cone
  have hoff : radialEnergy (dilate SelectedPrimary.h τ y) <
        NominalConeAssembly.activeLeft SelectedPrimary.nominal *
          PhysicalWaveSum.physicalQ SelectedPrimary.h (1 - τ, dilate SelectedPrimary.h τ y) ∨
      NominalConeAssembly.activeRight SelectedPrimary.nominal *
          PhysicalWaveSum.physicalQ SelectedPrimary.h (1 - τ, dilate SelectedPrimary.h τ y) <
        radialEnergy (dilate SelectedPrimary.h τ y) := by
    rw [hqs, radialEnergy_dilate SelectedPrimary.h hτ.le y]
    rcases hX with h | ⟨h, -⟩
    · exact Or.inl ((mul_lt_mul_of_pos_left h hτ).trans_eq (by ring))
    · exact Or.inr (lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left h hτ))
  -- the point `(0, y)` is in the profile rectangle of the base flow
  have hbox : radialEnergy y ≤
      AnnularSlowBase.boxRadius SelectedPrimary.nominal SelectedPrimary.upper *
        PhysicalWaveSum.physicalQ SelectedPrimary.h (0, y) := by
    have hupper : 2 * NominalConeAssembly.activeRight SelectedPrimary.nominal ≤
        AnnularSlowBase.boxRadius SelectedPrimary.nominal SelectedPrimary.upper :=
      le_max_left SelectedPrimary.upper _
    rcases hX with h | ⟨-, h⟩
    · exact h.le.trans (mul_le_mul_of_nonneg_right
        (hXab.le.trans (le_max_right _ _)) hq₁.le)
    · exact h.trans (mul_le_mul_of_nonneg_right hupper hq₁.le)
  -- replace the velocity of the construction by the base velocity
  have heq := ((hcyl (1 - τ) (by linarith) (by linarith) (dilate SelectedPrimary.h τ y)
    hnorm).1 hoff).1
  rw [heq]
  exact hb τ hτ y hy0 hy1 hq1 hbox

end Fields

end NavierStokes.SelfSimilar.AnisotropicZoom
