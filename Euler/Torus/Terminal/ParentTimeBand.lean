/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalParentTimeBand.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Induction.StageConstruction
public import Euler.Torus.Induction.TruncatedChildStage
public import Euler.Torus.Terminal.TimeJet

/-!
# Fourier support and Bernstein bounds for the time derivatives of a stage

Time derivatives of every order keep the Fourier band of a field, at the two ends of the time
interval too. `TorusEuler.InductiveEulerStage.exists_slabTimeJet_bernsteinBounds` gives constants
`K m ≥ 0`, the same for every stage and every time order `q`, such that `|∂ₜ^q U| ≤ A` on the slab
implies `|Dᵐ ∂ₜ^q U| ≤ K m A μ^(5m)`, where `μ > 0` is the frequency of the stage. The residual
satisfies the same bound; its time derivatives have the band `4 μ⁵`, those of the velocity `2 μ⁵`.
`Euler.Torus.Terminal.ParentTime` uses these bounds.

## Motivation

After Lemma 1.3, the auxiliary note on terminal smoothness observes that the time derivatives
`∂ₜ^i U_j` and `∂ₜ^i R_j` of a stage and of its residual have Fourier modes of size at most
`2 Λ_j` and `4 Λ_j` only, so that the Bernstein inequality (B.1) of the paper bounds all their
spatial derivatives: a derivative of order `m` costs `C_m Λ_j^m = C_m λ_j^(5m)`. Is this true
for the one-sided time derivatives at the two ends of the time interval, and with constants
that do not depend on the time order? This module proves both. The bounds are the spatial part
of bound (2.1) of the note, and they serve the auxiliary theorem on terminal smoothness.

## The idea

A Fourier coefficient is a bounded linear functional of a continuous field on the torus, so
the Fourier coefficient of a time derivative is the time derivative of the Fourier coefficient.
If the coefficient vanishes on the whole closed time interval, so does its derivative within
the interval, at the two ends too. Hence the time derivatives of every order keep the Fourier
band of the field. The velocity of a stage has the band `2 μ⁵`, with `μ` its frequency, by
(T1) of Theorem 7.1. Its residual is the Leray projection of `∂ₜU + div(U ⊗ U)`, which is
quadratic in `U`, so it has the band `4 μ⁵`. For a field with band `4 D` and supremum `A`, the
inequality (B.1) gives the bound `K m * A * D ^ m` for the derivatives of order `m`, with
constants `K m` that depend on `m` only.

## Main results

* **lemma** `TorusEuler.exists_slabTimeJet_torusFourierBand`: let `f` be smooth on `[a, b] × ℝ³`,
  `a < b`, and periodic, and at every time of `[a, b]` the lift of a continuous field on the
  torus whose Fourier coefficients vanish at the frequencies larger than `R`. Then for every
  `q` the same holds for the time derivative of order `q` of `f` within `[a, b]`.
* **family** `TorusEuler.InductiveEulerStage.exists_velocity_slabTimeJet_torusFourierBand`: for
  every stage with slab `[0, S]`, `S > 0`, and frequency `μ`, every time derivative of the
  velocity has the band `2 μ⁵` at every time of the slab.
* **family** `TorusEuler.InductiveEulerStage.exists_residual_slabTimeJet_torusFourierBand`: for
  every stage with `S > 0` and `μ ≥ 0`, every time derivative of the residual has the band
  `4 μ⁵`.
* **family** `TorusEuler.InductiveEulerStage.exists_slabTimeJet_bernsteinBounds`: there are
  constants `K m ≥ 0` such that for every stage of every schedule with `S > 0` and `μ > 0`, every
  time order `q` and all `A, B ≥ 0`: if `|∂ₜ^q U| ≤ A` on the slab then `|Dᵐ ∂ₜ^q U| ≤ K m A μ^(5m)`
  there for every `m`, and if `|∂ₜ^q R_U| ≤ B` then `|Dᵐ ∂ₜ^q R_U| ≤ K m B μ^(5m)`.

## Relations

The module uses `TorusEuler.mFourierCoeff_timeDerivative_eq_zero_outside_band`
(`Euler.Torus.Induction.ParentVelocityEstimates`) for one time derivative, the band of the
residual from `TorusEuler.exists_closedSlab_momentumResidual_projectedData`
(`Euler.Torus.Induction.TruncatedChildStage`), the Bernstein inequality
`TorusEuler.exists_bandBernsteinJetBounds` (`Euler.Torus.Flow.ParentResidualEstimates`), and the
time derivatives `TorusEuler.slabTimeJet` with their smoothness and periodicity. The two
statements on stages are the first lemma applied to the velocity and to the residual. Later
use: `TorusEuler.InductiveEulerStage.exists_slabTimeJet_succ_velocity_bound` and
`TorusEuler.InductiveEulerStage.exists_terminalParentTime_bounds` use the Bernstein bounds for
bound (2.1) of the note.

## What stays open

The suprema `A` and `B` of the time derivatives are hypotheses; they are the content of
Lemma 1.3 of the note, which the induction on the time order proves. The constants `K m` are
those of the Bernstein inequality and are not computed.
-/

@[expose] public section

open Set UnitAddTorus
open scoped ContDiff

namespace TorusEuler

local notation "Labels" => UnitAddTorus (Fin 3)

/-- Each time jet retains the initial closed-slab Fourier band, at both endpoints
as well as at interior times. In detail: let `f` be smooth on `[a, b] × ℝ³` with `a < b` and
periodic at every time of `[a, b]`, and let `g t` be continuous fields on the torus such that,
for `t ∈ [a, b]`, `f t` is the lift of `g t` and the Fourier coefficients of `g t` vanish at all
frequencies of norm larger than `R`. Then for every `q` there are continuous fields `gq t` on
the torus such that, for `t ∈ [a, b]`, the time derivative of order `q` of `f` within `[a, b]` is
the lift of `gq t`, and the Fourier coefficients of `gq t` vanish at the same frequencies. The
two statements on stages below are instances. The proof is an induction on `q` with
`mFourierCoeff_timeDerivative_eq_zero_outside_band`: a Fourier coefficient of a time derivative
is the time derivative of the Fourier coefficient. -/
theorem exists_slabTimeJet_torusFourierBand {a b R : ℝ} {f : Velocity} (hab : a < b)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc a b, SpatiallyPeriodic (f t))
    (g : ℝ → C(Labels, Vec3))
    (hg : ∀ t ∈ Icc a b, (∀ x, g t (toUnitTorus x) = f t x) ∧ RealTorusFourierBand R (g t))
    (q : ℕ) :
    ∃ gq : ℝ → C(Labels, Vec3),
      ∀ t ∈ Icc a b, (∀ x, gq t (toUnitTorus x) = slabTimeJet a b q f t x) ∧
        RealTorusFourierBand R (gq t) := by
  induction q with
  | zero => exact ⟨g, by simpa only [slabTimeJet, iteratedDerivWithin_zero] using hg⟩
  | succ q ih =>
    classical
    obtain ⟨gq, hgq⟩ := ih
    have hsl (t : ℝ) (ht : t ∈ Icc a b) :=
      (slabTimeJet_periodic hper (q + 1) ht).exists_continuousTorusFunction
        (slabTimeJet_slice_smooth hab hf (q + 1) ht).continuous
    let gq₁ (t : ℝ) : C(Labels, Vec3) := if ht : t ∈ Icc a b then (hsl t ht).choose else 0
    have hRep (t : ℝ) (ht : t ∈ Icc a b) (x : Vec3) :
        gq₁ t (toUnitTorus x) = slabTimeJet a b (q + 1) f t x := by
      simp only [gq₁, dite_eq_left ht]
      exact (hsl t ht).choose_spec x
    refine ⟨gq₁, fun t ht => ⟨hRep t ht, ?_⟩⟩
    intro k hk
    have hq : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => gq z.1 (toUnitTorus z.2))
        (Icc a b ×ˢ (univ : Set Vec3)) :=
      (slabTimeJet_smooth hab hf q).congr (fun z hz => (hgq z.1 hz.1).1 z.2)
    apply mFourierCoeff_timeDerivative_eq_zero_outside_band hab gq hq
      (fun r hr => (hgq r hr).2) ht (gq₁ t) _ k hk
    intro x
    rw [hRep t ht x]
    exact (hasDerivWithinAt_slabTimeJet hab hf q ht x).congr_of_mem
      (fun r hr => (hgq r hr).1 x) ht

namespace InductiveEulerStage

variable {P : InductiveEulerParameters} {n : ℕ} {activation : ℝ}

local notation "S" => P.slab n activation
local notation "μ" => P.frequency n

/-- Higher time derivatives of the actual velocity are supported in its
original stage band. In detail: for every stage with slab `[0, S]`, `S > 0`, and frequency `μ`,
and for every `q`, the time derivative of order `q` of the velocity within `[0, S]` is, at every
time of `[0, S]`, the lift of a continuous field on the torus whose Fourier coefficients vanish
at all frequencies of norm larger than `2 μ⁵`. The auxiliary note states this after Lemma 1.3,
with `Λ_j = λ_j⁵`; `exists_slabTimeJet_bernsteinBounds` uses it. The proof applies
`exists_slabTimeJet_torusFourierBand` to the band of the stage. -/
theorem exists_velocity_slabTimeJet_torusFourierBand (s : InductiveEulerStage P n activation)
    (hS : 0 < S) (q : ℕ) :
    ∃ g : ℝ → C(Labels, Vec3), ∀ t ∈ Icc 0 S,
      (∀ x, g t (toUnitTorus x) = slabTimeJet 0 S q s.velocity t x) ∧
        RealTorusFourierBand (2 * μ ^ 5) (g t) :=
  exists_slabTimeJet_torusFourierBand (f := s.velocity) hS s.smooth_velocity (fun t _ => s.periodic_velocity t)
    s.torusVelocity (fun t ht => ⟨fun _ => rfl, s.velocity_band t ht⟩) q

/-- Higher time derivatives of the actual residual retain the doubled stage
band from the projected momentum equation. In detail: for every stage with slab `[0, S]`,
`S > 0`, and frequency `μ ≥ 0`, and for every `q`, the time derivative of order `q` of the
residual within `[0, S]` is, at every time of `[0, S]`, the lift of a continuous field on the
torus whose Fourier coefficients vanish at all frequencies of norm larger than `4 μ⁵`.
`exists_slabTimeJet_bernsteinBounds` uses it. The proof takes the band `4 μ⁵` of the residual,
which is the Leray projection of an expression quadratic in the velocity, from
`exists_closedSlab_momentumResidual_projectedData`, and applies
`exists_slabTimeJet_torusFourierBand`. -/
theorem exists_residual_slabTimeJet_torusFourierBand (s : InductiveEulerStage P n activation)
    (hS : 0 < S) (hμ : 0 ≤ μ) (q : ℕ) :
    ∃ g : ℝ → C(Labels, Vec3), ∀ t ∈ Icc 0 S,
      (∀ x, g t (toUnitTorus x) = slabTimeJet 0 S q s.residual t x) ∧
        RealTorusFourierBand (4 * μ ^ 5) (g t) := by
  classical
  have hSmooth : ContDiffOn ℝ ∞ (Function.uncurry s.residual) (Icc 0 S ×ˢ (univ : Set Vec3)) :=
    contDiffOn_closedSlab_momentumResidual (u := s.velocity) hS s.smooth_velocity s.smooth_pressure
  have hPeriodic (t : ℝ) (ht : t ∈ Icc 0 S) : SpatiallyPeriodic (s.residual t) :=
    spatiallyPeriodic_closedSlab_momentumResidual ht
      (contDiff_spatialSlice (f := s.velocity) s.smooth_velocity ht)
      (contDiff_spatialSlice s.smooth_pressure ht) (fun r _ => s.periodic_velocity r)
      (s.periodic_pressure t ht)
  have hResidual (t : ℝ) (ht : t ∈ Icc 0 S) : ∃ R : C(Labels, Vec3),
      (∀ x, R (toUnitTorus x) = s.residual t x) ∧ RealTorusFourierBand (4 * μ ^ 5) R := by
    obtain ⟨R, _, hRep, hBand, _, _⟩ := exists_closedSlab_momentumResidual_projectedData
      hS (pow_nonneg hμ 5) ht s.torusVelocity s.pressure s.smooth_velocity s.smooth_pressure
      (s.periodic_pressure t ht) s.velocity_band s.divergence_free (s.projected_eq t ht)
    exact ⟨R, hRep, hBand⟩
  let g (t : ℝ) : C(Labels, Vec3) := if ht : t ∈ Icc 0 S then (hResidual t ht).choose else 0
  refine exists_slabTimeJet_torusFourierBand hS hSmooth hPeriodic g (fun t ht => ?_) q
  simp only [g, dite_eq_left ht]
  exact (hResidual t ht).choose_spec

/-- The same spatial Bernstein constants work for every time order and both
actual stage fields. Each spatial derivative costs exactly the stage cutoff
scale `μ ^ 5`. In detail: there are constants `K m ≥ 0` such that the following holds for every
stage `U` of every schedule, on its slab `[0, S]` with `S > 0` and with frequency `μ > 0`, for
every time order `q` and all `A, B ≥ 0`. If `|∂ₜ^q U| ≤ A` at every time and point of the slab,
then the spatial derivative of order `m` of `∂ₜ^q U` has norm at most `K m * A * (μ ^ 5) ^ m`
there, for every `m`. If `|∂ₜ^q R_U| ≤ B` for the residual `R_U`, then the spatial derivative of
order `m` of `∂ₜ^q R_U` has norm at most `K m * B * (μ ^ 5) ^ m`. This is the use of (B.1) after
Lemma 1.3 of the auxiliary note; `exists_terminalParentTime_bounds` applies it. The proof
applies the Bernstein inequality `exists_bandBernsteinJetBounds` to the fields on the torus
given by the two statements above. -/
theorem exists_slabTimeJet_bernsteinBounds :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {activation : ℝ}
        (s : InductiveEulerStage P n activation), 0 < P.slab n activation → 0 < P.frequency n →
        ∀ (q : ℕ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
        let stageEnd := P.slab n activation
        let D := P.frequency n ^ 5
        ((∀ t ∈ Icc 0 stageEnd, ∀ x, ‖slabTimeJet 0 stageEnd q s.velocity t x‖ ≤ A) →
          ∀ m, ∀ t ∈ Icc 0 stageEnd, ∀ x,
            ‖iteratedFDeriv ℝ m (slabTimeJet 0 stageEnd q s.velocity t) x‖ ≤ K m * A * D ^ m) ∧
        ((∀ t ∈ Icc 0 stageEnd, ∀ x, ‖slabTimeJet 0 stageEnd q s.residual t x‖ ≤ B) →
          ∀ m, ∀ t ∈ Icc 0 stageEnd, ∀ x,
            ‖iteratedFDeriv ℝ m (slabTimeJet 0 stageEnd q s.residual t) x‖ ≤ K m * B * D ^ m) := by
  obtain ⟨K, hK, hBernstein⟩ := exists_bandBernsteinJetBounds
  refine ⟨K, hK, ?_⟩
  intro P n activation s hS hμ q A B hA hB
  let freq := P.frequency n
  have hD : 0 < freq ^ 5 := pow_pos hμ 5
  have hLift (f : Vec3 → Vec3) (g : C(Labels, Vec3)) {C : ℝ}
      (hC : 0 ≤ C) (hEq : ∀ x, g (toUnitTorus x) = f x)
      (hBand : RealTorusFourierBand (4 * freq ^ 5) g) (hSup : ∀ x, ‖f x‖ ≤ C) :
      ∀ m x, ‖iteratedFDeriv ℝ m f x‖ ≤ K m * C * (freq ^ 5) ^ m := by
    have hg : ‖g‖ ≤ C := (ContinuousMap.norm_le g hC).mpr fun z => by
      obtain ⟨x, rfl⟩ := toUnitTorus_surjective z
      rw [hEq x]
      exact hSup x
    simpa only [funext hEq] using (hBernstein g hD hC hg hBand).2
  obtain ⟨U, hU⟩ := s.exists_velocity_slabTimeJet_torusFourierBand hS q
  obtain ⟨R, hR⟩ := s.exists_residual_slabTimeJet_torusFourierBand hS hμ.le q
  refine ⟨fun hV m t ht x => ?_, fun hW m t ht x => ?_⟩
  · have hBand : RealTorusFourierBand (4 * freq ^ 5) (U t) := fun k hk =>
      (hU t ht).2 k ((show 2 * freq ^ 5 ≤ 4 * freq ^ 5 by linarith only [hD]).trans_lt hk)
    exact hLift _ _ hA (hU t ht).1 hBand (hV t ht) m x
  · exact hLift _ _ hB (hR t ht).1 (hR t ht).2 (hW t ht) m x

end InductiveEulerStage

end TorusEuler
