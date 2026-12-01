/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalMeanTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.PhysicalMeanEstimate
public import Euler.Torus.Terminal.MeanTimeCalculus

/-!
# The equations for the time derivatives of the label velocity of the mean

The time derivative of order `n + 1` of the label velocity `v` of a mean solves an equation whose
right side has `v` and the source only up to the order `n`.
`TorusEuler.EndpointPhysicalMeanRecovery.exists_terminalTimeEquation`: for the record of a mean
solve, `ℙ(K ∂ₜⁿ⁺¹v) = ℙ(∑ᵢ (n choose i) (∂ₜⁱΩ) ∂ₜⁿ⁻ⁱv + ∂ₜⁿg - ∑ᵢ (n+1 choose i+1) (∂ₜⁱ⁺¹K)
∂ₜⁿ⁻ⁱv)`, with `g = Fᵀ force`. The deformation `F` must be smooth on the slab and the force smooth
and periodic. `Euler.Torus.Terminal.MeanGain` uses it for the induction on the time order.

## Motivation

Which equation does the time derivative of order `n + 1` of the label velocity of a mean
correction satisfy, and how many time derivatives of the source does it contain? Section 2 of
the auxiliary note on terminal smoothness answers with a displayed identity: the operator
`v ↦ ℙ(K v)` applied to `∂ₜⁿ⁺¹v` is the projection of an expression that contains `v` and the
source only to the time order `n`. This module proves the identity for the solution that the
mean solve of the hierarchy returns. It is the reason for the gain of one time derivative in
equation (2.3) of the note, and it serves the auxiliary theorem on terminal smoothness.

## The idea

The record of a mean solve holds the equation (4.9) of the paper, integrated once in time:
`ℙ(K v) = c + ℙ ∫₀ᵗ Ω v - ℙ L`, with a constant field `c`. The source is `L = -∫₀ᵗ g` with
`g = (DₐX)ᵀ f`, and the same holds for every label derivative of `L`. One derivative in time
removes the constant and the two integrals: `ℙ ∂ₜ(K v) = ℙ(Ω v + g)`. Differentiate `n` more
times, apply the Leibniz rule on both sides, and keep on the left the one term in which all
`n + 1` derivatives fall on `v`:
`ℙ(K ∂ₜⁿ⁺¹v) = ℙ(∑ᵢ (n choose i) (∂ₜⁱΩ) ∂ₜⁿ⁻ⁱv + ∂ₜⁿg - ∑ᵢ (n+1 choose i+1) (∂ₜⁱ⁺¹K) ∂ₜⁿ⁻ⁱv)`,
with both sums over `0 ≤ i ≤ n`. The time derivatives are taken in the half-Hölder space, where
the Leray projection and the multiplication by a coefficient are bounded linear maps.

## Main results

* **all** `TorusEuler.EndpointPhysicalMeanRecovery.exists_terminalTimeEquation`: for every record
  `rec` of a mean solve on `[0, T]` whose deformation `F` is smooth on the closed slab and whose
  force is smooth and periodic, there is a realization `jet` of the label derivative words of
  `g = Fᵀ force` in the half-Hölder space such that every source word of the record is minus
  the primitive in time of the corresponding word of `g`, and such that the displayed identity
  holds for every `n` and every `t ∈ [0, T]`, with `v = rec.curve`, `K` and `Ω` the coefficients
  of the record and `g` the word of length zero of `jet`.

## Relations

The identity is `TorusEuler.terminalProjectedHigherTimeDerivative` applied to the equation
`projected_integrated` of the record `TorusEuler.EndpointPhysicalMeanRecovery`
(`Euler.Torus.Endpoint.PhysicalMeanSolve`). The relation between the source and `g` is
`TorusEuler.endpointSourceWords_eq_negPrimitive` and
`TorusEuler.endpointSourceCurve_eq_negPrimitive_of_lift`
(`Euler.Torus.Endpoint.PhysicalJetEstimates`). Later use:
`TorusEuler.HierarchyTwistedProfile.selectedMean_timeJetSeminorm_le_of_holderCaps` passes the
identity to `TorusEuler.terminalMeanWords_timeJet_bound` and the relation between the source and
`g` to `TorusEuler.EndpointPhysicalMeanRecovery.terminalInitialWordBounds`.

## What stays open

The module proves an identity and no estimate. The identity is stated for the word of length
zero; its label derivatives are taken in `TorusEuler.terminalMeanWords_timeJet_bound`. The note
writes the right side with the coefficient `2 (DₐX)ᵀ ∂ₜDₐX = ∂ₜK - Ω`; here `Ω` and the time
derivatives of `K` appear separately, which is the same expression by Pascal's rule.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "C½" => HalfHolder A Vec3
local notation "S" => endpointHalfHolderSolenoidal
local notation "Coeff" => Vec3 →L[ℝ] Vec3
local notation "K½" => HalfHolder A Coeff
local notation "Time(" T ")" => Icc (0 : ℝ) T
local notation "Slab(" T ")" => Set.prod (Time(T)) (univ : Set Vec3)

/-- The norm of the space of divergence-free half-Hölder fields on the torus, as a named local
instance. -/
local instance terminalMeanSolenoidalNormedGroup : NormedAddCommGroup S := inferInstance
/-- The real normed space structure of the space of divergence-free half-Hölder fields on the
torus, as a named local instance. -/
local instance terminalMeanSolenoidalNormedSpace : NormedSpace ℝ S := inferInstance

private theorem terminalMeanCoefficientMul_jet {T t : ℝ} (hT : 0 < T) (ht : t ∈ Time(T))
    {K : ℝ → K½} (hK : ContDiffOn ℝ ∞ K Time(T)) (i : ℕ) :
    terminalTimeJet T i (fun r => (K r).coefficientMul) t =
      (terminalTimeJet T i K t).coefficientMul :=
  terminalIteratedDerivWithin_clm (F := K½) (G := C½ →L[ℝ] C½)
    (uniqueDiffOn_Icc hT) (HalfHolder.coefficientMulL : K½ →L[ℝ] (C½ →L[ℝ] C½)) hK i ht

set_option maxHeartbeats 5500000 in
/-- Differentiating the original projected mean equation gives the instantaneous
kinetic solve at time order `n + 1`. The forcing enters through order `n`
and consists of the actual deformation adjoint applied to the physical force. In detail: let
`rec` be the record of a mean solve on `[0, T]` with the deformation `F`, the force `force` and
the label velocity `rec.curve`, where `F` is smooth on `[0, T] × ℝ³` and the force is smooth and
periodic. Then there is a realization `jet`, in the half-Hölder space, of the label derivative
words of `g = Fᵀ force` such that every source word of the record is minus the primitive in
time of the corresponding word of `g`, and such that for every `n` and every `t ∈ [0, T]`, with
`K` and `Ω` the coefficients of the record and `v = rec.curve`,
`ℙ(K ∂ₜⁿ⁺¹v) = ℙ(∑ᵢ (n choose i) (∂ₜⁱΩ) ∂ₜⁿ⁻ⁱv + ∂ₜⁿg - ∑ᵢ (n+1 choose i+1) (∂ₜⁱ⁺¹K) ∂ₜⁿ⁻ⁱv)`,
both sums over `i ≤ n`. This is the displayed identity for `∂ₜˡ⁺¹v` in Section 2 of the auxiliary
note. `HierarchyTwistedProfile.selectedMean_timeJetSeminorm_le_of_holderCaps` uses it for the
induction on the time order. The proof applies `terminalProjectedHigherTimeDerivative` to the
integrated equation `rec.projected_integrated`, after the source has been written as minus the
primitive of `g`. -/
theorem EndpointPhysicalMeanRecovery.exists_terminalTimeEquation {T D L : ℝ}
    {hT : 0 < T} {F M : ℝ × A → Coeff} {force v : Velocity}
    (rec : EndpointPhysicalMeanRecovery hT D L F M force v)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => F (z.1, toUnitTorus z.2)) Slab(T))
    (hforce : ContDiffOn ℝ ∞ (Function.uncurry force) Slab(T))
    (hper : ∀ t ∈ Time(T), SpatiallyPeriodic (force t)) :
    let pull (z : ℝ × Vec3) := (F (z.1, toUnitTorus z.2)).adjoint (force z.1 z.2)
    ∃ jet : EndpointSlabHalfHolderJets T coordinateDirection pull,
      (∀ w, EqOn (rec.jets.source.curve w) (fun r => -endpointPrimitive (jet.curve w) r) Time(T)) ∧
      ∀ n t, t ∈ Time(T) →
        let K := rec.jets.kinetic.curve []
        let Ω := rec.jets.vorticity.curve []
        endpointStrongSpatialProjection ((K t).coefficientMul (terminalTimeJet T (n + 1) rec.curve t).val) =
          endpointStrongSpatialProjection
            ((∑ i ∈ Finset.range (n + 1), n.choose i •
              (terminalTimeJet T i Ω t).coefficientMul (terminalTimeJet T (n - i) rec.curve t).val) +
              terminalTimeJet T n (jet.curve []) t -
              ∑ i ∈ Finset.range (n + 1), (n + 1).choose (i + 1) •
                (terminalTimeJet T (i + 1) K t).coefficientMul (terminalTimeJet T (n - i) rec.curve t).val) := by
  intro pull
  have hAdj : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => (F (z.1, toUnitTorus z.2)).adjoint) Slab(T) :=
    (ContinuousLinearMap.adjoint : Coeff ≃ₗᵢ[ℝ] Coeff).contDiff.comp_contDiffOn hF
  have hPull : ContDiffOn ℝ ∞ pull Slab(T) := hAdj.clm_apply hforce
  have hPullPer (t : ℝ) (ht : t ∈ Time(T)) : SpatiallyPeriodic (fun x => pull (t, x)) := by
    intro p x
    dsimp only [pull]
    rw [(toUnitTorus_eq_iff _ _).mpr ⟨p, rfl⟩, hper t ht p x]
  -- the words of `g = Fᵀ force` as curves of half-Hölder fields
  obtain ⟨jet⟩ := exists_endpointSlabHalfHolderJets hT coordinateDirection pull hPull hPullPer
  -- the source of the record is minus the primitive in time of `g`
  have hSrcEq : EqOn (rec.jets.source.curve [])
      (fun r => -endpointPrimitive (jet.curve []) r) Time(T) :=
    endpointSourceCurve_eq_negPrimitive_of_lift (rec.jets.source.curve []) (jet.curve [])
      (fun r x => pull (r, x)) (jet.smooth []).continuousOn
      (fun r hr x => jet.eval_lift [] r hr x)
      (fun r hr x => rec.jets.source.eval_lift [] r hr x)
  refine ⟨jet, ?_, ?_⟩
  · intro w
    exact endpointSourceWords_eq_negPrimitive hT rec.jets.source.curve jet.curve coordinateDirection w.length
      (fun r _ => (rec.jets.source.smooth r).differentiableOn (by simp))
      (fun r _ => (jet.smooth r).continuousOn)
      (fun i r _ => rec.jets.source.spatialDerivative i r)
      (fun i r _ => jet.spatialDerivative i r) hSrcEq w le_rfl
  intro n t ht K Ω
  obtain ⟨words⟩ := rec.words 0
  have hv : ContDiffOn ℝ ∞ rec.curve Time(T) :=
    (words.smooth [] (by simp)).congr (fun r hr => (words.base_eq hr).symm)
  have hK : ContDiffOn ℝ ∞ K Time(T) := rec.jets.kinetic.smooth []
  have hΩ : ContDiffOn ℝ ∞ Ω Time(T) := rec.jets.vorticity.smooth []
  let v₀ (r : ℝ) : C½ := (rec.curve r).val
  have hv₀ : ContDiffOn ℝ ∞ v₀ Time(T) :=
    endpointHalfHolderSolenoidal.subtypeL.contDiff.comp_contDiffOn hv
  -- the integrated equation of the record, with the source written through `g`
  obtain ⟨c, hEq⟩ := rec.projected_integrated
  have hEq' (r : ℝ) (hr : r ∈ Time(T)) :
      endpointStrongSpatialLeray ((K r).coefficientMul (v₀ r)) =
        c.val + endpointStrongSpatialLeray (endpointPrimitive (fun s => (Ω s).coefficientMul (v₀ s)) r) +
          endpointStrongSpatialLeray (endpointPrimitive (jet.curve []) r) := by
    have eq := hEq r hr
    rw [hSrcEq hr, map_neg, sub_neg_eq_add] at eq
    exact congrArg (fun w : S => w.val) eq
  -- differentiate `n + 1` times in time, with the Leibniz rule
  have hHigher := terminalProjectedHigherTimeDerivative (X := C½) (B := C½) hT endpointStrongSpatialLeray c.val
    (fun r => (K r).coefficientMul) (fun r => (Ω r).coefficientMul) v₀ (jet.curve [])
    (HalfHolder.contDiffOn_coefficientMul hK) (HalfHolder.contDiffOn_coefficientMul hΩ) hv₀ (jet.smooth [])
    hEq' n t ht
  have hJetV (i : ℕ) : terminalTimeJet T i v₀ t = (terminalTimeJet T i rec.curve t).val :=
    terminalIteratedDerivWithin_clm (F := S) (G := C½) (uniqueDiffOn_Icc hT)
      endpointHalfHolderSolenoidal.subtypeL hv i ht
  apply Subtype.ext
  change endpointStrongSpatialLeray _ = endpointStrongSpatialLeray _
  simpa only [terminalMeanCoefficientMul_jet hT ht hK, terminalMeanCoefficientMul_jet hT ht hΩ, hJetV]
    using hHigher

end

end TorusEuler
