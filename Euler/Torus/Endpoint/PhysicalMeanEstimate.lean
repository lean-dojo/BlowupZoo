/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointPhysicalMeanEstimate.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.PhysicalInverseCaps
public import Euler.Torus.Endpoint.PhysicalJetEstimates
public import Euler.Torus.Endpoint.PhysicalMeanSolve
import PDE.Analysis.Calculus.SpaceTime.TimeFirst

/-!
# The mean correction is bounded at every order by its force

The mean correction `B` exceeds the force that it removes by at most a constant times a power of the
size `D` of the parent. `TorusEuler.exists_endpointPhysicalForcedMean_withUniformEstimate` proves
`‖B‖_[n] ≤ C n * D ^ (p + 2 + 2 * s) * ‖force‖_[n+1]` for the mean of the solve, with the radius
`ℓ = (D ^ s)⁻¹` and `s ≥ s₀`, under the hypotheses of the solve and bounds on the parent.
`Euler.Torus.Paper.PhysicalMeanStatements` uses it, and `Euler.Torus.Hierarchy.PhysicalSolvers` uses
the form for a given record, `TorusEuler.exists_endpointPhysicalRecoveredMean_parentBound`.

## Motivation

How large is the mean correction of the endpoint problem, with all its label derivatives,
compared with the force that it removes? This module proves the estimate (5.12) of
Proposition 5.2 of the paper (Section 5.3) for the label velocity and the mean that the forced
endpoint solve on the closed time slab returns. The expansion of Section 5 needs it at every
level: a mean correction may exceed its source only by a fixed power of the size `D` of the
parent.

## The idea

The mean is `B = (DₐX) v`. The label velocity `v` solves the integrated equation (4.9) with the
source `L = -∫₀ᵗ (DₐX)ᵀ f`, where `f` is the force in labels. A label derivative of `v` solves
the same equation: its source is the derivative of `L` plus the Leibniz terms in which at least
one derivative falls on the coefficients `K` and `Ω`. So the inverse of order zero, with its
constant `A`, bounds every derivative of `v` in the Hölder norm by `A` times these terms. This is
Lemma D.3 of the paper for the mean. Label derivatives are weighted by a radius `ℓ = D^(-s)`. A
derivative of `K` or `Ω` of order `m ≥ 1`, with its weight `ℓ^m`, is at most a constant times
`D^9 ℓ^(1/2)`, which is (5.13). If `A ≤ D^p` and `s ≥ 2 (p + 9)`, then `A D^9 ℓ^(1/2) ≤ 1`, so
the Leibniz terms cost a constant that depends only on the order, and an induction on the order
bounds `v` by `A` times the source, which is (5.14). The products with `DₐX` and with its
transpose cost `D ℓ^(-1/2)` each. Passing from Hölder norms to suprema costs one derivative of
the force and a factor `ℓ^(-1/2)`. The powers of `D` add up to at most `p + 2 + 2 s`.

The norm `‖c‖_[n]` of (D.1), for a field that does not depend on the phase, is the sum over the
label derivatives of order `m ≤ n` of `ℓ^m` times their suprema over the time slab. In Lean it is
`hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ) n`, a sum over sorted words of
coordinate directions, and `True` in place of `False` gives the Hölder norm `‖c‖_[n],1/2`.

## Main results

* **all** `TorusEuler.exists_endpointPhysicalForcedMean_withUniformEstimate`: let `R` be a table
  of nonnegative constants. There are exponents `p`, `s₀` and constants `C n ≥ 0` such that the
  following holds for every parent velocity `U` with flow `X` on `[0, T]`, `0 < T ≤ 1`, and all
  `D ≥ 2`, `0 ≤ L ≤ D` with: `U` smooth and periodic, `‖DₐX‖ ≤ D`, `‖(DₐX)⁻¹‖ ≤ D`,
  `‖Dᵏ U‖ ≤ R n * D ^ k` for `1 ≤ k ≤ n`, `‖M‖ ≤ L` and `H# ≤ Id`. For every smooth periodic
  force there are smooth periodic `v`, `Z`, `B` and `q`, with `q` of mean zero, such that
  `Z 0 = Z T = 0`, `∂ₜZ = v`, `div v = 0`, `B = (DₐX) v` and
  `∂ₜB + M B + (DₐX)⁻ᵀ ∇q = force` on `[0, T]`, and such that `‖B‖_[n]` is at most
  `C n * D ^ (p + 2 + 2 * s)` times `‖force‖_[n+1]`, for all `s ≥ s₀` and all `n`, with the
  radius `ℓ = (D ^ s)⁻¹`.
* **all** `TorusEuler.exists_endpointPhysicalRecoveredMean_parentBound`: the same bound, with the
  same `p`, `s₀` and `C`, for every label velocity `v` that comes with a record
  `EndpointPhysicalMeanRecovery` of the solve and for `B = (DₐX) v`. The Hessian inequality is
  not a hypothesis here: the record holds the two coercivity bounds that follow from it.
* **family** `TorusEuler.norm_endpointPhysicalRecoveredMean_le_of_power_caps`: the bound with the
  constant `endpointPhysicalMeanWordConstant C H N`, for every record whose inverse budget is at
  most `D ^ p`, when `2 * (p + 9) ≤ s`, the Hölder norms of `DₐX` and of its transpose are at most
  `C N * D / √ℓ`, and the weighted derivatives of `K` and `Ω` satisfy (5.13) with constants `H`.
* **family** `TorusEuler.norm_endpointPhysicalRecoveredMean_le`: the lifting estimate. If `Cap`
  bounds the inverse budget, `Cost` bounds `Cap` times the weighted derivatives of positive order
  of `K` and `Ω`, and `Csrc` bounds the weighted derivatives of the source, then `‖B‖_[N]` is at
  most a combinatorial factor times `‖DₐX‖_[N],1/2 * Cap * Csrc * (1 + 2 ^ N * Cost) ^ N`.
* **definition** `TorusEuler.EndpointPhysicalMeanRecovery.weakenInverseBound`: a record of the
  solve for the bound `D₀` of the inverse deformation is a record for every `D ≥ D₀`.
* **lemma** `TorusEuler.bddAbove_endpointLabelWord_of_smooth_periodic`: for a field that is
  smooth on the closed slab and periodic, the values that enter the two norms above are bounded,
  at every word.

## Relations

The solution and its record come from `TorusEuler.exists_endpointPhysicalForcedMean_withRecovery`
(`Euler.Torus.Endpoint.PhysicalMeanSolve`). The lifting estimate uses
`TorusEuler.endpointPhysicalJetNormRecurrence`,
`TorusEuler.endpointWeightedPhysicalMeanEstimate_sorted`,
`TorusEuler.weighted_endpointIntegratedForce_le` and
`TorusEuler.hierarchyFiniteWordNorm_physicalMeanVelocity_le`
(`Euler.Torus.Endpoint.PhysicalJetEstimates`). The caps of the two inverses come from
`TorusEuler.exists_endpointPhysicalInverseCaps` (`Euler.Torus.Endpoint.PhysicalInverseCaps`), and
the bounds for the coefficients of a parent from
`TorusEuler.exists_parentMeanCoefficientJetBounds` and
`TorusEuler.exists_parentMeanWeightedCoefficientBounds`
(`Euler.Torus.Endpoint.MeanCoefficientBudgets`).

`exists_endpointPhysicalForcedMean_withUniformEstimate` is
`exists_endpointPhysicalRecoveredMean_parentBound` applied to the record of the solve.
`TorusEuler.HierarchyTwistedProfile.exists_solveMean_labelNormBound` in
`Euler.Torus.Hierarchy.PhysicalSolvers` uses `exists_endpointPhysicalRecoveredMean_parentBound`
and `weakenInverseBound` for the mean corrections of the expansion.
`TorusEuler.paper_mean_columns` in
`Euler.Torus.Paper.PhysicalMeanStatements`, the statement of Proposition 5.2, uses
`exists_endpointPhysicalForcedMean_withUniformEstimate`. Four modules of the folder `Terminal/`
reuse the smaller lemmas: `Euler.Torus.Terminal.ScheduledMeanBounds`,
`Euler.Torus.Terminal.MeanParentInverseCaps`, `Euler.Torus.Terminal.MeanHolderJetBridge` and
`Euler.Torus.Terminal.MeanTimeReadout`.

## What stays open

The bound is proved for the solution that the solve constructs, not for an arbitrary solution of
the mean equation. That every smooth solution with the two end conditions is this one is
`TorusEuler.PaperSmoothMeanSolution.mean_eq_of_endpoints` in
`Euler.Torus.Paper.PhysicalMeanStatements`. The bounds `‖Dᵏ U‖ ≤ R n * D ^ k` are a hypothesis;
they follow from the frequency support of the parent
(`TorusEuler.exists_parentVelocityJetBounds`, `Euler.Torus.Induction.ParentVelocityEstimates`).
The deformation bounds and the Hessian inequality are inputs that the induction supplies for
each stage. The exponent `p` and the constants `C n` are not computed, and the exponent of `D`
depends on the exponent `s` of the radius. The estimate loses one derivative of the force.
-/

@[expose] public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "C½" => HalfHolder A Vec3
local notation "K½" => HalfHolder A (Vec3 →L[ℝ] Vec3)
local notation "S" => endpointHalfHolderSolenoidal
local notation "Coefficient" => (Vec3 →L[ℝ] Vec3)
local notation "TimeSlab(" T ")" => Icc (0 : ℝ) T
local notation "LiftSlab(" T ")" => Set.prod (TimeSlab(T)) (univ : Set Vec3)
local notation "Path(" T ")" => Lp Vec3 2 (volume.restrict (Ioc (0 : ℝ) T))
local notation "MixedFixed(" T ")" => freezingFixedSpace (endpointStrongMixedLeray T)

/-- The norm of the divergence-free subspace of the half-Hölder fields, as a normed group. -/
local instance quantitativeMeanSolenoidalNormedGroup : NormedAddCommGroup S := inferInstance
/-- The divergence-free subspace of the half-Hölder fields, as a real normed space. -/
local instance quantitativeMeanSolenoidalNormedSpace : NormedSpace ℝ S := inferInstance

/-- Increasing the inverse deformation bound weakens both coercivity
constants while preserving the recovered fields and all their spatial jets.

A record of the solve with the bound `D₀ > 0` for the inverse deformation is a record with every
bound `D ≥ D₀`, for the same `L ≥ 0`: the curve, the jets and the word families are the same, and
the constants `(D ^ 2)⁻¹` and `1 / (2 * D ^ 2 * (1 + L) ^ 2)` of the two coercivity bounds only
decrease. The expansion solves with the bound of the parent's own coefficients and then states
its estimate with the common size `D` of the step; this definition makes the passage. -/
def EndpointPhysicalMeanRecovery.weakenInverseBound {T D₀ D L : ℝ}
    {hT : 0 < T} {F M : ℝ × A → Coefficient} {force v : Velocity}
    (rec : EndpointPhysicalMeanRecovery hT D₀ L F M force v)
    (hD₀ : 0 < D₀) (hD : D₀ ≤ D) (hL : 0 ≤ L) :
    EndpointPhysicalMeanRecovery hT D L F M force v := by
  have hp : 0 < D := hD₀.trans_le hD
  have hsq : D₀ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hD₀.le hD 2
  refine ⟨rec.curve, rec.jets, rec.lift_eq, rec.words, rec.projected_integrated, ?_, ?_⟩
  · intro t ht a z
    have hi : (D ^ 2)⁻¹ ≤ (D₀ ^ 2)⁻¹ :=
      (inv_le_inv₀ (pow_pos hp 2) (pow_pos hD₀ 2)).mpr hsq
    exact (mul_le_mul_of_nonneg_right hi (sq_nonneg ‖z‖)).trans
      (rec.kinetic_coercive t ht a z)
  · intro a w hw
    have hb : 2 * D₀ ^ 2 * (1 + L) ^ 2 ≤ 2 * D ^ 2 * (1 + L) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_two) (sq_nonneg _)
    have hi : 1 / (2 * D ^ 2 * (1 + L) ^ 2) ≤ 1 / (2 * D₀ ^ 2 * (1 + L) ^ 2) := by
      rw [one_div, one_div]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hb
    exact (mul_le_mul_of_nonneg_right hi (sq_nonneg ‖w‖)).trans (rec.mixed_coercive a w hw)

/-- Each actual source word is the negative primitive of the corresponding
word of the adjoint-deformation force. -/
theorem exists_endpointPhysicalPulledForceWords {T D L : ℝ} (hT : 0 < T)
    (F M : ℝ × A → Coefficient) (force v : Velocity)
    (rec : EndpointPhysicalMeanRecovery hT D L F M force v)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => F (z.1, toUnitTorus z.2)) LiftSlab(T))
    (hforce : ContDiffOn ℝ ∞ (Function.uncurry force) LiftSlab(T))
    (hper : ∀ t ∈ TimeSlab(T), SpatiallyPeriodic (force t)) :
    ∃ pull : List (Fin 3) → ℝ → C½,
      (∀ q, ContinuousOn (pull q) TimeSlab(T)) ∧
      (∀ q, EqOn (rec.jets.source.curve q) (fun t => -endpointPrimitive (pull q) t) TimeSlab(T)) ∧
      ∀ q t, t ∈ TimeSlab(T) → ∀ x,
        HalfHolder.eval (toUnitTorus x) (pull q t) =
          spatialDerivativeWord q (fun y => (F (t, toUnitTorus y)).adjoint (force t y)) x := by
  let f (z : ℝ × Vec3) := (F (z.1, toUnitTorus z.2)).adjoint (force z.1 z.2)
  let Adj : Coefficient ≃ₗᵢ[ℝ] Coefficient := ContinuousLinearMap.adjoint
  have hAdj : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => (F (z.1, toUnitTorus z.2)).adjoint) LiftSlab(T) :=
    Adj.contDiff.comp_contDiffOn hF
  have hf : ContDiffOn ℝ ∞ f LiftSlab(T) := hAdj.clm_apply hforce
  have hfp (t : ℝ) (ht : t ∈ TimeSlab(T)) : SpatiallyPeriodic (fun x => f (t, x)) := by
    intro n x
    dsimp only [f]
    rw [(toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩, hper t ht n x]
  obtain ⟨P⟩ := exists_endpointSlabHalfHolderJets hT coordinateDirection f hf hfp
  let src := rec.jets.source.curve
  have hZero : EqOn (src []) (fun t => -endpointPrimitive (P.curve []) t) TimeSlab(T) :=
    endpointSourceCurve_eq_negPrimitive_of_lift (src []) (P.curve []) (fun t x => f (t, x))
      (P.smooth []).continuousOn (fun t ht x => P.eval_lift [] t ht x)
      (fun t ht x => rec.jets.source.eval_lift [] t ht x)
  refine ⟨P.curve, (fun q => (P.smooth q).continuousOn), ?_, ?_⟩
  · intro q
    exact endpointSourceWords_eq_negPrimitive hT src P.curve coordinateDirection q.length
      (fun r _ => (rec.jets.source.smooth r).differentiableOn (by simp))
      (fun r _ => (P.smooth r).continuousOn)
      (fun i r _ => rec.jets.source.spatialDerivative i r)
      (fun i r _ => P.spatialDerivative i r) hZero q le_rfl
  · intro q t ht x
    exact (P.eval_lift q t ht x).trans (endpointSlabSpatialWord_eq_spatialDerivativeWord hT hf q t ht x)

set_option maxHeartbeats 3200000 in
/-- A common recovery cap and the weighted coefficient and source bounds
control the actual physical mean selected by the recovered jet family.

Let `v` be a smooth label velocity with a record of the solve, let `B = F v` with a smooth
deformation `F` whose weighted Hölder values of order at most `N` are bounded, and let `ℓ ≥ 0`
weight the label derivatives. Assume that the kinetic coefficient `K(t)` is
Lipschitz in the label, coercive and bounded, that the map `z ↦ ℙ(K(t) z)` on divergence-free
Hölder fields and the compression of the path operator `K - JΩ` have inverses of norms at most
`As` and `Am`, and that `Cap` bounds the inverse budget built from them. If `Cap` times the
weighted norm of each derivative of `K` and `Ω` of order between `1` and `N` is at most `Cost`,
and the weighted norm of each derivative of the source of order at most `N` is at most `Csrc`,
then `‖B‖_[N] ≤ k * 2 ^ N * (2 * ‖F‖_[N],1/2 * (k * (Cap * Csrc * (1 + 2 ^ N * Cost) ^ N)))`,
where `k` is the number of sorted derivative words of length at most `N`. This is the lifting
estimate of Lemma D.3 of the paper for the mean equation, followed by the product with `F`; the
next theorem feeds it with powers of `D`. The proof applies the recurrence
`endpointPhysicalJetNormRecurrence` to the word family of the record, sums it over the sorted
words by `endpointWeightedPhysicalMeanEstimate_sorted`, and multiplies by `F`. -/
theorem norm_endpointPhysicalRecoveredMean_le {T D L ℓ μ LK CK As Am Cap Cost Csrc : ℝ}
    (hT : 0 < T) (hℓ : 0 ≤ ℓ) (N : ℕ) (F M : ℝ × A → Coefficient)
    (force v B : Velocity) (rec : EndpointPhysicalMeanRecovery hT D L F M force v)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => F (z.1, toUnitTorus z.2)) LiftSlab(T))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) LiftSlab(T))
    (hB : ∀ t ∈ TimeSlab(T), ∀ x, B t x = F (t, toUnitTorus x) (v t x))
    (hFbdd : ∀ q ∈ hierarchyAdmissibleWords (Fin 3) N,
      BddAbove (hierarchyJetValues True (hierarchyLabelDirection ℓ) q
        (fun (t : TimeSlab(T)) x => F (t.val, toUnitTorus x))))
    (hμ : 0 < μ) (hLK : 0 ≤ LK)
    (hLip : ∀ t ∈ TimeSlab(T), ∀ a b,
      ‖HalfHolder.eval a (rec.jets.kinetic.curve [] t) -
        HalfHolder.eval b (rec.jets.kinetic.curve [] t)‖ ≤ LK * dist a b)
    (hPos : ∀ t ∈ TimeSlab(T), ∀ a z,
      μ * ‖z‖ ^ 2 ≤ ⟪HalfHolder.eval a (rec.jets.kinetic.curve [] t) z, z⟫_ℝ)
    (hSup : ∀ t ∈ TimeSlab(T), ‖(rec.jets.kinetic.curve [] t).val.1‖ ≤ CK)
    (eS : ℝ → S ≃L[ℝ] S)
    (heS : ∀ t ∈ TimeSlab(T), ∀ z : S,
      eS t z = endpointStrongSpatialProjection ((rec.jets.kinetic.curve [] t).coefficientMul z.val))
    (hAs : ∀ t ∈ TimeSlab(T), ‖((eS t).symm : S →L[ℝ] S)‖ ≤ As)
    (eM : MixedFixed(T) ≃L[ℝ] MixedFixed(T))
    (heM : (eM : MixedFixed(T) →L[ℝ] MixedFixed(T)) = freezingCompression (endpointStrongMixedLeray T)
      (endpointMixedPathCoefficient hT.le (rec.jets.kineticMixed []) (rec.jets.vorticityMixed [])).coefficientMul
        (endpointStrongMixedLeray_idempotent hT))
    (hAm : ‖(eM.symm : MixedFixed(T) →L[ℝ] MixedFixed(T))‖ ≤ Am)
    (hCap : endpointPhysicalInverseBudget hT.le (rec.jets.kineticMixed []) (rec.jets.vorticityMixed []) As Am ≤ Cap)
    (hCost : 0 ≤ Cost) (hCsrc : 0 ≤ Csrc)
    (hCoefficient : ∀ q ∈ hierarchyAdmissibleWords (Fin 3) N, 1 ≤ q.length →
      Cap * (ℓ ^ q.length *
        endpointPhysicalCoefficientWordNorm T rec.jets.kinetic.curve rec.jets.vorticity.curve q) ≤ Cost)
    (hSource : ∀ q ∈ hierarchyAdmissibleWords (Fin 3) N,
      ℓ ^ q.length * endpointClosedTimeNorm T (rec.jets.source.curve q) ≤ Csrc) :
    let k : ℝ := (hierarchyAdmissibleWords (Fin 3) N).card
    let Fval := fun (t : TimeSlab(T)) x => F (t.val, toUnitTorus x)
    hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ) N (fun t : TimeSlab(T) => B t) ≤
      k * (2 : ℝ) ^ N * (2 * hierarchyFiniteWordNorm True (hierarchyLabelDirection ℓ) N Fval *
        (k * (Cap * Csrc * (1 + (2 : ℝ) ^ N * Cost) ^ N))) := by
  obtain ⟨w⟩ := rec.words N
  let K := rec.jets.kinetic.curve
  let Ω := rec.jets.vorticity.curve
  let src := rec.jets.source.curve
  let g := w.curve
  have hK (q : List (Fin 3)) : ContinuousOn (K q) TimeSlab(T) := (rec.jets.kinetic.smooth q).continuousOn
  have hΩ (q : List (Fin 3)) : ContinuousOn (Ω q) TimeSlab(T) := (rec.jets.vorticity.smooth q).continuousOn
  have hs (q : List (Fin 3)) : ContinuousOn (src q) TimeSlab(T) := (rec.jets.source.smooth q).continuousOn
  have hg (q : List (Fin 3)) (hq : q.length ≤ N) : ContinuousOn (g q) TimeSlab(T) :=
    (w.smooth q hq).continuousOn
  have hAs₀ : 0 ≤ As := (norm_nonneg ((eS 0).symm : S →L[ℝ] S)).trans (hAs 0 ⟨le_rfl, hT.le⟩)
  have hAm₀ : 0 ≤ Am := (norm_nonneg (eM.symm : MixedFixed(T) →L[ℝ] MixedFixed(T))).trans hAm
  have hCap₀ := (endpointPhysicalInverseBudget_nonneg hT.le (rec.jets.kineticMixed [])
    (rec.jets.vorticityMixed []) hAs₀ hAm₀).trans hCap
  -- the recurrence: each derivative of `v` is at most the inverse budget times its own source
  have hRec := endpointPhysicalJetNormRecurrence hT rec.jets.kineticMixed rec.jets.vorticityMixed w.mixed
    rec.jets.sourceMixed K Ω src g (fun q _ => hK q) (fun q _ => hΩ q) (fun q _ => hs q) hg
    (fun q _ => ae_of_all _ (rec.jets.source_action q)) w.represents
    (fun q _ => ae_of_all _ (rec.jets.kinetic_action q))
    (fun q _ => ae_of_all _ (rec.jets.vorticity_action q))
    w.fixed w.projected_equation hμ hLK hLip hPos hSup eS heS hAs eM heM hAm
  -- the same recurrence with the cap in the place of the budget
  have hRecCap (q : List (Fin 3)) (hq : q.length ≤ N) : endpointClosedTimeNorm T (g q) ≤ Cap *
      (endpointClosedTimeNorm T (src q) + ((endpointMixedCorrectionPairs q).map fun p =>
        endpointPhysicalCoefficientWordNorm T K Ω p.1 * endpointClosedTimeNorm T (g p.2)).sum) := by
    apply (hRec q hq).trans
    apply mul_le_mul_of_nonneg_right hCap
    apply add_nonneg (endpointClosedTimeNorm_nonneg hT.le _)
    apply List.sum_nonneg
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    have hCoeff : 0 ≤ endpointPhysicalCoefficientWordNorm T K Ω p.1 := by
      unfold endpointPhysicalCoefficientWordNorm
      exact mul_nonneg zero_le_two (add_nonneg (endpointClosedTimeNorm_nonneg hT.le _)
        (mul_nonneg hT.le (endpointClosedTimeNorm_nonneg hT.le _)))
    exact mul_nonneg hCoeff (endpointClosedTimeNorm_nonneg hT.le _)
  have h0 (q : List (Fin 3)) (hq : q.length ≤ N) (hord : q.Pairwise (· ≤ ·)) :
      q ∈ hierarchyAdmissibleWords (Fin 3) N := mem_hierarchyAdmissibleWords.mpr ⟨hq, hord⟩
  -- induction on the order: the weighted bound for every sorted derivative word of `v`
  have hV := endpointWeightedPhysicalMeanEstimate_sorted hT.le hℓ hCap₀ hCsrc hCost K Ω src g
    (fun q hq hs => hSource q (h0 q hq hs))
    (fun q hpos hq hs => hCoefficient q (h0 q hq hs) hpos)
    (fun q hq _ => hRecCap q hq)
  have hcSlice (t : ℝ) (ht : t ∈ TimeSlab(T)) :
      ContDiff ℝ ∞ (fun x => F (t, toUnitTorus x)) := ContDiffOn.contDiff_prodMk_right hF ht
  have hvSlice (t : ℝ) (ht : t ∈ TimeSlab(T)) : ContDiff ℝ ∞ (v t) :=
    ContDiffOn.contDiff_prodMk_right hv ht
  -- the curves of the record are the label derivatives of `v` on the lift
  have hEval (q : List (Fin 3)) (hq : q.length ≤ N) (t : ℝ) (ht : t ∈ TimeSlab(T)) (x : Vec3) :
      HalfHolder.eval (toUnitTorus x) (g q t).val = spatialDerivativeWord q (v t) x := by
    apply eval_lift_recoveredSpatialWord (hvSlice t ht) (fun r => (g r t).val) ?_ ?_ q hq x
    · intro y
      change HalfHolder.eval (toUnitTorus y) (w.curve [] t).val = v t y
      calc
        _ = HalfHolder.eval (toUnitTorus y) (rec.curve t).val :=
          congrArg (fun u : S => HalfHolder.eval (toUnitTorus y) u.val) (w.base_eq ht)
        _ = v t y := congrArg (fun f : Velocity => f t y) rec.lift_eq.symm
    · intro i r hr
      exact w.spatial_derivative r hr i t ht
  have hWord (q : List (Fin 3)) (hq : q ∈ hierarchyAdmissibleWords (Fin 3) N) :
      ℓ ^ q.length * endpointClosedTimeNorm T (g q) ≤
        Cap * Csrc * (1 + (2 : ℝ) ^ N * Cost) ^ N := by
    obtain ⟨hqn, hqs⟩ := mem_hierarchyAdmissibleWords.mp hq
    have hBase : 1 ≤ 1 + (2 : ℝ) ^ N * Cost :=
      le_add_of_nonneg_right (mul_nonneg (pow_nonneg zero_le_two N) hCost)
    exact (hV q hqn hqs).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hBase hqn) (mul_nonneg hCap₀ hCsrc))
  have hBEq : (fun t : TimeSlab(T) => B t) = fun (t : TimeSlab(T)) x => F (t.val, toUnitTorus x) (v t x) :=
    funext fun t => funext (hB t t.property)
  rw [hBEq]
  -- the product with the deformation `F` turns the bound for `v` into the bound for `B = F v`
  exact hierarchyFiniteWordNorm_physicalMeanVelocity_le hT.le hℓ N
    (fun t x => F (t, toUnitTorus x)) v g hcSlice hvSlice hFbdd hg hEval hWord

/-- The two coefficient costs and the source cost in the finite mean estimate
fit one fixed polynomial power of the deformation scale. -/
theorem meanScalarBudget_le_power {D Ainv C K Fnorm Bnorm : ℝ} {a b s : ℕ}
    (hD : 1 ≤ D) (hA : 0 ≤ Ainv) (hK : 0 ≤ K) (hF : 0 ≤ Fnorm)
    (hAinv : Ainv ≤ C * D ^ a)
    (hBudget : Bnorm ≤ K * Ainv * (D ^ b / Real.sqrt ((D ^ s)⁻¹)) ^ 2 *
      (Fnorm / Real.sqrt ((D ^ s)⁻¹))) :
    Bnorm ≤ (K * C) * D ^ (a + 2 * b + 2 * s) * Fnorm := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hDs : 1 ≤ D ^ s := one_le_pow₀ hD
  have hCoefficient : (D ^ b / Real.sqrt ((D ^ s)⁻¹)) ^ 2 = (D ^ b) ^ 2 * D ^ s := by
    rw [div_pow, Real.sq_sqrt (inv_nonneg.mpr (pow_nonneg hD₀ _)), div_inv_eq_mul]
  have hSource : Fnorm / Real.sqrt ((D ^ s)⁻¹) ≤ Fnorm * D ^ s := by
    rw [div_eq_mul_inv, Real.sqrt_inv, inv_inv]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hDs)) hF
  have hCoef₀ : 0 ≤ (D ^ b) ^ 2 * D ^ s := mul_nonneg (sq_nonneg _) (pow_nonneg hD₀ _)
  calc
    _ ≤ _ := hBudget
    _ = K * Ainv * ((D ^ b) ^ 2 * D ^ s) * (Fnorm / Real.sqrt ((D ^ s)⁻¹)) := by
      rw [hCoefficient]
    _ ≤ K * Ainv * ((D ^ b) ^ 2 * D ^ s) * (Fnorm * D ^ s) :=
      mul_le_mul_of_nonneg_left hSource (mul_nonneg (mul_nonneg hK hA) hCoef₀)
    _ ≤ K * (C * D ^ a) * ((D ^ b) ^ 2 * D ^ s) * (Fnorm * D ^ s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hAinv hK) hCoef₀) (mul_nonneg hF (pow_nonneg hD₀ _))
    _ = _ := by
      rw [show a + 2 * b + 2 * s = a + b * 2 + s + s by omega, pow_add, pow_add, pow_add, pow_mul]
      ring

/-- A sufficiently small label radius absorbs the inverse estimate and the
ninth degree coefficient cost. -/
theorem meanScalarRadius_absorbs_inverse {D Ainv : ℝ} {a s : ℕ}
    (hD : 1 ≤ D) (hAinv : Ainv ≤ D ^ a) (hs : 2 * (a + 9) ≤ s) :
    Ainv * D ^ 9 * Real.sqrt ((D ^ s)⁻¹) ≤ 1 := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hDs : 0 < D ^ s := pow_pos (zero_lt_one.trans_le hD) _
  have hPower : (D ^ (a + 9)) ^ 2 ≤ D ^ s := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hD (by omega)
  suffices hz : D ^ (a + 9) * Real.sqrt ((D ^ s)⁻¹) ≤ 1 by
    rw [pow_add] at hz
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAinv (pow_nonneg hD₀ _))
      (Real.sqrt_nonneg _)).trans hz
  apply (sq_le_sq₀ (mul_nonneg (pow_nonneg hD₀ _) (Real.sqrt_nonneg _)) zero_le_one).1
  rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hDs.le), one_pow]
  exact (mul_le_mul_of_nonneg_right hPower (inv_nonneg.mpr hDs.le)).trans_eq
    (mul_inv_cancel₀ hDs.ne')

/-- The force jet values are bounded in both the supremum and half-Hölder
measurements at every finite label word.

Let `f` be smooth on `[0, T] × ℝ³`, `T > 0`, and periodic in space at every time of `[0, T]`, and
let `ℓ ≥ 0`. Then for every word `q` of coordinate directions the set of values whose supremum
is the term of `q` in the norm `‖f‖_[n]`, and the larger set for the Hölder norm, are bounded
above. This makes the norms of a force meaningful as real numbers; the mean estimates here and
in `Euler.Torus.Hierarchy.PhysicalSolvers` use it. The proof bounds the derivatives of orders
`|q|` and `|q| + 1` on the compact slab modulo the lattice. -/
theorem bddAbove_endpointLabelWord_of_smooth_periodic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T ℓ : ℝ}
    (hT : 0 < T) (hℓ : 0 ≤ ℓ) {f : ℝ → Vec3 → E} (hf : ContDiffOn ℝ ∞ (Function.uncurry f)
      (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (f t))
    (q : List (Fin 3)) :
    let u := fun (t : Icc (0 : ℝ) T) => f t
    BddAbove (hierarchyJetValues False (hierarchyLabelDirection ℓ) q u) ∧
      BddAbove (hierarchyJetValues True (hierarchyLabelDirection ℓ) q u) := by
  intro u
  obtain ⟨C, hC⟩ := exists_bound_spatial_jet_of_contDiffOn_periodic hT hf hper q.length
  obtain ⟨I, hI⟩ := exists_bound_spatial_jet_of_contDiffOn_periodic hT hf hper (q.length+1)
  have htime : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hC₀ := (norm_nonneg _).trans (hC 0 htime 0)
  have hI₀ := (norm_nonneg _).trans (hI 0 htime 0)
  have hslice (t : Icc (0 : ℝ) T) : ContDiff ℝ ∞ (u t) :=
    hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨t.property, mem_univ x⟩)
  have hB := (hierarchyJetValues_true_label_bddAbove_csSup_le_of_iteratedFDeriv hℓ hC₀ hI₀
    hslice q (fun t => hC t t.property) (fun t => hI t t.property)).1
  refine ⟨hB.mono ?_, hB⟩
  intro r hr
  rcases hr with h | h | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact h.elim

/-- The order-dependent factor in the physical mean estimate. Its scalar
arguments depend only on the uniform parent coefficient budgets. -/
def endpointPhysicalMeanWordConstant (C H : ℕ → ℝ) (N : ℕ) : ℝ :=
  let k : ℝ := (hierarchyAdmissibleWords (Fin 3) N).card
  let j := k * (2 : ℝ) ^ N
  let R := (1 + (2 : ℝ) ^ N * (2 * ∑ r ∈ Finset.range (N + 1), H r)) ^ N
  j * (2 * C N) * (k * R) * (Real.sqrt 2 * j * (8 * C N))

/-- The order-dependent factor of the mean estimate is nonnegative when the two tables of
constants `C` and `H` are. -/
theorem endpointPhysicalMeanWordConstant_nonneg (C H : ℕ → ℝ)
    (hC : ∀ n, 0 ≤ C n) (hH : ∀ n, 0 ≤ H n) (N : ℕ) :
    0 ≤ endpointPhysicalMeanWordConstant C H N := by
  unfold endpointPhysicalMeanWordConstant
  have hsum : 0 ≤ ∑ r ∈ Finset.range (N + 1), H r := Finset.sum_nonneg (fun r _ => hH r)
  have hCN := hC N
  positivity

private theorem physicalMeanWordScalar_rearrange (j k r c R d f : ℝ) :
    j * (2 * (c * d) * (k * (R * (Real.sqrt 2 * (j * (2 * (c * d) * (4 * f)))) * r))) =
      (j * (2 * c) * (k * r) * (Real.sqrt 2 * j * (8 * c))) * R * d ^ 2 * f := by ring

set_option maxHeartbeats 4000000 in
/-- Absolute powers in the inverse and radius give the finite-order estimate
for the same recovered physical mean. The Hölder source costs one extra
spatial word in the supremum norm.

Let `0 < T ≤ 1`, `D ≥ 1`, `2 * (p + 9) ≤ s` and `ℓ = (D ^ s)⁻¹`. Let `v` be a smooth label
velocity with a record of the solve for a smooth deformation `F` and a smooth periodic force,
and let `B = F v`. Assume the hypotheses of `norm_endpointPhysicalRecoveredMean_le` on the two
inverses, with an inverse budget of at most `D ^ p`. If the weighted Hölder norms of order `N` of
`F` and of its transpose are at most `C N * D / √ℓ`, and each weighted derivative of `K` and `Ω`
of an order `m` between `1` and `N` is at most `H m * D ^ 9 * √ℓ` in the Hölder norm, which is
(5.13) of the paper, then `‖B‖_[N]` is at most
`endpointPhysicalMeanWordConstant C H N * D ^ (p + 2 + 2 * s)` times `‖force‖_[N+1]`.
This is the form of the estimate that needs no knowledge of the parent; the theorem
`exists_endpointPhysicalRecoveredMean_parentBound` supplies its hypotheses. In the proof the radius
absorbs the inverse (`meanScalarRadius_absorbs_inverse`), the source is bounded by the product
of the transpose of `F` and the force, and the factors `1 / √ℓ` become powers of `D`
(`meanScalarBudget_le_power`). -/
theorem norm_endpointPhysicalRecoveredMean_le_of_power_caps {T D L μ LK CK As Am : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hD : 1 ≤ D) (p s N : ℕ) (hs : 2 * (p + 9) ≤ s)
    (C H : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) (hH : ∀ n, 0 ≤ H n)
    (F M : ℝ × A → Coefficient) (force v B : Velocity) (rec : EndpointPhysicalMeanRecovery hT D L F M force v)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => F (z.1, toUnitTorus z.2)) LiftSlab(T))
    (hforce : ContDiffOn ℝ ∞ (Function.uncurry force) LiftSlab(T))
    (hforcePer : ∀ t ∈ TimeSlab(T), SpatiallyPeriodic (force t))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) LiftSlab(T))
    (hB : ∀ t ∈ TimeSlab(T), ∀ x, B t x = F (t, toUnitTorus x) (v t x))
    (hμ : 0 < μ) (hLK : 0 ≤ LK)
    (hLip : ∀ t ∈ TimeSlab(T), ∀ a b,
      ‖HalfHolder.eval a (rec.jets.kinetic.curve [] t) -
        HalfHolder.eval b (rec.jets.kinetic.curve [] t)‖ ≤ LK * dist a b)
    (hPos : ∀ t ∈ TimeSlab(T), ∀ a z,
      μ * ‖z‖ ^ 2 ≤ ⟪HalfHolder.eval a (rec.jets.kinetic.curve [] t) z, z⟫_ℝ)
    (hSup : ∀ t ∈ TimeSlab(T), ‖(rec.jets.kinetic.curve [] t).val.1‖ ≤ CK)
    (eS : ℝ → S ≃L[ℝ] S)
    (heS : ∀ t ∈ TimeSlab(T), ∀ z : S,
      eS t z = endpointStrongSpatialProjection ((rec.jets.kinetic.curve [] t).coefficientMul z.val))
    (hAs : ∀ t ∈ TimeSlab(T), ‖((eS t).symm : S →L[ℝ] S)‖ ≤ As)
    (eM : MixedFixed(T) ≃L[ℝ] MixedFixed(T))
    (heM : (eM : MixedFixed(T) →L[ℝ] MixedFixed(T)) = freezingCompression (endpointStrongMixedLeray T)
      (endpointMixedPathCoefficient hT.le (rec.jets.kineticMixed []) (rec.jets.vorticityMixed [])).coefficientMul
        (endpointStrongMixedLeray_idempotent hT))
    (hAm : ‖(eM.symm : MixedFixed(T) →L[ℝ] MixedFixed(T))‖ ≤ Am)
    (hCap : endpointPhysicalInverseBudget hT.le (rec.jets.kineticMixed []) (rec.jets.vorticityMixed []) As Am ≤ D ^ p) :
    let ℓ := (D ^ s)⁻¹
    let dir := hierarchyLabelDirection ℓ
    let Fv := fun (t : TimeSlab(T)) x => F (t.val, toUnitTorus x)
    let Fad := fun (t : TimeSlab(T)) x => (Fv t x).adjoint
    (∀ q ∈ hierarchyAdmissibleWords (Fin 3) N,
      BddAbove (hierarchyJetValues True dir q Fv) ∧ BddAbove (hierarchyJetValues True dir q Fad)) →
    hierarchyFiniteWordNorm True dir N Fv ≤ C N * D / Real.sqrt ℓ →
    hierarchyFiniteWordNorm True dir N Fad ≤ C N * D / Real.sqrt ℓ →
    (∀ q ∈ hierarchyAdmissibleWords (Fin 3) N, 1 ≤ q.length →
      ℓ ^ q.length * (endpointClosedTimeNorm T (rec.jets.kinetic.curve q) +
        endpointClosedTimeNorm T (rec.jets.vorticity.curve q)) ≤ H q.length * D ^ 9 * Real.sqrt ℓ) →
    hierarchyFiniteWordNorm False dir N (fun t : TimeSlab(T) => B t) ≤
      endpointPhysicalMeanWordConstant C H N * D ^ (p + 2 + 2 * s) *
        hierarchyFiniteWordNorm False dir (N + 1) (fun t : TimeSlab(T) => force t) := by
  intro ℓ dir Fv Fad hCoB hFv hFad hCoefficient
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hℓ : 0 < ℓ := inv_pos.mpr (pow_pos hDpos _)
  have hℓ₁ : ℓ ≤ 1 := (inv_le_one₀ (pow_pos hDpos _)).mpr (one_le_pow₀ hD)
  let W : ℝ := (hierarchyAdmissibleWords (Fin 3) N).card
  let J := W * (2 : ℝ) ^ N
  let Ainv := D ^ p
  let Z := ∑ r ∈ Finset.range (N + 1), H r
  let R := (1 + (2 : ℝ) ^ N * (2 * Z)) ^ N
  let fN := hierarchyFiniteWordNorm False dir (N + 1) (fun t : TimeSlab(T) => force t)
  let d := D / Real.sqrt ℓ
  let f := fN / Real.sqrt ℓ
  let csrc := Real.sqrt 2 * (J * (2 * (C N * d) * (4 * f)))
  have hW : 0 ≤ W := Nat.cast_nonneg _
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hA : 0 ≤ Ainv := pow_nonneg hDpos.le _
  have hZ : 0 ≤ Z := Finset.sum_nonneg (fun q _ => hH q)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hd : 0 ≤ d := div_nonneg hDpos.le (Real.sqrt_nonneg _)
  have hc : 0 ≤ C N := hC N
  have hbForce (q : List (Fin 3)) := bddAbove_endpointLabelWord_of_smooth_periodic hT hℓ.le hforce hforcePer q
  have hf₀ : 0 ≤ fN := Finset.sum_nonneg (fun q _ => le_csSup (hbForce q).1 (Or.inl rfl))
  have hfn : 0 ≤ f := div_nonneg hf₀ (Real.sqrt_nonneg _)
  have hcs : 0 ≤ csrc := by dsimp only [csrc]; positivity
  -- the Hölder norm of the force of order `N` costs one more derivative and a factor `1 / √ℓ`
  have hForceN : hierarchyFiniteWordNorm True dir N (fun t : TimeSlab(T) => force t) ≤ 4 * f := by
    have h := hierarchyFiniteWordNorm_holder_le (f := fun t : TimeSlab(T) => force t) ℓ hℓ hℓ₁ N
      (fun (t : TimeSlab(T)) => ContDiffOn.contDiff_prodMk_right hforce t.property)
      (fun q _ => (hbForce q).1)
    simpa only [f, fN, dir, mul_div_assoc] using h
  have hForceN₀ : 0 ≤ hierarchyFiniteWordNorm True dir N (fun t : TimeSlab(T) => force t) :=
    Finset.sum_nonneg (fun q _ => le_csSup (hbForce q).2 (Or.inl rfl))
  -- each derivative of the source is minus the time primitive of the pulled-back force
  obtain ⟨pull, hPull, hPullEq, hLift⟩ := exists_endpointPhysicalPulledForceWords hT F M force v rec hF hforce hforcePer
  let Adj : Coefficient ≃ₗᵢ[ℝ] Coefficient := ContinuousLinearMap.adjoint
  have hAdj (t : ℝ) (ht : t ∈ TimeSlab(T)) :
      ContDiff ℝ ∞ (fun x => (F (t, toUnitTorus x)).adjoint) :=
    Adj.contDiff.comp (ContDiffOn.contDiff_prodMk_right hF ht)
  have hFad' : hierarchyFiniteWordNorm True dir N Fad ≤ C N * d := by
    simpa only [d, mul_div_assoc] using hFad
  -- the weighted bound for the source: the transpose of the deformation times the force
  have hSource (q : List (Fin 3)) (hq : q ∈ hierarchyAdmissibleWords (Fin 3) N) :
      ℓ ^ q.length * endpointClosedTimeNorm T (rec.jets.source.curve q) ≤ csrc := by
    have hz := weighted_endpointIntegratedForce_le hT hℓ N
      (fun t x => (F (t, toUnitTorus x)).adjoint) force rec.jets.source.curve pull hAdj
      (fun t ht => ContDiffOn.contDiff_prodMk_right hforce ht)
      (fun r hr => (hCoB r hr).2) (fun r _ => (hbForce r).2)
      (fun r _ => hPull r) (fun r _ => hPullEq r) (fun r _ => hLift r) q hq
    refine hz.trans ?_
    change T * Real.sqrt 2 * (J * (2 * hierarchyFiniteWordNorm True dir N Fad *
      hierarchyFiniteWordNorm True dir N (fun t : TimeSlab(T) => force t))) ≤ csrc
    have hProd := mul_le_mul (mul_le_mul_of_nonneg_left hFad' zero_le_two) hForceN
      hForceN₀ (by positivity : 0 ≤ 2 * (C N * d))
    calc
      _ ≤ (1 * Real.sqrt 2) * (J * (2 * (C N * d) * (4 * f))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hT₁ (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left hProd hJ)
          (mul_nonneg hJ (mul_nonneg (mul_nonneg zero_le_two
            (Finset.sum_nonneg fun r hr => le_csSup (hCoB r hr).2 (Or.inl rfl))) hForceN₀))
          (by positivity)
      _ = _ := by simp only [one_mul, csrc]
  -- the radius absorbs the inverse cap and the cost `D ^ 9` of a derivative of a coefficient
  have hSmall : Ainv * D ^ 9 * Real.sqrt ℓ ≤ 1 :=
    meanScalarRadius_absorbs_inverse hD (a := p) (s := s) (le_rfl : Ainv ≤ D ^ p) hs
  -- so the Leibniz terms cost a constant that depends only on the order
  have hCof (q : List (Fin 3)) (hq : q ∈ hierarchyAdmissibleWords (Fin 3) N) (hp : 1 ≤ q.length) :
      Ainv * (ℓ ^ q.length *
        endpointPhysicalCoefficientWordNorm T rec.jets.kinetic.curve rec.jets.vorticity.curve q) ≤ 2 * Z := by
    have hN := (mem_hierarchyAdmissibleWords.mp hq).1
    have hHz : H q.length ≤ Z :=
      Finset.single_le_sum (f := H) (fun r _ => hH r) (Finset.mem_range.mpr (by omega))
    exact (endpointPhysicalCoefficientWordNorm_threshold hT.le hT₁ hℓ.le hA (hH q.length)
      rec.jets.kinetic.curve rec.jets.vorticity.curve q (hCoefficient q hq hp) hSmall).trans
        (mul_le_mul_of_nonneg_left hHz zero_le_two)
  -- the lifting estimate with these caps
  have hB0 := norm_endpointPhysicalRecoveredMean_le hT hℓ.le N F M force v B rec hF hv hB
    (fun q hq => (hCoB q hq).1) hμ hLK hLip hPos hSup eS heS hAs eM heM hAm hCap
    (mul_nonneg zero_le_two hZ) hcs hCof hSource
  let FN := hierarchyFiniteWordNorm True dir N Fv
  have hFN : 0 ≤ FN := Finset.sum_nonneg (fun q hq => le_csSup (hCoB q hq).1 (Or.inl rfl))
  have hv' : FN ≤ C N * d := by simpa only [d, mul_div_assoc] using hFv
  -- collect the factors: one inverse cap, two norms of the deformation, and the force
  have hOuter :
      hierarchyFiniteWordNorm False dir N (fun t : TimeSlab(T) => B t) ≤
        endpointPhysicalMeanWordConstant C H N * Ainv * d ^ 2 * f := by
    change hierarchyFiniteWordNorm False dir N (fun t : TimeSlab(T) => B t) ≤ _ at hB0
    calc
      _ ≤ J * (2 * FN * (W * (Ainv * csrc * R))) := hB0
      _ ≤ J * (2 * (C N * d) * (W * (Ainv * csrc * R))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv' zero_le_two)
          (mul_nonneg hW (mul_nonneg (mul_nonneg hA hcs) hR))) hJ
      _ = _ := by
        dsimp only [csrc, endpointPhysicalMeanWordConstant]
        exact physicalMeanWordScalar_rearrange J W R (C N) Ainv d f
  -- the factors `1 / √ℓ` become powers of `D`, since `ℓ = (D ^ s)⁻¹`
  have hFinal := meanScalarBudget_le_power (a := p) (b := 1) (s := s) hD hA
    (endpointPhysicalMeanWordConstant_nonneg C H hC hH N) hf₀
    (C := 1) (by simp only [one_mul]; exact le_rfl : Ainv ≤ 1 * D ^ p)
    (by simpa only [pow_one, d, ℓ, f] using hOuter)
  simpa only [mul_one, Nat.mul_one, fN, dir] using hFinal


set_option maxHeartbeats 1000000 in
/-- For a field `f` that is smooth on the closed slab and for the curves of its label derivatives
in the half-Hölder space: the weight `ℓ ^ |q|` times the supremum over `[0, T]` of the Hölder
norm of the derivative along the word `q` is at most `√2` times the supremum of the weighted
Hölder values of that derivative on the lift, when these values are bounded above. -/
theorem EndpointSlabHalfHolderJets.mul_closedTimeNorm_le_liftCap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T ℓ : ℝ}
    (hT : 0 < T) (hℓ : 0 < ℓ) {f : ℝ × Vec3 → E}
    (jet : EndpointSlabHalfHolderJets T coordinateDirection f)
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ (univ : Set Vec3)))
    (q : List (Fin 3))
    (hB : BddAbove (hierarchyJetValues True (hierarchyLabelDirection ℓ) q
      (fun (t : Icc (0 : ℝ) T) x => f (t, x)))) :
    ℓ ^ q.length * endpointClosedTimeNorm T (jet.curve q) ≤ Real.sqrt 2 *
      sSup (hierarchyJetValues True (hierarchyLabelDirection ℓ) q
        (fun (t : Icc (0 : ℝ) T) x => f (t,x))) := by
  let F (t : ℝ) (x : Vec3) := f (t,x)
  have hs (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (F t) :=
    hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht,mem_univ x⟩)
  have hLift (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) :
      HalfHolder.eval (toUnitTorus x) (jet.curve q t) = spatialDerivativeWord q (F t) x :=
    (jet.eval_lift q t ht x).trans (endpointSlabSpatialWord_eq_spatialDerivativeWord hT hf q t ht x)
  exact mul_endpointClosedTimeNorm_le_of_hierarchyLabelWord (f := F) hT.le hℓ q
    (jet.curve q) hs hB hLift


set_option maxHeartbeats 6500000 in
/-- The actual parent deformation and strain give one radius threshold and one
polynomial power for all recovered physical mean coefficients. The finite-order
constants are uniform over the time slab, the parent and the hierarchy depth.

Let `R` be a table of nonnegative constants. There are exponents `p`, `s₀` and constants
`C n ≥ 0` with the following property. Let `0 < T ≤ 1`, `D ≥ 2` and `0 ≤ L ≤ D`. Let `U` be a
velocity that is smooth on `[0, T] × ℝ³` and periodic, with label flow `X`, such that the
deformation `DₐX` and its inverse have norm at most `D` and `‖Dᵏ U‖ ≤ R n * D ^ k` for
`1 ≤ k ≤ n`. Let `F = DₐX` and `M = (∇U) ∘ X` be given as smooth fields on the torus, let the
force be smooth and periodic, and let `v` be a smooth label velocity with a record of the solve
for the constants `D` and `L`. Then `B = F v` satisfies, for every `s ≥ s₀` and every `n`, with
`ℓ = (D ^ s)⁻¹`: `‖B‖_[n] ≤ C n * D ^ (p + 2 + 2 * s) * ‖force‖_[n+1]`. This is the estimate
(5.12) of Proposition 5.2 of the paper for the solution of the solve, and the form that the
expansion uses for its mean corrections. The proof bounds the coefficients `K` and `Ω` of the
parent at orders zero and one, which gives the two inverses with a budget of at most a constant
times `D ^ (291 * 9)`, absorbs the constant into `D ^ p` (this needs `D ≥ 2`), takes
`s₀ = 2 * (p + 9)`, and applies `norm_endpointPhysicalRecoveredMean_le_of_power_caps` with the
weighted bounds of the parent. -/
theorem exists_endpointPhysicalRecoveredMean_parentBound (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) :
    ∃ (p s₀ : ℕ) (C : ℕ → ℝ), (∀ n, 0 ≤ C n) ∧
      ∀ {T D L : ℝ} {U : Velocity} {X : ℝ → Velocity},
      ∀ (hT : 0 < T), T ≤ 1 → 2 ≤ D → 0 ≤ L → L ≤ D →
      IsLabelFlowOn U X (Icc 0 T) →
      ContDiffOn ℝ ∞ (Function.uncurry U) LiftSlab(T) →
      (∀ t ∈ TimeSlab(T), SpatiallyPeriodic (U t)) →
      (∀ t ∈ TimeSlab(T), ∀ a, ‖fderiv ℝ (X 0 t) a‖ ≤ D) →
      (∀ t ∈ TimeSlab(T), ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D) →
      (∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ t ∈ TimeSlab(T), ∀ x,
        ‖iteratedFDeriv ℝ k (U t) x‖ ≤ R n * D ^ k) →
      ∀ (F M : ℝ × A → Coefficient) (force v B : Velocity),
      ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => F (z.1, toUnitTorus z.2)) LiftSlab(T) →
      ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => M (z.1, toUnitTorus z.2)) LiftSlab(T) →
      (∀ t ∈ TimeSlab(T), ∀ x, F (t, toUnitTorus x) = fderiv ℝ (X 0 t) x) →
      (∀ t ∈ TimeSlab(T), ∀ x, M (t, toUnitTorus x) = fderiv ℝ (U t) (X 0 t x)) →
      ContDiffOn ℝ ∞ (Function.uncurry force) LiftSlab(T) →
      (∀ t ∈ TimeSlab(T), SpatiallyPeriodic (force t)) →
      ContDiffOn ℝ ∞ (Function.uncurry v) LiftSlab(T) →
      (∀ t ∈ TimeSlab(T), ∀ x, B t x = F (t, toUnitTorus x) (v t x)) →
      EndpointPhysicalMeanRecovery hT D L F M force v →
      ∀ s : ℕ, s₀ ≤ s → ∀ n : ℕ,
        let ℓ := (D ^ s)⁻¹
        hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ) n (fun t : TimeSlab(T) => B t) ≤
          C n * D ^ (p + 2 + 2 * s) *
            hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ) (n + 1)
              (fun t : TimeSlab(T) => force t) := by
  -- constants of a parent: plain and weighted bounds for the derivatives of its coefficients
  obtain ⟨J, hJ, hRaw⟩ := exists_parentMeanCoefficientJetBounds R hR
  obtain ⟨C, H, hC, hH, hWeighted⟩ := exists_parentMeanWeightedCoefficientBounds R hR
  let C₀ := 13 + J 0 + J 0 + 4 * J 1 + 4 * J 1
  have hC₀ : 1 ≤ C₀ := by dsimp only [C₀]; linarith only [hJ 0, hJ 1]
  -- the budget of the two inverses is a constant times a power of `D`; absorb the constant
  obtain ⟨CI, _, hInverse⟩ := exists_endpointPhysicalInverseCaps 9 hC₀
  obtain ⟨p, hp⟩ := exists_endpointPower_absorb_prefactor CI (291 * 9)
  let H' (n : ℕ) := Real.sqrt 2 * H n
  have hH' (n : ℕ) : 0 ≤ H' n := mul_nonneg (Real.sqrt_nonneg 2) (hH n)
  refine ⟨p, 2 * (p + 9), endpointPhysicalMeanWordConstant C H',
    endpointPhysicalMeanWordConstant_nonneg C H' hC hH', ?_⟩
  intro T D L U X hT hT₁ hD hL hLD hX hU hUper hF₀ hG₀ hUjets
    F M force v B hF hM hFEq hMEq hforce hforcePer hv hB rec s hs n
  let ℓ := (D ^ s)⁻¹
  let dir := hierarchyLabelDirection ℓ
  have hD₁ : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 2).trans hD
  have hDpos : 0 < D := zero_lt_one.trans_le hD₁
  have hℓ : 0 < ℓ := inv_pos.mpr (pow_pos hDpos _)
  have hScale : ℓ * D ^ 6 ≤ 1 := by
    dsimp only [ℓ]
    rw [inv_mul_eq_div]
    exact (div_le_one (pow_pos hDpos _)).mpr (pow_le_pow_right₀ hD₁ (by omega))
  -- the coefficients `K` and `Ω`: as curves of the record, and as smooth fields on the lift
  let K := rec.jets.kinetic.curve
  let Ω := rec.jets.vorticity.curve
  let k (t : ℝ) (x : Vec3) := kineticForm (F (t, toUnitTorus x))
  let o (t : ℝ) (x : Vec3) := vorticityForm (F (t, toUnitTorus x)) (M (t, toUnitTorus x))
  let Adj : Coefficient ≃ₗᵢ[ℝ] Coefficient := ContinuousLinearMap.adjoint
  have hFa : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => (F (z.1, toUnitTorus z.2)).adjoint) LiftSlab(T) :=
    Adj.contDiff.comp_contDiffOn hF
  have hMa : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => (M (z.1, toUnitTorus z.2)).adjoint) LiftSlab(T) :=
    Adj.contDiff.comp_contDiffOn hM
  have hkC : ContDiffOn ℝ ∞ (Function.uncurry k) LiftSlab(T) := hFa.clm_comp hF
  have hoC : ContDiffOn ℝ ∞ (Function.uncurry o) LiftSlab(T) :=
    hFa.clm_comp ((hMa.sub hM).clm_comp hF)
  have hraw (t : ℝ) (ht : t ∈ TimeSlab(T)) (m : ℕ) (x : Vec3) :
      ‖iteratedFDeriv ℝ m (k t) x‖ ≤ J m * D ^ (5 * m + 2) ∧
        ‖iteratedFDeriv ℝ m (o t) x‖ ≤ J m * D ^ (6 * m + 3) := by
    have h := hRaw hT hT₁ hD₁ hX hU hUper hF₀ hG₀ hUjets t ht
    have hKO := (h.2.2.2.2 m x).2.2
    simpa only [k, o, hFEq t ht, hMEq t ht] using hKO
  have hd₀ : 0 ≤ D := hDpos.le
  -- bounds of orders zero and one on the lift give Hölder norms and Lipschitz constants
  obtain ⟨hKB, hKL⟩ := endpointHalfHolderCaps_of_lift_gradient
    (mul_nonneg (hJ 0) (pow_nonneg hd₀ 2)) (mul_nonneg (hJ 1) (pow_nonneg hd₀ 7)) (K []) k
    (fun t ht x => rec.jets.kinetic.eval_lift [] t ht x)
    (fun t ht => (ContDiffOn.contDiff_prodMk_right hkC ht).differentiable (by simp))
    (fun t ht x => by simpa only [norm_iteratedFDeriv_zero] using (hraw t ht 0 x).1)
    (fun t ht x => by simpa only [norm_iteratedFDeriv_one] using (hraw t ht 1 x).1)
  obtain ⟨hΩB, hΩL⟩ := endpointHalfHolderCaps_of_lift_gradient
    (mul_nonneg (hJ 0) (pow_nonneg hd₀ 3)) (mul_nonneg (hJ 1) (pow_nonneg hd₀ 9)) (Ω []) o
    (fun t ht x => rec.jets.vorticity.eval_lift [] t ht x)
    (fun t ht => (ContDiffOn.contDiff_prodMk_right hoC ht).differentiable (by simp))
    (fun t ht x => by simpa only [norm_iteratedFDeriv_zero] using (hraw t ht 0 x).2)
    (fun t ht x => by simpa only [norm_iteratedFDeriv_one] using (hraw t ht 1 x).2)
  let μ := (D ^ 2)⁻¹
  let μmix := 1 / (2 * D ^ 2 * (1 + L) ^ 2)
  let LK := 2 * (J 1 * D ^ 7)
  let LΩ := 2 * (J 1 * D ^ 9)
  let CK := J 0 * D ^ 2 + LK
  let CΩ := J 0 * D ^ 3 + LΩ
  have hμ : 0 < μ := inv_pos.mpr (pow_pos hDpos 2)
  have hμmix : 0 < μmix := by dsimp only [μmix]; positivity
  have hLK : 0 ≤ LK := mul_nonneg zero_le_two (mul_nonneg (hJ 1) (pow_nonneg hd₀ 7))
  have hLΩ : 0 ≤ LΩ := mul_nonneg zero_le_two (mul_nonneg (hJ 1) (pow_nonneg hd₀ 9))
  have hCK : 0 ≤ CK := add_nonneg (mul_nonneg (hJ 0) (pow_nonneg hd₀ 2)) hLK
  have hCΩ : 0 ≤ CΩ := add_nonneg (mul_nonneg (hJ 0) (pow_nonneg hd₀ 3)) hLΩ
  -- all scalars that enter the two inverses are at most `C₀ * D ^ 9`
  have hCommon : 4 + μ⁻¹ + μmix⁻¹ + CK + CΩ + LK + LΩ ≤ C₀ * D ^ 9 := by
    simpa only [μ, μmix, CK, CΩ, LK, LΩ, C₀, mul_assoc] using
      endpointInverseCommonScale_le_power_nine hD₁ hL hLD (hJ 0) (hJ 0) (hJ 1) (hJ 1)
  -- the inverse at a fixed time and the inverse on paths, with their common budget
  obtain ⟨eS, eM, As, Am, heS, hAs, heM, hAm, hCap⟩ :=
    hInverse (D := D) (μ := μ) (μmix := μmix) (CK := CK) (CΩ := CΩ) (LK := LK) (LΩ := LΩ)
      hT hT₁ hD₁ (rec.jets.kineticMixed []) (rec.jets.vorticityMixed []) (K []) (Ω [])
      (rec.jets.kinetic.smooth []).continuousOn (rec.jets.vorticity.smooth []).continuousOn
      (rec.jets.kinetic_action []) (rec.jets.vorticity_action [])
      hCK hCΩ hLK hLΩ hKB hΩB hKL hΩL hμ hμmix rec.kinetic_coercive rec.mixed_coercive hCommon
  let coframe (t : TimeSlab(T)) (x : Vec3) := F (t.val, toUnitTorus x)
  let adj (t : TimeSlab(T)) (x : Vec3) := (coframe t x).adjoint
  -- weighted Hölder bounds of the parent for the deformation, its transpose, `K` and `Ω`
  have hWeight := hWeighted hT hT₁ hD₁ hℓ hScale hX hU hUper hF₀ hG₀ hUjets
  have hFM : coframe = fun (t : TimeSlab(T)) x => fderiv ℝ (X 0 t.val) x :=
    funext fun t => funext (hFEq t t.property)
  have hAM : adj = fun (t : TimeSlab(T)) x => (fderiv ℝ (X 0 t.val) x).adjoint := by
    funext t x
    exact congrArg (fun Z : Coefficient => Z.adjoint) (hFEq t t.property x)
  have hKM : (fun t : TimeSlab(T) => k t) =
      fun (t : TimeSlab(T)) x => kineticForm (fderiv ℝ (X 0 t.val) x) := by
    funext t x
    dsimp only [k]
    rw [hFEq t t.property]
  have hOM : (fun t : TimeSlab(T) => o t) =
      fun (t : TimeSlab(T)) x => vorticityForm (fderiv ℝ (X 0 t.val) x) (fderiv ℝ (U t.val) (X 0 t.val x)) := by
    funext t x
    dsimp only [o]
    rw [hFEq t t.property, hMEq t t.property]
  have hFbdd (q : List (Fin 3)) :
      BddAbove (hierarchyJetValues True dir q coframe) := by
    rw [hFM]
    exact (hWeight.1 q).1
  have hAbdd (q : List (Fin 3)) :
      BddAbove (hierarchyJetValues True dir q adj) := by
    rw [hAM]
    exact (hWeight.1 q).2.1
  have hFword : hierarchyFiniteWordNorm True dir n coframe ≤ C n * D / Real.sqrt ℓ := by
    rw [hFM]
    exact (hWeight.2.1 n).1
  have hAword : hierarchyFiniteWordNorm True dir n adj ≤ C n * D / Real.sqrt ℓ := by
    rw [hAM]
    exact (hWeight.2.1 n).2
  -- the bound (5.13) for the curves of the record
  have hCoeff (q : List (Fin 3)) (hq : 1 ≤ q.length) :
      ℓ ^ q.length * (endpointClosedTimeNorm T (K q) + endpointClosedTimeNorm T (Ω q)) ≤
        H' q.length * D ^ 9 * Real.sqrt ℓ := by
    have hkB : BddAbove (hierarchyJetValues True dir q (fun t : TimeSlab(T) => k t)) := by
      rw [hKM]
      exact (hWeight.1 q).2.2.1
    have hoB : BddAbove (hierarchyJetValues True dir q (fun t : TimeSlab(T) => o t)) := by
      rw [hOM]
      exact (hWeight.1 q).2.2.2
    have hkW := rec.jets.kinetic.mul_closedTimeNorm_le_liftCap hT hℓ hkC q hkB
    have hoW := rec.jets.vorticity.mul_closedTimeNorm_le_liftCap hT hℓ hoC q hoB
    have hKO : sSup (hierarchyJetValues True dir q (fun t : TimeSlab(T) => k t)) +
        sSup (hierarchyJetValues True dir q (fun t : TimeSlab(T) => o t)) ≤
        H q.length * D ^ 9 * Real.sqrt ℓ := by
      rw [hKM, hOM]
      exact (hWeight.2.2 q) (by omega)
    rw [mul_add]
    calc
      _ ≤ Real.sqrt 2 *
          (sSup (hierarchyJetValues True dir q (fun t : TimeSlab(T) => k t)) +
            sSup (hierarchyJetValues True dir q (fun t : TimeSlab(T) => o t))) := by
        rw [mul_add]
        exact add_le_add hkW hoW
      _ ≤ Real.sqrt 2 * (H q.length * D ^ 9 * Real.sqrt ℓ) :=
        mul_le_mul_of_nonneg_left hKO (Real.sqrt_nonneg _)
      _ = _ := by dsimp only [H']; ac_rfl
  -- conclude by the estimate with power caps
  exact norm_endpointPhysicalRecoveredMean_le_of_power_caps hT hT₁ hD₁ p s n hs C H' hC hH'
    F M force v B rec hF hforce hforcePer hv hB hμ hLK hKL rec.kinetic_coercive
    (fun t ht => (norm_fst_le (K [] t).val).trans (hKB t ht)) eS heS hAs eM heM hAm
    (hCap.trans (hp D hD)) (fun q _ => ⟨hFbdd q, hAbdd q⟩) hFword hAword
    (fun q _ hq => hCoeff q hq)

set_option maxHeartbeats 2500000 in
/-- The forced mean solver returns one smooth physical mean and its normalized
pressure together with the uniform all-orders estimate for that same mean.

Let `R` be a table of nonnegative constants. There are exponents `p`, `s₀` and constants
`C n ≥ 0` with the following property. Let `0 < T ≤ 1`, `D ≥ 2`, `0 ≤ L ≤ D`, and let `U` be a
parent velocity as in `exists_endpointPhysicalRecoveredMean_parentBound`. Let `F = DₐX`, its
inverse `G`, `M = (∇U) ∘ X` and `Mt = ∂ₜM` be given on the torus with `∂ₜF = M F`, `‖G‖ ≤ D`,
`‖M‖ ≤ L` and `⟪H x, x⟫ ≤ ‖x‖²` for `H = -(Mt + M²)`, the hypothesis `H# ≤ Id` of Theorem 4.2
of the paper. Then for every smooth periodic force there are `v`, `Z`, `B` and `q`, smooth on
`[0, T] × ℝ³` and periodic, `q` with mean zero, such that `Z 0 = Z T = 0`, `∂ₜZ = v`,
`div v = 0`, `B = F v` and `∂ₜB + M B + Gᵀ ∇q = force`, and such that for every `s ≥ s₀` and
every `n`, with `ℓ = (D ^ s)⁻¹`: `‖B‖_[n] ≤ C n * D ^ (p + 2 + 2 * s) * ‖force‖_[n+1]`. This is
the existence part of Theorem 4.2 for a smooth force together with the estimate (5.12) of
Proposition 5.2; the statement of Proposition 5.2 in `Euler.Torus.Paper.PhysicalMeanStatements`
is derived from it. The proof takes the solution and its record from
`exists_endpointPhysicalForcedMean_withRecovery` and applies
`exists_endpointPhysicalRecoveredMean_parentBound` to the record. -/
theorem exists_endpointPhysicalForcedMean_withUniformEstimate (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) :
    ∃ (p s₀ : ℕ) (C : ℕ → ℝ), (∀ n, 0 ≤ C n) ∧
      ∀ {T D L : ℝ} {U : Velocity} {X : ℝ → Velocity},
      0 < T → T ≤ 1 → 2 ≤ D → 0 ≤ L → L ≤ D →
      IsLabelFlowOn U X (Icc 0 T) →
      ContDiffOn ℝ ∞ (Function.uncurry U) LiftSlab(T) →
      (∀ t ∈ TimeSlab(T), SpatiallyPeriodic (U t)) →
      (∀ t ∈ TimeSlab(T), ∀ a, ‖fderiv ℝ (X 0 t) a‖ ≤ D) →
      (∀ t ∈ TimeSlab(T), ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D) →
      (∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ t ∈ TimeSlab(T), ∀ x,
        ‖iteratedFDeriv ℝ k (U t) x‖ ≤ R n * D ^ k) →
      ∀ (F G M Mt : ℝ × A → Coefficient) (force : Velocity),
      ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => F (z.1, toUnitTorus z.2)) LiftSlab(T) →
      ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => M (z.1, toUnitTorus z.2)) LiftSlab(T) →
      (∀ t ∈ TimeSlab(T), ∀ x, F (t, toUnitTorus x) = fderiv ℝ (X 0 t) x) →
      (∀ t ∈ TimeSlab(T), ∀ x, M (t, toUnitTorus x) = fderiv ℝ (U t) (X 0 t x)) →
      ContDiffOn ℝ ∞ (Function.uncurry force) LiftSlab(T) →
      (∀ t ∈ TimeSlab(T), SpatiallyPeriodic (force t)) →
      (∀ (a : A) t, t ∈ TimeSlab(T) →
        HasDerivWithinAt (fun r => F (r, a)) ((M (t, a)).comp (F (t, a))) TimeSlab(T) t) →
      (∀ (a : A) t, t ∈ TimeSlab(T) →
        HasDerivWithinAt (fun r => M (r, a)) (Mt (t, a)) TimeSlab(T) t) →
      (∀ a, ContinuousOn (fun r => Mt (r, a)) TimeSlab(T)) →
      (∀ (a : A) t, t ∈ TimeSlab(T) → (G (t, a)).comp (F (t, a)) = ContinuousLinearMap.id ℝ Vec3) →
      (∀ (a : A) t, t ∈ TimeSlab(T) → (F (t, a)).comp (G (t, a)) = ContinuousLinearMap.id ℝ Vec3) →
      (∀ (a : A) t, t ∈ TimeSlab(T) → ‖G (t, a)‖ ≤ D) →
      (∀ (a : A) t, t ∈ TimeSlab(T) → ‖M (t, a)‖ ≤ L) →
      (∀ (a : A) t, t ∈ TimeSlab(T) → ∀ x : Vec3,
        ⟪endpointHessian (M (t, a)) (Mt (t, a)) x, x⟫_ℝ ≤ ‖x‖ ^ 2) →
      ∃ (v Z B : Velocity) (q : Pressure),
      ContDiffOn ℝ ∞ (Function.uncurry v) LiftSlab(T) ∧
      ContDiffOn ℝ ∞ (Function.uncurry Z) LiftSlab(T) ∧
      ContDiffOn ℝ ∞ (Function.uncurry B) LiftSlab(T) ∧
      ContDiffOn ℝ ∞ (Function.uncurry q) LiftSlab(T) ∧
      (∀ t ∈ TimeSlab(T), SpatiallyPeriodic (v t) ∧ SpatiallyPeriodic (Z t) ∧
        SpatiallyPeriodic (B t) ∧ SpatiallyPeriodic (q t) ∧ (∫ x in centeredCell, q t x) = 0) ∧
      Z 0 = 0 ∧ Z T = 0 ∧
      (∀ t ∈ TimeSlab(T), ∀ x, B t x = F (t, toUnitTorus x) (v t x) ∧
        HasDerivWithinAt (fun r => Z r x) (v t x) TimeSlab(T) t ∧
        divergence (v t) x = 0 ∧
        derivWithin (fun r => B r x) TimeSlab(T) t + M (t, toUnitTorus x) (B t x) +
          (G (t, toUnitTorus x)).adjoint (gradient (q t) x) = force t x) ∧
      (∀ s : ℕ, s₀ ≤ s → ∀ n : ℕ,
        let ℓ := (D ^ s)⁻¹
        hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ) n (fun t : TimeSlab(T) => B t) ≤
          C n * D ^ (p + 2 + 2 * s) *
            hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ) (n + 1)
              (fun t : TimeSlab(T) => force t)) := by
  obtain ⟨p, s₀, C, hC, hEstimate⟩ := exists_endpointPhysicalRecoveredMean_parentBound R hR
  refine ⟨p, s₀, C, hC, ?_⟩
  intro T D L U X hT hT₁ hD hL hLD hX hU hUper hF₀ hG₀ hUjets F G M Mt force hFc hMc hFEq hMEq
    hforce hforcePer hF hM hMt hGF hFG hGbound hMbound hupper
  have hD₁ : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 2).trans hD
  obtain ⟨v, Z, B, q, hv, hZ, hB, hq, hPerMean, hStart, hFinish, hMom, ⟨rec⟩⟩ :=
    exists_endpointPhysicalForcedMean_withRecovery hT hT₁ hD₁ hL F G M Mt force hFc hMc hforce
      hforcePer hF hM hMt hGF hFG hGbound hMbound hupper
  exact ⟨v, Z, B, q, hv, hZ, hB, hq, hPerMean, hStart, hFinish, hMom,
    hEstimate hT hT₁ hD hL hLD hX hU hUper hF₀ hG₀ hUjets
      F M force v B hFc hMc hFEq hMEq hforce hforcePer hv (fun t ht x => (hMom t ht x).1) rec⟩

end

end TorusEuler
