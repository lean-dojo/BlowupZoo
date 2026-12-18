/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Statement
public import NavierStokes.Unforced.FreqTr.Basic
import PDE.Analysis.MeasureTheory.LpNorm
public import PDE.Analysis.Complex.Definitions

/-!
# The spaces and the operators of the fixed point argument around an approximate profile

The fixed point argument of a certificate works with functions of period one in time: right sides in
`HH` (divergence free fields in `L²`) and perturbations in `XX` (`∇u` and `Δu` in `L²`). The fixed
point map `Breakdown.Cert.heldStep` applies the inverse of the bordered operator to minus the defect
of the approximate profile minus the quadratic term, with the pins held at their targets.
`NavierStokes.Unforced.Cert.Nodes` states the propositions of the fixed point chain about these
objects, among them the existence of the operators defined here by choice.

## Motivation

In which spaces does the fixed point argument of a certificate take place, and which operators
enter it? This module defines them: the spaces of right sides and of perturbations that are
periodic in time, the solution operator of the free problem, the linearized convection, the
extra forces, the pins and the fixed point map; the certificate, coercive, cell and fractional
chains use these definitions (question `unforced`).

## The idea

A time slice of a right side is an element of `HBar = Freq.X`, the closed subspace of
`L²(ℝ³; ℂ³)` of the `f` with `f(-ξ) = conj f(ξ)` and `ξ·f(ξ) = 0`; it stands for a divergence
free field in `L²` and, in a second role, for a field with gradient in `L²`. A time slice of a
perturbation is an element of `XBar`, the closure of the graph of the multiplier `2π|ξ|` in
`X × X`: a gradient part and a second derivative part, so a field with `∇u` and `Δu` in `L²`.
Right sides and perturbations are square integrable functions of the time `σ` on the circle of
length one, with values in `HBar` and `XBar` (`HH`, `XX`). The linear problem at the parameter
`p` is the bordered operator `(f, κ) ↦ (f + convection (freeInv f) + Σ κᵢ actuatorᵢ,
pins (freeInv f))`, where `freeInv P` stands for the solution operator of the free problem
`(1/P) ∂σv + ½ v + ½ (y·∇)v - Δv = f`; the unknowns are `f` and `k` multipliers `κ` of extra
forces (actuators), and `k` pin values are prescribed. The fixed point map `heldStep` applies
the inverse of the bordered operator to minus the defect of the approximate profile minus the
quadratic term, with the pins held at their targets. Several operators are defined by choice:
each is a witness of its specification if one exists, and zero otherwise.

## Main results

Apart from the basic lemmas of its last section, the module has definitions only, 64 of them. The
main ones:

* **definition** `Breakdown.Cert.HBar`, `Breakdown.Cert.XBar`: `HBar` is `Freq.X`; `XBar` is the
  closed subspace `Breakdown.Cert.halfOrderGraph` of `X × X`, with the projections
  `Breakdown.Cert.gradPart` and `Breakdown.Cert.secondPart`.
* **definition** `Breakdown.Cert.HH`, `Breakdown.Cert.XX`: the `L²` spaces on
  `UnitAddCircle` (the reals modulo one) with values in `HBar` and `XBar`;
  `Breakdown.Cert.gradCLM` and `Breakdown.Cert.secondCLM` apply the projections at each time.
* **definition** `Breakdown.Cert.energyW`, `Breakdown.Cert.sizeZ`, `Breakdown.Cert.supGrad`:
  the weighted energy `‖Δu‖² + ∫∫ w |∇u|²` over a period, the size `√(energy + Σ κᵢ²)` of a
  pair `(u, κ)`, and the essential supremum in time of the norm of the gradient part.
* **definition** `Breakdown.Cert.freeInv`: the operator `HH → XX` whose gradient part is
  `Breakdown.Cert.gradInv`, the integral over `τ > 0` of `Breakdown.Cert.slicePropagator τ`
  applied to `f` shifted in time by `-τ/P`; the propagator is the dilation by `e^(-τ)` after
  the smoothing operator at the time `1 - e^(-τ)`.
* **definition** `Breakdown.Cert.convection`, `Breakdown.Cert.actuatorH`,
  `Breakdown.Cert.pinMap`, `Breakdown.Cert.productH`, `Breakdown.Cert.defectH`: the terms of
  the equation. They are `(W·∇)v + (v·∇)W` at the approximate profile `W`, the force
  `Σ κᵢ actuatorᵢ`, the pairings of `∇v` with the pinning fields, the quadratic term `(u·∇)w`
  and the residual of the approximate profile. All but the pairings are projected on divergence
  free fields.
* **definition** `Breakdown.Cert.IsReadingOf`, `Breakdown.Cert.readingOf`: fields `(v, G, H)`,
  measurable and of period one in time, such that at almost every time `v` is the velocity of
  the gradient part of `u`, `G` is the weak gradient of `v`, `H` is the weak gradient of `G`,
  and the trace of `H` is minus the field of the second derivative part.
* **definition** `Breakdown.Cert.invariantHH`, `Breakdown.Cert.bordered`,
  `Breakdown.Cert.borderedInv`: the subspace of `HH` fixed by the symmetries, the bordered
  operator, and an inverse of it on that subspace.
* **definition** `Breakdown.Cert.heldStep`, `Breakdown.Cert.heldSet`, `Breakdown.Cert.heldDist`:
  the fixed point map, the set on which it acts (symmetric, `sizeZ ≤ 2 sizeBound`,
  `supGrad ≤ supBound`) and the distance in which it contracts.
* **definition** `Breakdown.Cert.IsHeldSolution`, `Breakdown.Cert.multiplierOf`: a solution
  `(f, κ)` of the equation with the forces `Σ κᵢ actuatorᵢ` and the pins held at
  `Breakdown.Cert.targetGap`, with the two size bounds; and `d.multiplier p + κ` for the
  multipliers `κ` of a held solution at `p`.
* **general lemma** `Breakdown.Cert.coe_circleRep`, `Breakdown.Cert.sqrt_energyW_le_sizeZ`,
  `Breakdown.Cert.energyW_nonneg`, `Breakdown.Cert.vecNorm_le_sizeZ`,
  `Breakdown.Cert.isClosed_invariant` and 24 more, in the last section of the file: basic facts that
  several modules use. Each has its own docstring.

## Relations

The module uses `Breakdown.CertificateData` of `NavierStokes.Unforced.Cert.Statement` and the
space `Freq.X` with its operators from `NavierStokes.Unforced.FreqTr.Basic`.
`NavierStokes.Unforced.Cert.Nodes` states the propositions of the fixed point chain about these
objects, among them the existence statements of the operators defined by choice, and
`Breakdown.Cert.certificate_orbit_of_nodes` of `NavierStokes.Unforced.Cert.Assembly` composes
them. The extended certificate reuses the definitions through
`NavierStokes.Unforced.Cert.ExtendedNodes`.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here. `solProj`, `gradInv`,
`freeInv`, `convection`, `pinMap`, `borderedInv`, `readingOf` and `multiplierOf` are defined by
choice with the default zero, so each has the meaning of its name only after its existence
statement, a node of `NavierStokes.Unforced.Cert.Nodes`, is proved. -/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown.Cert

open Freq

open scoped Classical

def circleRep (t : UnitAddCircle) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 t).1

def onCircle {β : Type*} (f : ℝ → β) : UnitAddCircle → β := fun t => f (circleRep t)

def circleLpOrZero {E : Type*} [NormedAddCommGroup E] (f : UnitAddCircle → E) :
    Lp (α := UnitAddCircle) E 2 :=
  if h : MemLp f 2 volume then h.toLp f else 0

abbrev HBar := Freq.X

def halfOrderGraph : Submodule ℝ (WithLp 2 (Freq.X × Freq.X)) :=
  (Submodule.span ℝ {q | IsHalfSspOf (WithLp.fst q) (WithLp.snd q)}).topologicalClosure

instance : CompleteSpace halfOrderGraph :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

abbrev XBar := ↥halfOrderGraph

def gradPart : XBar →L[ℝ] Freq.X := (WithLp.fstL 2 ℝ Freq.X Freq.X).comp halfOrderGraph.subtypeL

def secondPart : XBar →L[ℝ] HBar := (WithLp.sndL 2 ℝ Freq.X Freq.X).comp halfOrderGraph.subtypeL

abbrev HH := Lp (α := UnitAddCircle) HBar 2

abbrev XX := Lp (α := UnitAddCircle) XBar 2

def gradCLM : XX →L[ℝ] HH := ContinuousLinearMap.compLpL 2 volume gradPart

def secondCLM : XX →L[ℝ] HH := ContinuousLinearMap.compLpL 2 volume secondPart

def sliceWeightedGrad (w : Space → ℝ) (h : Freq.X) : ℝ :=
  ∫ y, w y * ∑ j : Fin 3, ‖(partialX j h : Space → Space) y‖ ^ 2

def energyW (w : Space → ℝ) (u : XX) : ℝ :=
  ‖secondCLM u‖ ^ 2 + ∫ t, sliceWeightedGrad w (gradPart ((u : UnitAddCircle → XBar) t))

def sizeZ {k : ℕ} (w : Space → ℝ) (u : XX) (κ : Fin k → ℝ) : ℝ :=
  Real.sqrt (energyW w u + ∑ i, κ i ^ 2)

def supGrad (u : XX) : ℝ≥0∞ := eLpNorm (fun t => gradPart ((u : UnitAddCircle → XBar) t)) ⊤ volume

def toPhysH : HBar →L[ℝ] L2R := toPhys ∘L Sig.subtypeL

def solenoidalSymbol (ξ : Space) : Coef →L[ℝ] Coef :=
  ContinuousLinearMap.id ℝ Coef - longitudinal ξ

def ProjSpec (T : L2R →L[ℝ] HBar) : Prop :=
  ∀ F, ((T F : HBar) : L2C) = fieldOp id solenoidalSymbol (freqTrR (complexify F))

def solProj : L2R →L[ℝ] HBar := if h : ∃ T, ProjSpec T then h.choose else 0

def solField (F : Space → Space) : HBar := solProj (toLpOrZero 2 F)

def physToHH (F : ℝ → Space → Space) : HH := circleLpOrZero (onCircle fun σ => solField (F σ))

def periodize (φ : ℝ → Space → Space) (σ : ℝ) (y : Space) : Space := ∑' n : ℤ, φ (σ + n) y

def testInHH (φ : ℝ → Space → Space) : HH := physToHH (periodize φ)

def smoothH (t : ℝ) : HBar →L[ℝ] Freq.X :=
  restrictX (fieldOp id (fun ξ => phiFactor t ξ • ContinuousLinearMap.id ℝ Coef))

def slicePropagator (τ : ℝ) : HBar →L[ℝ] Freq.X :=
  (dilX (Real.exp (-τ))).comp (smoothH (1 - Real.exp (-τ)))

def shiftLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) :
    Lp (α := UnitAddCircle) E 2 →L[ℝ] Lp (α := UnitAddCircle) E 2 :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun t : UnitAddCircle => t + (a : UnitAddCircle))
    (measurePreserving_add_right volume (a : UnitAddCircle))).toContinuousLinearMap

def propagatorIntegrand (P : ℝ) (f : HH) (τ : ℝ) : HH :=
  ContinuousLinearMap.compLpL 2 volume (slicePropagator τ) (shiftLp (-(τ / P)) f)

def GradInvSpec (P : ℝ) (T : HH →L[ℝ] HH) : Prop :=
  ∀ f, T f = ∫ τ in Set.Ioi (0 : ℝ), propagatorIntegrand P f τ

def gradInv (P : ℝ) : HH →L[ℝ] HH := if h : ∃ T, GradInvSpec P T then h.choose else 0

def FreeInvSpec (P : ℝ) (T : HH →L[ℝ] XX) : Prop := ∀ f, gradCLM (T f) = gradInv P f

/-- A continuous linear operator `HH → XX` whose gradient part is `Breakdown.Cert.gradInv P`, chosen
if one exists, and zero otherwise. `Breakdown.Cert.gradInv P` is, again by choice, the operator that
sends `f` to the integral over `τ > 0` of `Breakdown.Cert.slicePropagator τ` applied to `f` shifted
in time by `-τ/P`. The propagator is the dilation by `e^(-τ)` after the smoothing operator at the
time `1 - e^(-τ)`. -/
def freeInv (P : ℝ) : HH →L[ℝ] XX := if h : ∃ T, FreeInvSpec P T then h.choose else 0

def sliceConvection (W : Space → Space) (h : Freq.X) : Space → Space := fun y =>
  ∑ j : Fin 3, (W y) j • (partialX j h : Space → Space) y + fderiv ℝ W y ((velocity h : Space → Space) y)

def ConvectionSpec {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ) (T : XX →L[ℝ] HH) : Prop :=
  ∀ u : XX, ((T u : HH) : UnitAddCircle → HBar) =ᵐ[volume]
    fun t => solField (sliceConvection (d.profile p (circleRep t)) (gradPart ((u : UnitAddCircle → XBar) t)))

def convection {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ) : XX →L[ℝ] HH :=
  if h : ∃ T, ConvectionSpec d p T then h.choose else 0

def actuatorSlice {k : ℕ} (d : CertificateData k) (i : Fin k) : HH := physToHH (d.actuator i)

def actuatorH {k : ℕ} (d : CertificateData k) : (Fin k → ℝ) →L[ℝ] HH :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (actuatorSlice d i)

def pinSlice (χ : Space → (Space →L[ℝ] Space)) (h : Freq.X) : ℝ :=
  ∫ y, ∑ j : Fin 3, inner ℝ ((partialX j h : Space → Space) y) (χ y (unitVector j))

def PinSpec {k : ℕ} (d : CertificateData k) (T : XX →L[ℝ] (Fin k → ℝ)) : Prop :=
  ∀ u i, T u i = ∫ t, pinSlice (d.pin i (circleRep t)) (gradPart ((u : UnitAddCircle → XBar) t))

def pinMap {k : ℕ} (d : CertificateData k) : XX →L[ℝ] (Fin k → ℝ) :=
  if h : ∃ T, PinSpec d T then h.choose else 0

def productSlice (h h' : Freq.X) : Space → Space := fun y =>
  ∑ j : Fin 3, ((velocity h : Space → Space) y) j • (partialX j h' : Space → Space) y

def productH (u w : XX) : HH :=
  circleLpOrZero fun t => solField (productSlice (gradPart ((u : UnitAddCircle → XBar) t))
    (gradPart ((w : UnitAddCircle → XBar) t)))

def defectH {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ) : HH :=
  physToHH (defectField (d.period p) (d.profile p) (d.pressure p) d.actuator (d.multiplier p))

def targetGap {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ) : Fin k → ℝ :=
  fun i => d.target p i - pinValue (d.pin i) (fun σ y => fderiv ℝ (d.profile p σ) y)

abbrev VelField := ℝ → Space → Space

abbrev GradField := ℝ → Space → (Space →L[ℝ] Space)

abbrev SecondField := ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)

structure IsReadingOf (u : XX) (v : VelField) (G : GradField) (H : SecondField) : Prop where
  measurable_velocity : AEStronglyMeasurable (fun z : ℝ × Space => v z.1 z.2) volume
  measurable_gradient : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume
  measurable_second : AEStronglyMeasurable (fun z : ℝ × Space => H z.1 z.2) volume
  periodic_velocity : IsTimePeriodic v
  periodic_gradient : IsTimePeriodic G
  periodic_second : IsTimePeriodic H
  velocity_eq : ∀ᵐ σ : ℝ, v σ =ᵐ[volume]
    (velocity (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space)
  weak_gradient : ∀ᵐ σ : ℝ, IsWeakGradient (v σ) (G σ)
  weak_second : ∀ᵐ σ : ℝ, ∀ j : Fin 3,
    IsWeakGradient (fun y => G σ y (unitVector j)) (fun y => (H σ y).flip (unitVector j))
  trace_eq : ∀ᵐ σ : ℝ, (fun y => secondDerivTrace (H σ y)) =ᵐ[volume]
    fun y => -(toPhysH (secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space) y

def readingOf (u : XX) : VelField × GradField × SecondField :=
  if h : ∃ r : VelField × GradField × SecondField, IsReadingOf u r.1 r.2.1 r.2.2 then h.choose
  else (0, 0, 0)

def productField (u w : XX) : ℝ → Space → Space :=
  fun σ y => (readingOf w).2.1 σ y ((readingOf u).1 σ y)

def rotHH (R : Space ≃ₗᵢ[ℝ] Space) : HH →L[ℝ] HH :=
  ContinuousLinearMap.compLpL 2 volume ((rotX R).toContinuousLinearEquiv : Freq.X →L[ℝ] Freq.X)

def invariantHH (Γ : Set Symmetry) : Submodule ℝ HH :=
  ⨅ γ ∈ Γ, LinearMap.ker (((shiftLp γ.2 : HH →L[ℝ] HH) - rotHH γ.1 : HH →L[ℝ] HH) : HH →ₗ[ℝ] HH)

def bordered {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ) :
    (HH × (Fin k → ℝ)) →L[ℝ] (HH × (Fin k → ℝ)) :=
  ((ContinuousLinearMap.fst ℝ HH (Fin k → ℝ))
      + (convection d p).comp ((freeInv (d.period p)).comp (ContinuousLinearMap.fst ℝ HH (Fin k → ℝ)))
      + (actuatorH d).comp (ContinuousLinearMap.snd ℝ HH (Fin k → ℝ))).prod
    ((pinMap d).comp ((freeInv (d.period p)).comp (ContinuousLinearMap.fst ℝ HH (Fin k → ℝ))))

def BorderedInvSpec {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ)
    (T : (HH × (Fin k → ℝ)) →L[ℝ] (HH × (Fin k → ℝ))) : Prop :=
  ∀ y : HH × (Fin k → ℝ), y.1 ∈ invariantHH d.symmetries →
    (T y).1 ∈ invariantHH d.symmetries ∧ bordered d p (T y) = y

def borderedInv {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ) :
    (HH × (Fin k → ℝ)) →L[ℝ] (HH × (Fin k → ℝ)) :=
  if h : ∃ T, BorderedInvSpec d p T then h.choose else 0

def heldRight {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ) (u : XX) : HH × (Fin k → ℝ) :=
  (-(defectH d p) - productH u u, targetGap d p)

def heldStep {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ) (x : XX × (Fin k → ℝ)) :
    XX × (Fin k → ℝ) :=
  (freeInv (d.period p) (borderedInv d p (heldRight d p x.1)).1, (borderedInv d p (heldRight d p x.1)).2)

def heldSet {k : ℕ} (d : CertificateData k) : Set (XX × (Fin k → ℝ)) :=
  {x | gradCLM x.1 ∈ invariantHH d.symmetries ∧ sizeZ d.weightFn x.1 x.2 ≤ 2 * d.sizeBound ∧ supGrad x.1 ≤ ENNReal.ofReal d.supBound}

def heldDist {k : ℕ} (d : CertificateData k) (x y : XX × (Fin k → ℝ)) : ℝ :=
  max (sizeZ d.weightFn (x.1 - y.1) (x.2 - y.2))
    (2 * d.sizeBound / d.supBound * (supGrad (x.1 - y.1)).toReal)

structure IsHeldSolution {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ) (f : HH)
    (κ : Fin k → ℝ) : Prop where
  invariant : f ∈ invariantHH d.symmetries
  equation : f + convection d p (freeInv (d.period p) f) + actuatorH d κ
    + productH (freeInv (d.period p) f) (freeInv (d.period p) f) + defectH d p = 0
  pins : pinMap d (freeInv (d.period p) f) = targetGap d p
  size : sizeZ d.weightFn (freeInv (d.period p) f) κ ≤ 2 * d.sizeBound
  sup : supGrad (freeInv (d.period p) f) ≤ ENNReal.ofReal d.supBound

def multiplierOf {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ) : Fin k → ℝ :=
  d.multiplier p + (if h : ∃ κ, ∃ f, IsHeldSolution d p f κ then h.choose else 0)

end Breakdown.Cert

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Cert

open MeasureTheory Filter in
/-- For every set `Γ` of symmetries, the subspace `invariantHH Γ` of `HH` is closed. It is the
intersection over `γ ∈ Γ` of the kernels of the continuous linear maps
`shiftLp γ.2 - rotHH γ.1`. -/
theorem isClosed_invariant (Γ : Set Symmetry) : IsClosed (invariantHH Γ : Set HH) := by
  unfold invariantHH
  rw [Submodule.coe_iInf]
  refine isClosed_iInter fun γ => ?_
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun _ => ContinuousLinearMap.isClosed_ker _

open MeasureTheory Filter in
open scoped ContDiff ENNReal NNReal in
/-- For every point `t` of the circle `UnitAddCircle`, the reals modulo one, the class of
`circleRep t`, the representative of `t` in `[0, 1)`, is `t`. -/
theorem coe_circleRep (t : UnitAddCircle) : ((circleRep t : ℝ) : UnitAddCircle) = t :=
  AddCircle.coe_equivIco

section

open MeasureTheory Filter
open scoped ENNReal Topology

/-- For certificate data `d` and parameters `p`, if some continuous linear map `T` satisfies
`BorderedInvSpec d p T`, then `borderedInv d p` satisfies it too. By definition,
`borderedInv d p` is a chosen such map when one exists. -/
theorem borderedInv_spec {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ)
    (h : ∃ T, BorderedInvSpec d p T) : BorderedInvSpec d p (borderedInv d p) := by
  unfold borderedInv
  rw [dite_eq_left h]
  exact h.choose_spec

end

section

open MeasureTheory Filter
open scoped ENNReal Topology NNReal

/-- For every `w : ℝ³ → ℝ`, every `u` in `XX` and every `κ : Fin k → ℝ`,
`√(energyW w u) ≤ sizeZ w u κ`, where `sizeZ w u κ = √(energyW w u + ∑ i, κ i ^ 2)`. -/
theorem sqrt_energyW_le_sizeZ {k : ℕ} (w : Space → ℝ) (u : XX) (κ : Fin k → ℝ) :
    Real.sqrt (energyW w u) ≤ sizeZ w u κ :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun _i _ => sq_nonneg _))

/-- For every `v` in `XX`, `supGrad v = eLpNorm (gradCLM v) ⊤ volume`, the essential supremum over
the time circle of the norm of `gradCLM v`. The functions `t ↦ gradPart (v t)` and `gradCLM v`
agree almost everywhere. -/
theorem supGrad_eq (v : XX) : supGrad v = eLpNorm (gradCLM v) ⊤ volume :=
  (eLpNorm_congr_ae (ContinuousLinearMap.coeFn_compLpL gradPart v)).symm

end

open MeasureTheory Filter Set in
open scoped ContDiff ENNReal Topology in
/-- If two fields `F` and `G` on `ℝ³` agree almost everywhere, then `solField F = solField G`.
Either both are in `L²` with the same class, or neither is and both are replaced by zero. -/
theorem solField_congr {F G : Space → Space} (h : F =ᵐ[volume] G) : solField F = solField G := by
  by_cases hF : MemLp F 2 volume
  · have hG : MemLp G 2 volume := (memLp_congr_ae h).1 hF
    simp only [solField, Freq.toLpOrZero, dite_eq_left hF, dite_eq_left hG]
    rw [MemLp.toLp_congr hF hG h]
  · have hG : ¬ MemLp G 2 volume := fun hG => hF ((memLp_congr_ae h).2 hG)
    simp only [solField, Freq.toLpOrZero, dite_eq_right hF, dite_eq_right hG]

section

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- For every real `a` and every `f` in `HH`, `(shiftLp a f) t = f (t + a)` for almost every `t` of
the time circle, where `a` is read modulo one. -/
theorem coeFn_shift (a : ℝ) (f : HH) :
    ∀ᵐ t : UnitAddCircle, ((shiftLp a f : HH) : UnitAddCircle → HBar) t =
      (f : UnitAddCircle → HBar) (t + (a : UnitAddCircle)) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume (a : UnitAddCircle))

/-- If `0 ≤ w y` for every `y` in `ℝ³`, then `0 ≤ energyW w u` for every `u` in `XX`. The energy is
`‖secondCLM u‖ ^ 2` plus an integral of nonnegative functions. -/
theorem energyW_nonneg {w : Space → ℝ} (hw : ∀ y, 0 ≤ w y) (u : XX) : 0 ≤ energyW w u :=
  add_nonneg (sq_nonneg _) (integral_nonneg fun _ => integral_nonneg fun y =>
    mul_nonneg (hw y) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end

section

open MeasureTheory Filter Topology

/-- Let `L₁ : E →L[ℝ] F` and `L₂ : E →L[ℝ] G` be continuous linear maps of real normed spaces with
`‖x‖ ≤ ‖L₁ x‖ + ‖L₂ x‖` for every `x`. Then every `u` in `L²` of the time circle with values in
`E` satisfies `‖u‖ ≤ ‖L₁.compLpL 2 volume u‖ + ‖L₂.compLpL 2 volume u‖`.
The bound holds at almost every time, and the `L²` norm satisfies the triangle inequality. -/
theorem norm_le_compLpL_add {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L₁ : E →L[ℝ] F) (L₂ : E →L[ℝ] G) (hL : ∀ x, ‖x‖ ≤ ‖L₁ x‖ + ‖L₂ x‖)
    (u : Lp (α := UnitAddCircle) E 2) :
    ‖u‖ ≤ ‖L₁.compLpL 2 volume u‖ + ‖L₂.compLpL 2 volume u‖ := by
  have hle : ∀ᵐ t ∂(volume : Measure UnitAddCircle),
      ‖(u : UnitAddCircle → E) t‖ ≤ ‖(fun t => ‖(L₁.compLpL 2 volume u : UnitAddCircle → F) t‖) t
        + (fun t => ‖(L₂.compLpL 2 volume u : UnitAddCircle → G) t‖) t‖ := by
    filter_upwards [ContinuousLinearMap.coeFn_compLpL L₁ u,
      ContinuousLinearMap.coeFn_compLpL L₂ u] with t ht hst
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), ht, hst]
    exact hL _
  have h1 := eLpNorm_mono_ae (p := 2) (Lp.aestronglyMeasurable u) hle
  have h2 := eLpNorm_add_le (p := 2) (μ := (volume : Measure UnitAddCircle))
    (f := fun t => ‖(L₁.compLpL 2 volume u : UnitAddCircle → F) t‖)
    (g := fun t => ‖(L₂.compLpL 2 volume u : UnitAddCircle → G) t‖) (by norm_num)
  rw [eLpNorm_norm _ (Lp.aestronglyMeasurable (L₁.compLpL 2 volume u)),
    eLpNorm_norm _ (Lp.aestronglyMeasurable (L₂.compLpL 2 volume u))] at h2
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_add (Lp.eLpNorm_ne_top _)
    (Lp.eLpNorm_ne_top _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨Lp.eLpNorm_ne_top _, Lp.eLpNorm_ne_top _⟩)
    (h1.trans h2)

/-- For every `q` in `XBar`, `‖q‖ ≤ ‖gradPart q‖ + ‖secondPart q‖`. The norm of `XBar` satisfies
`‖q‖ ^ 2 = ‖gradPart q‖ ^ 2 + ‖secondPart q‖ ^ 2`. -/
theorem norm_xbar_le (q : XBar) : ‖q‖ ≤ ‖Cert.gradPart q‖ + ‖Cert.secondPart q‖ := by
  have hsq : ‖q‖ ^ 2 = ‖Cert.gradPart q‖ ^ 2 + ‖Cert.secondPart q‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (q : WithLp 2 (Freq.X × Freq.X))
  have h0 : 0 ≤ ‖Cert.gradPart q‖ := norm_nonneg _
  have h0' : 0 ≤ ‖Cert.secondPart q‖ := norm_nonneg _
  nlinarith [norm_nonneg q]

/-- For every `u` in `XX`, `(gradCLM u) t = gradPart (u t)` for almost every `t` of the time circle
`UnitAddCircle`. -/
theorem gradCLM_ae (u : XX) :
    ∀ᵐ t ∂(volume : Measure UnitAddCircle), (gradCLM u : UnitAddCircle → HBar) t = gradPart (u t) :=
  ContinuousLinearMap.coeFn_compLpL gradPart u

/-- For every `u` in `XX`, `(secondCLM u) t = secondPart (u t)` for almost every `t` of the time
circle `UnitAddCircle`. -/
theorem secondCLM_ae (u : XX) :
    ∀ᵐ t ∂(volume : Measure UnitAddCircle), (secondCLM u : UnitAddCircle → HBar) t = secondPart (u t) :=
  ContinuousLinearMap.coeFn_compLpL secondPart u

end

section

open MeasureTheory Set Filter
open scoped ENNReal

/-- For every `u` in `XX`, `‖(gradCLM u) t‖ ^ 2 = ‖gradPart (u t)‖ ^ 2` for almost every `t` of the
time circle `UnitAddCircle`. The function `gradCLM u` agrees with `t ↦ gradPart (u t)` almost
everywhere. -/
theorem gradSq_ae (u : XX) :
    ∀ᵐ t, ‖(gradCLM u : UnitAddCircle → HBar) t‖ ^ 2 = ‖gradPart ((u : UnitAddCircle → XBar) t)‖ ^ 2 := by
  filter_upwards [(ContinuousLinearMap.coeFn_compLpL gradPart u :
    ∀ᵐ t ∂(volume : Measure UnitAddCircle), (gradCLM u : UnitAddCircle → HBar) t = gradPart (u t))] with t ht
  exact congrArg (fun x => ‖x‖ ^ 2) ht

/-- For every `u` in `XX`, `‖(secondCLM u) t‖ ^ 2 = ‖secondPart (u t)‖ ^ 2` for almost every `t` of
the time circle `UnitAddCircle`. The function `secondCLM u` agrees with `t ↦ secondPart (u t)`
almost everywhere. -/
theorem secondSq_ae (u : XX) :
    ∀ᵐ t, ‖(secondCLM u : UnitAddCircle → HBar) t‖ ^ 2 = ‖secondPart ((u : UnitAddCircle → XBar) t)‖ ^ 2 := by
  filter_upwards [(ContinuousLinearMap.coeFn_compLpL secondPart u :
    ∀ᵐ t ∂(volume : Measure UnitAddCircle), (secondCLM u : UnitAddCircle → HBar) t = secondPart (u t))] with t ht
  exact congrArg (fun x => ‖x‖ ^ 2) ht

end

section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal ContDiff

/-- For `σ` in `[0, 1)`, `circleRep (σ : UnitAddCircle) = σ`: the representative in `[0, 1)` of the
class of `σ` in the circle `UnitAddCircle`, the reals modulo one, is `σ` itself. -/
theorem circleRep_coe {σ : ℝ} (h : σ ∈ Ico (0 : ℝ) 1) : circleRep (σ : UnitAddCircle) = σ := by
  unfold circleRep
  exact AddCircle.equivIco_coe_of_mem (by simpa using h)

/-- For every point `t` of the time circle `UnitAddCircle`, the reals modulo one, the representative
`circleRep t` lies in the interval `[0, 1)`. -/
theorem circleRep_mem (t : UnitAddCircle) : circleRep t ∈ Ico (0 : ℝ) 1 := by
  unfold circleRep
  have := (AddCircle.equivIco (1 : ℝ) 0 t).2
  simpa using this

end

open MeasureTheory Filter in
open scoped ContDiff ENNReal Topology in
/-- If `0 ≤ w y` for every `y` in `ℝ³`, then `vecNorm κ ≤ sizeZ w u κ` for every `u` in `XX` and
every `κ : Fin k → ℝ`. Here `vecNorm κ = √(∑ i, κ i ^ 2)` and
`sizeZ w u κ = √(energyW w u + ∑ i, κ i ^ 2)`, and the energy is nonnegative. -/
theorem vecNorm_le_sizeZ {k : ℕ} {w : Space → ℝ} (hw : ∀ y, 0 ≤ w y) (u : XX) (κ : Fin k → ℝ) :
    vecNorm κ ≤ sizeZ w u κ :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (energyW_nonneg hw u))

open MeasureTheory Filter in
open scoped ENNReal Topology in
/-- For every real `a` and every `w` in `HH`, `shiftLp a (shiftLp (-a) w) = w`: the shift of the
time by `a` undoes the shift by `-a`. The two sides agree at almost every time. -/
theorem shift_neg_shift (a : ℝ) (w : HH) :
    (shiftLp a : HH →L[ℝ] HH) ((shiftLp (-a) : HH →L[ℝ] HH) w) = w := by
  apply Lp.ext
  filter_upwards [coeFn_shift a ((shiftLp (-a) : HH →L[ℝ] HH) w),
    (measurePreserving_add_right (volume : Measure UnitAddCircle) (a : UnitAddCircle)).quasiMeasurePreserving.ae
      (coeFn_shift (-a) w)] with t h1 h2
  have hc : t + (a : UnitAddCircle) + ((-a : ℝ) : UnitAddCircle) = t := by
    rw [AddCircle.coe_neg, add_neg_cancel_right]
  exact h1.trans (h2.trans (congrArg (w : UnitAddCircle → HBar) hc))

open MeasureTheory Filter Topology in
/-- For every `u` in `XX`, `‖u‖ ≤ ‖gradCLM u‖ + ‖secondCLM u‖`. The bound
`‖q‖ ≤ ‖gradPart q‖ + ‖secondPart q‖` of `XBar` is applied at almost every time. -/
theorem norm_XX_le (u : XX) : ‖u‖ ≤ ‖gradCLM u‖ + ‖secondCLM u‖ :=
  norm_le_compLpL_add gradPart secondPart norm_xbar_le u

section

open MeasureTheory Set Filter
open scoped ENNReal

/-- For every `u` in `XX`, the function `t ↦ ‖gradPart (u t)‖ ^ 2` is integrable on the time circle
`UnitAddCircle`. It agrees almost everywhere with `t ↦ ‖(gradCLM u) t‖ ^ 2`, and `gradCLM u` is in
`L²`. -/
theorem integrable_gradSq (u : XX) :
    Integrable (fun t => ‖gradPart ((u : UnitAddCircle → XBar) t)‖ ^ 2) volume :=
  ((Lp.memLp (gradCLM u)).integrable_norm_pow two_ne_zero).congr (gradSq_ae u)

/-- For every `u` in `XX`, the function `t ↦ ‖secondPart (u t)‖ ^ 2` is integrable on the time
circle `UnitAddCircle`. It agrees almost everywhere with `t ↦ ‖(secondCLM u) t‖ ^ 2`, and
`secondCLM u` is in `L²`. -/
theorem integrable_secondSq (u : XX) :
    Integrable (fun t => ‖secondPart ((u : UnitAddCircle → XBar) t)‖ ^ 2) volume :=
  ((Lp.memLp (secondCLM u)).integrable_norm_pow two_ne_zero).congr (secondSq_ae u)

/-- For every `u` in `XX`, `‖gradCLM u‖ ^ 2 = ∫ t, ‖gradPart (u t)‖ ^ 2`, an integral over the time
circle. The squared `L²` norm of `gradCLM u` is the integral of `‖(gradCLM u) t‖ ^ 2`, and
`(gradCLM u) t = gradPart (u t)` for almost every `t`. -/
theorem norm_sq_gradCLM (u : XX) : ‖gradCLM u‖ ^ 2 = ∫ t, ‖gradPart ((u : UnitAddCircle → XBar) t)‖ ^ 2 :=
  (MeasureTheory.Lp.norm_sq_eq_integral_norm_sq (E := HBar) (gradCLM u)).trans (integral_congr_ae (gradSq_ae u))

/-- For every `u` in `XX`, `‖secondCLM u‖ ^ 2 = ∫ t, ‖secondPart (u t)‖ ^ 2`, an integral over the
time circle. The squared `L²` norm of `secondCLM u` is the integral of
`‖(secondCLM u) t‖ ^ 2`, and `(secondCLM u) t = secondPart (u t)` for almost every `t`. -/
theorem norm_sq_secondCLM (u : XX) : ‖secondCLM u‖ ^ 2 = ∫ t, ‖secondPart ((u : UnitAddCircle → XBar) t)‖ ^ 2 :=
  (MeasureTheory.Lp.norm_sq_eq_integral_norm_sq (E := HBar) (secondCLM u)).trans (integral_congr_ae (secondSq_ae u))

end

open MeasureTheory Filter in
open scoped ENNReal Topology NNReal in
/-- For every `u` in `XX`, `‖u‖ ^ 2 = ‖gradCLM u‖ ^ 2 + ‖secondCLM u‖ ^ 2`. The three squared norms
are integrals over the time circle, and for every `t` the squared norm of `u t` in `XBar` is
`‖gradPart (u t)‖ ^ 2 + ‖secondPart (u t)‖ ^ 2`. -/
theorem norm_sq_xx (u : XX) : ‖u‖ ^ 2 = ‖gradCLM u‖ ^ 2 + ‖secondCLM u‖ ^ 2 := by
  have h1 := MeasureTheory.Lp.norm_sq_eq_integral_norm_sq (E := Cert.XBar) u
  have h2 := norm_sq_gradCLM u
  have h3 := norm_sq_secondCLM u
  have h4 := integral_add (integrable_gradSq u) (integrable_secondSq u)
  have h5 : ∫ t, ‖(u : UnitAddCircle → Cert.XBar) t‖ ^ 2 = ∫ t, (‖Cert.gradPart ((u : UnitAddCircle → Cert.XBar) t)‖ ^ 2 +
      ‖secondPart ((u : UnitAddCircle → Cert.XBar) t)‖ ^ 2) :=
    integral_congr_ae (Eventually.of_forall fun t =>
      WithLp.prod_norm_sq_eq_of_L2 ((u : UnitAddCircle → Cert.XBar) t : WithLp 2 (Freq.X × Freq.X)))
  linarith

end Breakdown.Cert

namespace Breakdown.Cert

open MeasureTheory Filter Set in
open scoped ENNReal Topology in
/-- The second component of the bordered map: for certificate data `d`, parameters `p` and a pair `g`,
`(bordered d p g).2 = pinMap d (freeInv (d.period p) g.1)`, by definition. -/
theorem bordered_apply_snd {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ) (g : HH × (Fin k → ℝ)) :
    (bordered d p g).2 = pinMap d (freeInv (d.period p) g.1) := rfl

open MeasureTheory Set Filter in
open scoped ENNReal in
/-- The value of the product slice at a point `y` of `ℝ³`: for `h`, `h'` in `Freq.X`,
`productSlice h h' y = ∑ j, (Freq.velocity h y) j • (Freq.partialX j h') y`, by definition. -/
theorem productSlice_apply (h h' : Freq.X) (y : Space) :
    productSlice h h' y =
      ∑ j : Fin 3, ((Freq.velocity h : Space → Space) y) j • (Freq.partialX j h' : Space → Space) y := rfl

end Breakdown.Cert
