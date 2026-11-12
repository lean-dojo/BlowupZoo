/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Original.Analysis.Smooth.Families.Loop
import NavierStokes.Analysis.Smooth.Families.ParameterIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Jointly smooth rephasing by positive periodic densities

The modulation construction of Appendix C reparametrizes each angular loop by the cumulative
integral of a positive periodic density, so that the new phase has period one. Here each parameter
`p` supplies an `SmoothLoop.CircleDensity`, and the inverse phase is the global monotone inverse
constructed there. Its joint smoothness in `(p, φ)` is proved with the inverse function theorem
applied to the triangular map `(p, θ) ↦ (p, Φ(p, θ))`, whose last diagonal derivative entry is the
density itself. For finite-dimensional parameters the cumulative phase is jointly smooth whenever
the density is, so smooth loops stay jointly smooth after rephasing.

## Main definitions

* `familyPhase`, `inversePhase`: the cumulative phase and its inverse for each parameter.
* `rephaseFamily`: a family composed with the inverse phase.

## Main results

* `inverseMap_contDiffAt_of_phase`: joint smoothness of the inverse phase.
* `familyPhase_contDiffOn`: the cumulative phase is jointly smooth.
* `rephaseFamily_contDiffOn`: rephasing preserves joint smoothness.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma C.1: the change of parameter around the loop, a circle diffeomorphism with
  smoothly parameter-dependent inverse.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval

namespace NavierStokes.ParametricRephase

open SmoothLoop

variable {E : Type*}

/-- The density of the loop at parameter `p`, evaluated at angle `θ`. -/
@[expose] def familyRate (d : E → CircleDensity) (z : E × ℝ) : ℝ := (d z.1).rate z.2

/-- The cumulative phase `Φ(p, θ)` of the density at parameter `p`. -/
def familyPhase (d : E → CircleDensity) (z : E × ℝ) : ℝ := phaseMap (d z.1) z.2

/-- The inverse of the cumulative phase in the angular variable. -/
@[expose] def inversePhase (d : E → CircleDensity) (z : E × ℝ) : ℝ :=
  (phaseHomeomorph (d z.1)).symm z.2

/-- The triangular map `(p, θ) ↦ (p, Φ(p, θ))`. -/
def forwardMap (d : E → CircleDensity) (z : E × ℝ) : E × ℝ :=
  (z.1, familyPhase d z)

/-- The inverse triangular map `(p, φ) ↦ (p, Φ(p, ·)⁻¹ φ)`. -/
@[expose] def inverseMap (d : E → CircleDensity) (z : E × ℝ) : E × ℝ :=
  (z.1, inversePhase d z)

/-- The inverse triangular map undoes the forward map. -/
private theorem inverseMap_forwardMap (d : E → CircleDensity) (z : E × ℝ) :
    inverseMap d (forwardMap d z) = z := by
  change (z.1, (phaseHomeomorph (d z.1)).symm (phaseHomeomorph (d z.1) z.2)) = z
  rw [(phaseHomeomorph (d z.1)).symm_apply_apply]

/-- The forward map undoes the inverse triangular map. -/
private theorem forwardMap_inverseMap (d : E → CircleDensity) (z : E × ℝ) :
    forwardMap d (inverseMap d z) = z := by
  change (z.1, phaseHomeomorph (d z.1) ((phaseHomeomorph (d z.1)).symm z.2)) = z
  rw [(phaseHomeomorph (d z.1)).apply_symm_apply]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The triangular derivative is a continuous linear equivalence. Its
last diagonal entry is the strictly positive density, proved by the FTC. -/
private theorem forwardMap_hasFDerivAt_equiv (d : E → CircleDensity) (z : E × ℝ)
    (hphase : DifferentiableAt ℝ (familyPhase d) z) :
    ∃ L : (E × ℝ) ≃L[ℝ] (E × ℝ), HasFDerivAt (forwardMap d) (L : (E × ℝ) →L[ℝ] (E × ℝ)) z := by
  let D : (E × ℝ) →L[ℝ] ℝ := fderiv ℝ (familyPhase d) z
  let B : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (familyRate d z) (ne_of_gt ((d z.1).positive z.2)))
  let A : E →L[ℝ] ℝ := D.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let L : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ E).skewProd B A
  have hvertical₁ : HasFDerivAt (phaseMap (d z.1))
      (D.comp (ContinuousLinearMap.inr ℝ E ℝ)) z.2 := by
    change HasFDerivAt ((familyPhase d) ∘ fun t : ℝ ↦ (z.1, t))
      (D.comp (ContinuousLinearMap.inr ℝ E ℝ)) z.2
    exact hphase.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  have hvertical₂ : HasFDerivAt (phaseMap (d z.1)) (B : ℝ →L[ℝ] ℝ) z.2 :=
    (phaseMap_hasDerivAt (d z.1) z.2).hasFDerivAt_equiv
      (ne_of_gt ((d z.1).positive z.2))
  have hvertical : D.comp (ContinuousLinearMap.inr ℝ E ℝ) = (B : ℝ →L[ℝ] ℝ) :=
    hvertical₁.unique hvertical₂
  have hL : (L : (E × ℝ) →L[ℝ] (E × ℝ)) =
      (ContinuousLinearMap.fst ℝ E ℝ).prod D := by
    apply ContinuousLinearMap.ext
    intro y
    apply Prod.ext
    · rfl
    · change B y.2 + D (y.1, 0) = D y
      have hv : D (0, y.2) = B y.2 := congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f y.2) hvertical
      rw [← hv, ← map_add]
      simp
  refine ⟨L, ?_⟩
  rw [hL]
  exact hasFDerivAt_fst.prodMk hphase.hasFDerivAt

section InverseSmoothness

variable [CompleteSpace E]

/-- Joint inverse smoothness at a point follows from the inverse function theorem for the triangular
map, identified with the global inverse through the inverse law. -/
private theorem inverseMap_contDiffAt_of_phase (d : E → CircleDensity) (z : E × ℝ)
    (hphase : ContDiffAt ℝ ∞ (familyPhase d) (inverseMap d z)) :
    ContDiffAt ℝ ∞ (inverseMap d) z := by
  have hforward : ContDiffAt ℝ ∞ (forwardMap d) (inverseMap d z) :=
    contDiffAt_fst.prodMk hphase
  obtain ⟨L, hL⟩ := forwardMap_hasFDerivAt_equiv d _ (hphase.differentiableAt (by simp))
  have hone : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hinv : ContDiffAt ℝ ∞ (inverseMap d) (forwardMap d (inverseMap d z)) :=
    (hforward.to_localInverse hL hone).congr_of_eventuallyEq
      ((hforward.hasStrictFDerivAt' hL hone).localInverse_unique
        (Eventually.of_forall (inverseMap_forwardMap d)))
  rwa [forwardMap_inverseMap] at hinv

end InverseSmoothness

variable {V : Type*}

/-- The family `f` read in the new phase variable. -/
@[expose] def rephaseFamily (d : E → CircleDensity) (f : E × ℝ → V) (z : E × ℝ) : V :=
  f (inverseMap d z)

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Iterated derivatives in the parameter while the last variable is
held fixed. This is not a separately postulated family of jets. -/
@[expose] def parameterJet (F : E × ℝ → V) (k : ℕ) (z : E × ℝ) : E [×k]→L[ℝ] V :=
  iteratedFDeriv ℝ k (fun p : E ↦ F (p, z.2)) z.1

/-- Joint smoothness implies joint smoothness of every parameter jet.
This supplies the derivative continuity used in compact-interval integration. -/
theorem parameterJet_contDiffOn (F : E × ℝ → V) (U : Set E) (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) (k : ℕ) :
    ContDiffOn ℝ ∞ (parameterJet F k) (U ×ˢ univ) := by
  induction k with
  | zero =>
      exact hF.continuousLinearMap_comp
        ((continuousMultilinearCurryFin0 ℝ E V).symm : V →L[ℝ] E [×0]→L[ℝ] V)
  | succ k ih =>
      intro z hz
      have hjet : ContDiffAt ℝ ∞ (parameterJet F k) z :=
        ih.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz)
      have hG : ContDiffAt ℝ ∞
          (fun w : (E × ℝ) × E ↦ parameterJet F k (w.2, w.1.2)) (z, z.1) :=
        hjet.comp (z, z.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
      have hD : ContDiffAt ℝ ∞
          (fun w : E × ℝ ↦ fderiv ℝ (fun p : E ↦ parameterJet F k (p, w.2)) w.1) z :=
        hG.fderiv contDiffAt_fst (by simp)
      exact (hD.continuousLinearMap_comp
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) V).symm :
          (E →L[ℝ] E [×k]→L[ℝ] V) →L[ℝ] E [×(k + 1)]→L[ℝ] V)).contDiffWithinAt

/-- Integration over a fixed compact interval preserves joint smoothness.
All derivative domination is derived from compactness in the imported theorem. -/
theorem intervalIntegral_contDiffOn_of_joint [ProperSpace E]
    (F : E × ℝ → V) (U : Set E) (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) (a b : ℝ) (hab : a ≤ b) :
    ContDiffOn ℝ ∞ (fun p ↦ ∫ t in a..b, F (p, t)) U := by
  apply SmoothParameterIntegral.contDiffOn_intervalIntegral_of_continuous_jet hU hab
  · intro t _
    exact hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun p hp ↦ ⟨hp, mem_univ _⟩)
  · intro k
    change ContinuousOn (parameterJet F k) (U ×ˢ Icc a b)
    exact (parameterJet_contDiffOn F U hU hF k).continuousOn.mono
      (Set.prod_mono Subset.rfl (subset_univ _))

/-- The variable-endpoint cumulative integral is jointly smooth whenever the density is, by writing
`Φ(p, θ) = θ ∫₀¹ ρ(p, θ t) dt`. -/
private theorem familyPhase_contDiffOn [FiniteDimensional ℝ E]
    (d : E → CircleDensity) (U : Set E) (hU : IsOpen U)
    (hrate : ContDiffOn ℝ ∞ (familyRate d) (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (familyPhase d) (U ×ˢ univ) := by
  let F : (E × ℝ) × ℝ → ℝ := fun z ↦ familyRate d (z.1.1, z.1.2 * z.2)
  have hF : ContDiffOn ℝ ∞ F ((U ×ˢ univ) ×ˢ univ) :=
    hrate.comp ((contDiff_fst.fst).prodMk ((contDiff_fst.snd).mul contDiff_snd)).contDiffOn
      (fun z hz ↦ ⟨hz.1.1, mem_univ _⟩)
  have hi := intervalIntegral_contDiffOn_of_joint F (U ×ˢ univ)
    (hU.prod isOpen_univ) hF 0 1 (by norm_num)
  refine (contDiff_snd.contDiffOn.mul hi).congr fun z _ ↦ ?_
  have h := intervalIntegral.smul_integral_comp_mul_left
    (fun t ↦ familyRate d (z.1, t)) z.2 (a := 0) (b := 1)
  simpa only [familyPhase, familyRate, phaseMap, smul_eq_mul, mul_zero, mul_one, F] using h.symm

/-- A jointly smooth family stays jointly smooth after rephasing by a jointly smooth positive
density. -/
theorem rephaseFamily_contDiffOn [FiniteDimensional ℝ E]
    (d : E → CircleDensity) (f : E × ℝ → V) (U : Set E) (hU : IsOpen U)
    (hrate : ContDiffOn ℝ ∞ (familyRate d) (U ×ˢ univ))
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (rephaseFamily d f) (U ×ˢ univ) := by
  refine hf.comp (fun z hz ↦ ?_) fun _ hz ↦ ⟨hz.1, mem_univ _⟩
  exact (inverseMap_contDiffAt_of_phase d z ((familyPhase_contDiffOn d U hU hrate).contDiffAt
    ((hU.prod isOpen_univ).mem_nhds ⟨hz.1, mem_univ _⟩))).contDiffWithinAt

end NavierStokes.ParametricRephase
