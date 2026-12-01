/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointSmoothSlices.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.Space
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Divergence-free weakly and divergence-free at every point, for smooth periodic fields

For a smooth periodic field, being orthogonal to the gradient of every smooth periodic potential is
the same as having divergence zero at every point.
`TorusEuler.endpointTorusGradientPairing_iff_divergence_free` proves it for a field `g` on the torus
with a smooth lift `v`: `∫ ⟪∇p, g⟫ = 0` for every such `p` if and only if `div v = 0` everywhere.
The proof integrates by parts over the centered cube
(`TorusEuler.integral_gradient_pair_centeredCell`) and tests with `p = div v`.
`Euler.Torus.Endpoint.PhysicalMeanSolve` uses the equivalence to get `div v = 0` for its label
velocity.

## Motivation

The endpoint problem (4.9) of the paper asks for a displacement with `divₐ z = 0`, and
Appendix A works with the Leray projection `ℙ` on fields that are only square integrable. In
`L²` the condition can only be stated weakly: the field is orthogonal to the gradient of every
smooth periodic potential. Does a smooth field that is divergence-free in this weak sense have
divergence zero at every point, and conversely? This module proves that it does, by
integration by parts over the period cell. The solve needs the direction from weak to
pointwise, to return a label velocity with `div v = 0` at every point; the other direction puts
smooth divergence-free fields into the weak spaces.

## The idea

For a periodic field `v` of class `C¹` the integral of `div v` over the centered cube
`[-1/2, 1/2]³` is zero. By the divergence theorem on the cube it is a sum over the three
coordinates of the difference of the integrals of `vᵢ` over two opposite faces, and these two
integrals agree because the faces differ by a lattice translation. Applied to `p v` for a
periodic scalar `p` of class `C¹`, with `div (p v) = ∇p·v + p div v`, this gives
`∫ ∇p·v = -∫ p div v`. If `div v = 0`, the left side vanishes for every `p`. Conversely let `v`
be smooth and let the left side vanish for every smooth periodic `p`. Then `p = div v` is an
admissible potential, so `∫ (div v)² = 0`, and since `div v` is continuous it vanishes at
every point.

## Main results

* **lemma** `TorusEuler.integral_divergence_centeredCell_eq_zero`: for a periodic field `v` on
  `ℝ³` of class `C¹`, the integral of `div v` over the centered cube is zero.
* **lemma** `TorusEuler.integral_gradient_pair_centeredCell`: for periodic `p` and `v` of class
  `C¹`, `∫ ⟪∇p, v⟫ = -∫ p * div v` over the centered cube.
* **lemma** `TorusEuler.endpointTorusGradientPairing_eq_zero_of_divergence_free`: a field on the
  torus whose lift is of class `C¹` with divergence zero at every point is orthogonal to the
  gradient of every smooth periodic potential.
* **lemma** `TorusEuler.endpointTorusGradientPairing_iff_divergence_free`: for a field on the
  torus with a smooth lift `v`, orthogonality to all such gradients holds if and only if
  `div v = 0` at every point.

## Relations

The potentials `TorusEuler.EndpointSmoothPotential` and their gradients
`TorusEuler.endpointPotentialGradient` are defined in `Euler.Torus.Endpoint.Space`, and the
integral over the torus is the integral over the cube by
`TorusEuler.torusIntegral_eq_centeredCell` (`Euler.Torus.Fourier.TorusFourier`). On a box the
divergence theorem is Mathlib's
`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`.
The equivalence is used by `TorusEuler.divergence_endpointPhysicalLabelVelocity`
(`Euler.Torus.Endpoint.PhysicalMeanSolve`) for the label velocity of the mean correction, in
`Euler.Torus.Fourier.TruncatedParentAdmissibility` and
`Euler.Torus.Fourier.TruncatedParentPoissonPressure` for a truncated parent, and in
`Euler.Torus.Limit.PeriodicEulerPressurePoisson`. The integration by parts is used in
`Euler.Torus.Limit.PeriodicEulerLimit` and in `Euler.Torus.Limit.PeriodicEnergyCancellation`,
where it removes the pressure from the energy identity of the uniqueness theorem. The first of
the four lemmas is used in `Euler.Torus.Fourier.PressureHessianMultiplier`, and the third in
`Euler.Torus.Endpoint.PeriodicLerayReal`.

## What stays open

The equivalence is for fields with a smooth lift: the converse direction uses `div v` itself
as a test potential. For fields that are only square integrable the weak condition is the
definition of divergence-free (`TorusEuler.endpointSpatialSolenoidal`), and nothing more is
claimed.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

private theorem centeredCell_eq_preimage_box :
    centeredCell = WithLp.ofLp ⁻¹' Icc (fun _ : Fin 3 => -(1 / 2 : ℝ)) (fun _ => 1 / 2) := by
  ext x
  constructor
  · intro hx
    exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩
  · intro hx i
    exact ⟨hx.1 i, hx.2 i⟩

private theorem continuous_divergence_of_contDiff {v : Vec3 → Vec3} (hv : ContDiff ℝ 1 v) :
    Continuous (divergence v) := by
  have hv' : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by simp)
  unfold divergence
  exact continuous_finsetSum _ fun i _ =>
    (PiLp.continuous_apply 2 _ i).comp (hv'.clm_apply continuous_const)

/-- The divergence of a continuously differentiable periodic field has zero cell integral.

For a field `v` on `ℝ³` of class `C¹` that is invariant under the translations of `ℤ³`, the
integral of `div v` over the centered cube `[-1/2, 1/2]³` is zero. The integration by parts
`integral_gradient_pair_centeredCell` follows from it. The proof applies the divergence theorem
on the cube; the integrals of a component over two opposite faces agree because the faces
differ by a lattice vector. -/
theorem integral_divergence_centeredCell_eq_zero {v : Vec3 → Vec3}
    (hv : ContDiff ℝ 1 v) (hp : SpatiallyPeriodic v) :
    (∫ x in centeredCell, divergence v x) = 0 := by
  -- the field in the coordinates of the box `[a, b]`, with its derivative
  let e : Vec3 ≃L[ℝ] (Fin 3 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let a : Fin 3 → ℝ := fun _ => -(1 / 2)
  let b : Fin 3 → ℝ := fun _ => 1 / 2
  let V : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y => e (v (e.symm y))
  let D : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fun y =>
    (e : Vec3 →L[ℝ] (Fin 3 → ℝ)).comp
      ((fderiv ℝ v (e.symm y)).comp (e.symm : (Fin 3 → ℝ) →L[ℝ] Vec3))
  have hD (y : Fin 3 → ℝ) : HasFDerivAt V (D y) y :=
    e.hasFDerivAt.comp y (((hv.differentiable (by simp) (e.symm y)).hasFDerivAt).comp y
      e.symm.hasFDerivAt)
  -- the trace of the derivative is the divergence
  have htrace (y : Fin 3 → ℝ) :
      (∑ i : Fin 3, D y (Pi.single i 1) i) = divergence v (e.symm y) := by
    unfold divergence
    apply Finset.sum_congr rfl
    intro i _
    have he : e.symm (Pi.single i 1) = EuclideanSpace.single i (1 : ℝ) := by
      change e.symm (e (EuclideanSpace.single i (1 : ℝ))) = EuclideanSpace.single i 1
      exact e.symm_apply_apply _
    change (fderiv ℝ v (e.symm y) (e.symm (Pi.single i 1))) i = _
    rw [he]
  have hint : IntegrableOn (fun y => ∑ i : Fin 3, D y (Pi.single i 1) i) (Icc a b) := by
    simp_rw [htrace]
    exact (((continuous_divergence_of_contDiff hv).comp e.symm.continuous).continuousOn).integrableOn_compact
      isCompact_Icc
  -- periodicity: the component `i` takes the same values on the two faces normal to `i`
  have hface (i : Fin 3) (y : Fin 2 → ℝ) :
      V (i.insertNth (b i) y) i = V (i.insertNth (a i) y) i := by
    have hshift : e.symm (i.insertNth (b i) y) =
        e.symm (i.insertNth (a i) y) + latticeVector (Pi.single i 1) := by
      apply PiLp.ext
      intro j
      change (i.insertNth (b i) y : Fin 3 → ℝ) j =
        (i.insertNth (a i) y : Fin 3 → ℝ) j + ((Pi.single i 1 : Fin 3 → ℤ) j : ℝ)
      by_cases hij : j = i
      · subst j
        norm_num [a, b]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        simp
    change (v (e.symm (i.insertNth (b i) y))) i = (v (e.symm (i.insertNth (a i) y))) i
    rw [hshift, hp]
  have hpres : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  have hcell : e ⁻¹' Icc a b = centeredCell := centeredCell_eq_preimage_box.symm
  -- the divergence theorem on the box; the face terms cancel in pairs
  calc
    (∫ x in centeredCell, divergence v x) = ∫ y in Icc a b, divergence v (e.symm y) := by
      rw [← hpres.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding, hcell]
      simp only [e.symm_apply_apply]
    _ = ∫ y in Icc a b, ∑ i : Fin 3, D y (Pi.single i 1) i := by simp_rw [htrace]
    _ = 0 := by
      rw [integral_divergence_of_hasFDerivAt_off_countable a b (fun i => by norm_num [a, b]) V D
        ∅ Set.countable_empty
        ((e.continuous.comp (hv.continuous.comp e.symm.continuous)).continuousOn)
        (fun y _ => hD y) hint]
      exact Finset.sum_eq_zero (fun i _ => by simp_rw [hface, sub_self])

private theorem divergence_smul {p : Vec3 → ℝ} {v : Vec3 → Vec3} {x : Vec3}
    (hp : DifferentiableAt ℝ p x) (hv : DifferentiableAt ℝ v x) :
    divergence (fun y => p y • v y) x = ⟪gradient p x, v x⟫_ℝ + p x * divergence v x := by
  have hbasis : (∑ i : Fin 3, (v x) i • EuclideanSpace.single i (1 : ℝ)) = v x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (v x)
  have hsum : (∑ i : Fin 3, fderiv ℝ p x (EuclideanSpace.single i 1) * (v x) i) =
      fderiv ℝ p x (v x) := by
    conv_rhs => rw [← hbasis, map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
  unfold divergence
  rw [fderiv_fun_smul hp hv, inner_gradient_left, Finset.mul_sum]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, hsum, add_comm]

/-- Periodic integration by parts for the divergence of the Euclidean lift.

For a scalar `p` and a field `v` on `ℝ³`, both of class `C¹` and periodic,
`∫ ⟪∇p, v⟫ = -∫ p * div v` over the centered cube. The weak and the pointwise forms of the
divergence condition are compared with it, and `Euler.Torus.Limit.PeriodicEnergyCancellation`
uses it to remove the pressure from an energy identity. The proof applies
`integral_divergence_centeredCell_eq_zero` to `p v` and the product rule
`div (p v) = ⟪∇p, v⟫ + p * div v`. -/
theorem integral_gradient_pair_centeredCell {p : Vec3 → ℝ} {v : Vec3 → Vec3}
    (hp : ContDiff ℝ 1 p) (hv : ContDiff ℝ 1 v)
    (hpp : SpatiallyPeriodic p) (hvp : SpatiallyPeriodic v) :
    (∫ x in centeredCell, ⟪gradient p x, v x⟫_ℝ) =
      -(∫ x in centeredCell, p x * divergence v x) := by
  have hcell : IsCompact centeredCell := by
    rw [centeredCell_eq_preimage_box]
    exact (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isCompact_preimage.mpr isCompact_Icc
  have hgrad : Continuous (gradient p) := (InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp
    (hp.continuous_fderiv (by simp))
  have hpair : IntegrableOn (fun x => ⟪gradient p x, v x⟫_ℝ) centeredCell :=
    (hgrad.inner hv.continuous).continuousOn.integrableOn_compact hcell
  have hprod : IntegrableOn (fun x => p x * divergence v x) centeredCell :=
    (hp.continuous.mul (continuous_divergence_of_contDiff hv)).continuousOn.integrableOn_compact hcell
  have hperiodic : SpatiallyPeriodic (fun x => p x • v x) := by
    intro n x
    change p (x + latticeVector n) • v (x + latticeVector n) = p x • v x
    rw [hpp n x, hvp n x]
  have hpoint (x : Vec3) := divergence_smul (hp.differentiable (by simp) x)
    (hv.differentiable (by simp) x)
  have hzero := integral_divergence_centeredCell_eq_zero (hp.smul hv) hperiodic
  change (∫ x in centeredCell, divergence (fun y => p y • v y) x) = 0 at hzero
  simp_rw [hpoint] at hzero
  rw [integral_add hpair hprod] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-- A torus field with a continuously differentiable divergence-free lift annihilates smooth
gradients.

Let `g` be a field on the torus whose lift `v` to `ℝ³` is of class `C¹` with `div v = 0` at
every point. Then for every smooth periodic potential `p` the integral over the torus of
`⟪∇p, g⟫` is zero: `g` is divergence-free in the weak sense.
`Euler.Torus.Endpoint.PeriodicLerayReal` uses it to show that the transverse Fourier modes are
weakly divergence-free. The proof is the integration by parts
`integral_gradient_pair_centeredCell`. -/
theorem endpointTorusGradientPairing_eq_zero_of_divergence_free
    {g : UnitAddTorus (Fin 3) → Vec3} {v : Vec3 → Vec3} (hv : ContDiff ℝ 1 v)
    (hrep : ∀ x, g (toUnitTorus x) = v x) (hdiv : ∀ x, divergence v x = 0)
    (p : EndpointSmoothPotential) :
    (∫ a, ⟪endpointPotentialGradient p a, g a⟫_ℝ ∂unitTorusMeasure) = 0 := by
  have hvp : SpatiallyPeriodic v := by
    intro n x
    rw [← hrep, ← hrep, (toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩]
  rw [torusIntegral_eq_centeredCell]
  simp only [endpointPotentialGradient_toUnitTorus, hrep]
  rw [integral_gradient_pair_centeredCell (p.smooth.of_le (by simp)) hv p.periodic hvp]
  simp only [hdiv, mul_zero, integral_zero, neg_zero]

private theorem contDiff_divergence {v : Vec3 → Vec3} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (divergence v) := by
  unfold divergence
  apply ContDiff.sum
  intro i _
  exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).contDiff.comp
    ((hv.contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const))

private theorem spatiallyPeriodic_divergence {v : Vec3 → Vec3} (hv : Differentiable ℝ v)
    (hvp : SpatiallyPeriodic v) : SpatiallyPeriodic (divergence v) := by
  intro n x
  let a := latticeVector n
  have h := (hv (x + a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)
  have hvEq : (fun y => v (y + a)) = v := funext (hvp n)
  change HasFDerivAt (fun y => v (y + a)) _ x at h
  rw [hvEq, ContinuousLinearMap.comp_id] at h
  have hderiv : fderiv ℝ v (x + latticeVector n) = fderiv ℝ v x := h.fderiv.symm
  simp only [divergence, hderiv]

/-- For a smooth lift, annihilating all smooth gradients is equivalent to pointwise vanishing
of its divergence.

Let `g` be a field on the torus with a smooth lift `v` to `ℝ³`. Then the integral over the
torus of `⟪∇p, g⟫` vanishes for every smooth periodic potential `p` if and only if
`div v = 0` at every point of `ℝ³`. The mean solve uses the direction from left to right: its
label velocity lies in the weakly divergence-free Hölder fields, and this gives `div v = 0`
pointwise (`divergence_endpointPhysicalLabelVelocity`). For that direction the proof takes
`p = div v`, so that the integration by parts gives `∫ (div v)² = 0`, and concludes by
continuity. -/
theorem endpointTorusGradientPairing_iff_divergence_free
    {g : UnitAddTorus (Fin 3) → Vec3} {v : Vec3 → Vec3} (hv : ContDiff ℝ ∞ v)
    (hrep : ∀ x, g (toUnitTorus x) = v x) :
    (∀ p : EndpointSmoothPotential,
      (∫ a, ⟪endpointPotentialGradient p a, g a⟫_ℝ ∂unitTorusMeasure) = 0) ↔
    ∀ x, divergence v x = 0 := by
  refine ⟨fun h => ?_, fun hdiv p =>
    endpointTorusGradientPairing_eq_zero_of_divergence_free (hv.of_le (by simp)) hrep hdiv p⟩
  have hvp : SpatiallyPeriodic v := by
    intro n x
    rw [← hrep, ← hrep, (toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩]
  let p : EndpointSmoothPotential :=
    ⟨divergence v, contDiff_divergence hv, spatiallyPeriodic_divergence (hv.differentiable (by simp)) hvp⟩
  obtain ⟨q, hq, _⟩ := p.periodic.existsUnique_torusFunction
  have hqc : Continuous q := isOpenQuotientMap_toUnitTorus.continuous_comp_iff.mp (by
    change Continuous (fun x => q (toUnitTorus x))
    simp only [hq]
    exact p.smooth.continuous)
  have hpair := h p
  rw [torusIntegral_eq_centeredCell] at hpair
  simp only [endpointPotentialGradient_toUnitTorus, hrep] at hpair
  have hparts := integral_gradient_pair_centeredCell (p.smooth.of_le (by simp)) (hv.of_le (by simp))
    p.periodic hvp
  rw [hpair, zero_eq_neg] at hparts
  have hsq : (∫ a, (q a) ^ 2 ∂unitTorusMeasure) = 0 := by
    rw [torusIntegral_eq_centeredCell]
    simpa only [hq, p, sq] using hparts
  have hInt : Integrable (fun a => (q a) ^ 2) unitTorusMeasure := by
    rw [← integrableOn_univ]
    exact (hqc.pow 2).continuousOn.integrableOn_compact isCompact_univ
  have hae := (integral_eq_zero_iff_of_nonneg (fun a => sq_nonneg (q a)) hInt).mp hsq
  have heq : (fun a => (q a) ^ 2) = (0 : UnitAddTorus (Fin 3) → ℝ) :=
    (Continuous.ae_eq_iff_eq unitTorusMeasure (hqc.pow 2) continuous_const).mp hae
  intro x
  have hx : (divergence v x) ^ 2 = 0 := by
    simpa only [hq, p, Pi.zero_apply] using congrFun heq (toUnitTorus x)
  exact sq_eq_zero_iff.mp hx

end TorusEuler
