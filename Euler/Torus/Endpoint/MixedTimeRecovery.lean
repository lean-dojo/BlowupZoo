/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointMixedTimeRecovery.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.InstantaneousInverse
public import Euler.Torus.Endpoint.RecoveryAssembly
public import Euler.Torus.Endpoint.StrongWeakAgreement

/-!
# From the mixed solution to a velocity that is continuous in time

A solution `w` of the projected equation in the mixed space is only `L²` in time, and we look for a
representative `g` that is continuous on `[0, T]`. By `TorusEuler.exists_endpointMixedTimeRecovery`,
if `K(t)` is continuous in time, coercive, Lipschitz in the label and bounded, and the source is
continuous, then `g` exists and its primitive vanishes at `0` and `T`. It solves
`ℙ(K(t) g(t)) = c + ℙ ∫₀ᵗ Ω w - ℙ F(t)` at every time, with `c` constant in time.
`Euler.Torus.Endpoint.JointHaarRegularity` applies this to every spatial derivative.

## Motivation

Lemma A.2 of the paper gives the solution `v` of the projected endpoint problem only in the
mixed space, so only square integrable in time. Theorem A.1 claims more: the label velocity is
continuous in time with values in `C^{0,1/2}`, and its primitive vanishes at both ends of the
interval. The second half of the proof of Theorem A.1 (Subsection A.2 of Appendix A) gets
this from the equation (A.9), `ℙ(K v) = c + ℙ J(Ω v) − ℙ L`, which holds at almost every time and
whose right side is continuous in time. Does the mixed solution have a representative that is
continuous in time, satisfies (A.9) at every time, and has zero displacement at both ends?
This module proves it for the mixed solution of the concrete operators. The two end conditions
are the ones that select the initial value of the mean correction in Theorem 4.2.

## The idea

Let `w` be the mixed solution, so `ℛ((K − JΩ) w + F) = 0` with `ℛ = ℙ𝒬`. A field that `ℛ` kills
is orthogonal to all divergence-free fields of mean zero in time. So at almost every time its
Leray projection equals the Leray projection of its time mean, which defines the constant
field `c`. Written out, this is (A.9) at almost every time. Its right side is continuous in
time with values in the divergence-free Hölder fields: the primitive `J(Ω w)` is continuous by
the Cauchy-Schwarz inequality, and `F` is continuous by hypothesis. At each time the operator
`u ↦ ℙ(K(t) u)` on the divergence-free Hölder fields is invertible, with an inverse that is
continuous in time, because `K(t)` is coercive and Lipschitz in the label. Applying the inverse
to the right side gives a continuous curve `g`. At almost every time `g(t)` and the slice of
`w` solve the same equation in `L²`, where the solution is unique by coercivity, so they
agree. Hence `g` represents `w`, and its integral over `[0, T]` vanishes because `w` has mean
zero in time.

## Main results

* **lemma** `TorusEuler.ae_endpointMixedCoefficient_spatialSlice`: if a mixed coefficient acts
  on paths as a bounded measurable coefficient `K(t, a)` that agrees with a curve `K(t)` of
  Hölder matrix fields, then at almost every time the slice of `K w` is `K(t)` applied to the
  slice of `w`.
* **lemma** `TorusEuler.exists_endpointMixedTimeRecovery`: let `T > 0`, let `w` be a mixed field
  fixed by the mixed projection with `ℛ((K − JΩ) w + F) = 0`, let the curve `K(t)` be continuous
  on `[0, T]`, coercive, Lipschitz in the label and bounded, let `F(t)` be continuous and bounded
  on `[0, T]`, and let the mixed coefficient and source have the slices `K(t)` and `F(t)` at
  almost every time. Then there is a curve `g`, continuous on `[0, T]` with values in the
  divergence-free Hölder fields, such that `ℙ(K(t) g(t)) = c + ℙ ∫₀ᵗ Ω w − ℙ F(t)` at every time
  of `[0, T]`, the class of `g(t)` is the slice of `w` at almost every time, the primitive of `g`
  vanishes at `0` and at `T`, and the primitive has the derivative `g(t)` at every time of
  `[0, T]`. Here `c` is the Leray projection of the time mean of `(K − JΩ) w + F`.

## Relations

The fixed-time inverses are `TorusEuler.exists_endpointInstantaneousInverseFamily`. The
equation at almost every time is `TorusEuler.endpointWeakResidualProjected_eq_mean`
(`Euler.Torus.Endpoint.WeakInstantaneous`), and the passage to a continuous representative is
`TorusEuler.exists_endpointTorusContinuousRepresentative`
(`Euler.Torus.Endpoint.RecoveryAssembly`). The mixed operators are identified with the joint
ones by `TorusEuler.endpointStrongMixedLeray_agrees_L2`,
`TorusEuler.endpointMixedToJoint_integration` and the compatibility lemmas of
`Euler.Torus.Endpoint.StrongWeakAgreement`. The recovery theorem is used by
`TorusEuler.exists_endpointSpatialJetTimeRecovery` for every derivative word, by
`Euler.Torus.Endpoint.PhysicalMeanSolve` and `Euler.Torus.Endpoint.PhysicalJetEstimates`, and by
`Euler.Torus.Paper.MeanStatements` for Theorem 4.2.

## What stays open

The mixed solution `w` and its projected equation are hypotheses; they come from
`TorusEuler.exists_endpointStrongMixedSolve_uniform`. The hypotheses on the slices of the
coefficient and of the source are supplied by
`TorusEuler.ae_endpointMixedCoefficient_spatialSlice_of_pathAction` and
`TorusEuler.exists_endpointMixedSource`. The theorem gives continuity in time only; the
smoothness in time is `TorusEuler.exists_endpointSpatialJetTimeRecovery`. No bound for `g` is
stated here.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "C½" => HalfHolder A Vec3
local notation "S" => endpointHalfHolderSolenoidal
local notation "K½" => HalfHolder A (Vec3 →L[ℝ] Vec3)
local notation "timeμ" T => volume.restrict (Ioc (0 : ℝ) T)
local notation "Paths(" T ")" => Lp Vec3 2 (timeμ T)
local notation "Mixed(" T ")" => HalfHolder A Paths(T)
local notation "MixedCoefficient(" T ")" => HalfHolder A (Paths(T) →L[ℝ] Paths(T))

/-- The norm of the divergence-free Hölder fields `S`, as a subspace of the Hölder fields. It is
named here so that instance search finds it at once in this module. -/
local instance mixedTimeSolenoidalNormedGroup : NormedAddCommGroup S := inferInstance
/-- The real normed space structure of the divergence-free Hölder fields `S`, named for the
same reason as `mixedTimeSolenoidalNormedGroup`. -/
local instance mixedTimeSolenoidalNormedSpace : NormedSpace ℝ S := inferInstance

private theorem ae_endpointSpatialSlice_sub_add {T : ℝ}
    (u v w : EndpointTorusL2 T) :
    ∀ᵐ t ∂timeμ T, endpointSpatialSlice (u - v + w) t =
      endpointSpatialSlice u t - endpointSpatialSlice v t + endpointSpatialSlice w t := by
  have huv := Lp.coeFn_sub u v
  have hall := Lp.coeFn_add (u - v) w
  filter_upwards [endpointSpatialSlice_apply_ae (u - v + w), endpointSpatialSlice_apply_ae u,
    endpointSpatialSlice_apply_ae v, endpointSpatialSlice_apply_ae w,
    Measure.ae_ae_of_ae_prod huv, Measure.ae_ae_of_ae_prod hall] with t h₁ hu hv hw hsub hadd
  apply Lp.ext
  filter_upwards [h₁, hu, hv, hw, hsub, hadd,
    Lp.coeFn_sub (endpointSpatialSlice u t) (endpointSpatialSlice v t),
    Lp.coeFn_add (endpointSpatialSlice u t - endpointSpatialSlice v t) (endpointSpatialSlice w t)]
    with a h₁a hua hva hwa hsuba hadda hSub hAdd
  rw [h₁a, hadda, hAdd]
  simp only [Pi.add_apply]
  rw [hsuba, hSub]
  simp only [Pi.sub_apply, hua, hva, hwa]

/-- Compatibility of the mixed coefficient in the instantaneous equation,
when the mixed and fixed-time coefficients represent the same field.

Let `Kjoint (t, a)` be a measurable and essentially bounded field of matrices on the product of
`(0, T]` and the torus that agrees almost everywhere with `K t (a)`, for a curve `K` of Hölder
matrix fields, and let the mixed coefficient `Kmix` act on paths, at almost every label, as
multiplication by `Kjoint`. Then for every mixed field `v` and almost every time `t`, the
spatial slice of the joint class of `Kmix v` is the `L²` multiplication by `K t` applied to the
spatial slice of `v`. This turns the term `K w` of the mixed equation into the term `K(t) w(t)` of
the equation (A.9) at almost every time. The proof passes through the multiplication operator
on the joint `L²` space, `endpointMixedToJoint_mul_of_action`. -/
theorem ae_endpointMixedCoefficient_spatialSlice {T C : ℝ}
    (K : ℝ → K½) (Kjoint : ℝ × A → Vec3 →L[ℝ] Vec3) (Kmix : MixedCoefficient(T))
    (hKjoint : AEStronglyMeasurable Kjoint (endpointTorusMeasure T))
    (hJointBound : ∀ᵐ q ∂endpointTorusMeasure T, ‖Kjoint q‖ ≤ C)
    (hSame : ∀ᵐ q ∂endpointTorusMeasure T, Kjoint q = HalfHolder.eval q.2 (K q.1))
    (hMix : ∀ᵐ a ∂unitTorusMeasure, ∀ f : Paths(T),
      (fun r => HalfHolder.eval a Kmix f r) =ᵐ[timeμ T] fun r => Kjoint (r, a) (f r))
    (v : Mixed(T)) :
    ∀ᵐ t ∂timeμ T, endpointSpatialSlice (endpointMixedToJoint T (Kmix.coefficientMul v)) t =
      endpointWeakCoefficient (K t) (endpointSpatialSlice (endpointMixedToJoint T v) t) := by
  rw [endpointMixedToJoint_mul_of_action Kjoint hKjoint hJointBound Kmix hMix]
  filter_upwards [ae_endpointSpatialSlice_l2Multiplier Kjoint hKjoint hJointBound
    (endpointMixedToJoint T v), Measure.ae_ae_of_ae_prod hSame] with t hSlice hSame
  obtain ⟨hM, hB, hSlice⟩ := hSlice
  rw [hSlice]
  apply Lp.ext
  filter_upwards [endpointL2Multiplier_apply_ae (fun a => Kjoint (t, a)) hM hB
    (endpointSpatialSlice (endpointMixedToJoint T v) t),
    endpointWeakCoefficient_apply_ae (K t) (endpointSpatialSlice (endpointMixedToJoint T v) t),
    hSame] with a ha hb hc
  exact ha.trans ((congrArg (fun B : Vec3 →L[ℝ] Vec3 => B
    (endpointSpatialSlice (endpointMixedToJoint T v) t a)) hc).trans hb.symm)

set_option maxHeartbeats 2400000 in
/-- The mixed solution has a continuous spatial half-Hölder representative on
the full slab. The instantaneous equation recovers the time-independent
solenoidal constant from the mixed residual.

Let `T > 0`. Let `w` be a mixed field that the mixed projection fixes and that solves the
projected equation `ℛ ((Kmix − J Ωmix) w + Fmix) = 0`. Let `K` be a curve of Hölder matrix fields
that is continuous on `[0, T]` and, at each time of `[0, T]`, coercive with a constant `μ > 0`,
Lipschitz in the label with a constant `L` and bounded by `M`. Let `F` be a curve of Hölder
fields that is continuous on `[0, T]` and bounded by `CL`. Assume that at almost every time the
slice of `Kmix w` is `K t` applied to the slice of `w`, and the slice of `Fmix` is `F t`.

Write `c` for the Leray projection of the time mean over `[0, T]` of `(Kmix − J Ωmix) w + Fmix`.
Then there is a curve `g`, continuous on `[0, T]` with values in the divergence-free Hölder
fields, such that: for every `t` of `[0, T]`, `ℙ (K t (g t)) = c + ℙ (∫₀ᵗ Ωmix w) − ℙ (F t)`; at
almost every time the `L²` class of `g t` is the slice of `w`; the primitive of `g` vanishes at
`0` and at `T`; and at every time of `[0, T]` the primitive of `g` has the derivative `g t` within
`[0, T]`.

This is the second half of the proof of Theorem A.1 of the paper: the equation (A.9) at every
time, the continuous representative, and both end conditions. The smoothness theorem
`exists_endpointSpatialJetTimeRecovery` applies it to every derivative word. In the proof the
projected equation gives (A.9) at almost every time, the fixed-time inverses of
`exists_endpointInstantaneousInverseFamily` give a continuous solution of (A.9), and
`exists_endpointTorusContinuousRepresentative` identifies it with `w`. -/
theorem exists_endpointMixedTimeRecovery {T μ L M CL : ℝ} (hT : 0 < T)
    (Kmix Ωmix : MixedCoefficient(T)) (w Fmix : Mixed(T)) (K : ℝ → K½) (F : ℝ → C½)
    (hFixed : endpointStrongMixedLeray T w = w)
    (hProjected : endpointStrongMixedLeray T
      (endpointMixedProductOperator hT.le Kmix Ωmix w + Fmix) = 0)
    (hμ : 0 < μ) (hL : 0 ≤ L) (hK : ContDiffOn ℝ 0 K (Icc 0 T))
    (hLip : ∀ t ∈ Icc 0 T, ∀ a b, ‖HalfHolder.eval a (K t) - HalfHolder.eval b (K t)‖ ≤ L * dist a b)
    (hPos : ∀ t ∈ Icc 0 T, ∀ a v, μ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a (K t) v, v⟫_ℝ)
    (hM : ∀ t ∈ Icc 0 T, ‖(K t).val.1‖ ≤ M)
    (hF : ContinuousOn F (Icc 0 T)) (hFBound : ∀ t ∈ Icc 0 T, ‖F t‖ ≤ CL)
    (hKSlice : ∀ᵐ t ∂timeμ T,
      endpointSpatialSlice (endpointMixedToJoint T (Kmix.coefficientMul w)) t =
        endpointWeakCoefficient (K t) (endpointSpatialSlice (endpointMixedToJoint T w) t))
    (hFSlice : ∀ᵐ t ∂timeμ T,
      endpointSpatialSlice (endpointMixedToJoint T Fmix) t = endpointHalfHolderToL2 (F t)) :
    let Jw := Ωmix.coefficientMul w
    let R := endpointMixedProductOperator hT.le Kmix Ωmix w + Fmix
    let c := endpointStrongSpatialProjection
      (T⁻¹ • HalfHolder.map (endpointPrimitiveEvaluation ⟨T, hT.le, le_rfl⟩) R)
    ∃ g : ℝ → S, ContinuousOn g (Icc 0 T) ∧
      (∀ t : Icc (0 : ℝ) T,
        endpointStrongSpatialProjection ((K t).coefficientMul (g t).val) =
          c + endpointStrongSpatialProjection (HalfHolder.map (endpointPrimitiveEvaluation t) Jw) -
            endpointStrongSpatialProjection (F t)) ∧
      ((fun t => endpointHalfHolderToL2 (g t).val) =ᵐ[timeμ T]
        endpointSpatialSlice (endpointMixedToJoint T w)) ∧
      endpointPrimitive g 0 = 0 ∧ endpointPrimitive g T = 0 ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (endpointPrimitive g) (g t) (Icc 0 T) t) := by
  classical
  intro Jw R c
  let P := endpointStrongSpatialProjection
  let joint := endpointMixedToJoint T
  let Ja : EndpointTorusL2 T := endpointProductPrimitive unitTorusMeasure hT.le (joint Jw)
  let ra : EndpointTorusL2 T := joint R
  -- in the joint space: `w` lies in the constraint space, and the residual is orthogonal to it
  have hFixedWeak : joint w ∈ endpointTorusSpace T := by
    rw [← hFixed]
    exact endpointStrongMixedLeray_mem_weak hT w
  let u : endpointTorusSpace T := ⟨joint w, hFixedWeak⟩
  have hra : ra = joint (Kmix.coefficientMul w) - Ja + joint Fmix := by
    change joint ((Kmix.coefficientMul w -
      endpointMixedIntegration hT.le (Ωmix.coefficientMul w)) + Fmix) = _
    rw [map_add, map_sub, endpointMixedToJoint_integration hT.le]
  have hrZero : endpointJointConstraintProjection T ra = 0 := by
    rw [← endpointStrongMixedLeray_agrees_L2 hT, hProjected, map_zero]
  have hrTest (z : endpointTorusSpace T) : ⟪ra, (z : EndpointTorusL2 T)⟫_ℝ = 0 := by
    let : CompleteSpace (endpointTorusSpace T) := (isClosed_endpointTorusSpace T).completeSpace_coe
    have hp : ⟪endpointJointConstraintProjection T ra, (z : EndpointTorusL2 T)⟫_ℝ =
        ⟪ra, (z : EndpointTorusL2 T)⟫_ℝ :=
      (endpointTorusSpace T).inner_orthogonalProjectionOnto_eq_of_mem_right z _
    rw [hrZero, inner_zero_left] at hp
    exact hp.symm
  -- the primitive `∫₀ᵗ Ω w` as a curve of Hölder fields, continuous and bounded on `[0, T]`
  let J (t : ℝ) : C½ :=
    if ht : t ∈ Icc 0 T then HalfHolder.map (endpointPrimitiveEvaluation ⟨t, ht⟩) Jw else 0
  have hJ (t : Icc (0 : ℝ) T) : J t = HalfHolder.map (endpointPrimitiveEvaluation t) Jw := by
    simp only [J, dite_eq_left t.property]
  let post : (Paths(T) →L[ℝ] Vec3) →L[ℝ] (Mixed(T) →L[ℝ] C½) := HalfHolder.postcomp
  have ⟨hJc, hJB⟩ :=
    endpointMixedPrimitive_continuousOn_and_bound (T := T) (JΩ := J) post Jw hJ
  -- the equation (A.9) at almost every time, for the slices of `w`
  have hWeak : ∀ᵐ t ∂timeμ T,
      endpointWeakSpatialProjection (endpointWeakCoefficient (K t) (endpointSpatialSlice (joint w) t)) =
        endpointSolenoidalEmbedding (c + P (J t) - P (F t)) := by
    have hsl := ae_endpointSpatialSlice_sub_add (joint (Kmix.coefficientMul w)) Ja (joint Fmix)
    rw [← hra] at hsl
    have hmean := endpointWeakResidualProjected_eq_mean hT ra hrTest
    have hJa := endpointMixedProjectedPrimitive_compat hT.le P
      endpointStrongSpatialProjection_agrees_weak Jw
    have hma := endpointMixedResidual_projectedMean_compat hT.le P
      endpointStrongSpatialProjection_agrees_weak R
    filter_upwards [hsl, hmean, hJa, hKSlice, hFSlice] with t hsl hmean hJa hKs hFs
    obtain ⟨ht, hJa⟩ := hJa
    rw [hsl, map_add, map_sub, hKs, hJa, hFs, endpointStrongSpatialProjection_agrees_weak,
      hma] at hmean
    rw [hJ ⟨t, ht⟩, map_sub, map_add]
    let x := endpointWeakSpatialProjection
      (endpointWeakCoefficient (K t) (endpointSpatialSlice (joint w) t))
    let y := endpointSolenoidalEmbedding (P (HalfHolder.map (endpointPrimitiveEvaluation ⟨t, ht⟩) Jw))
    let z := endpointSolenoidalEmbedding (P (F t))
    change x - y + z = endpointSolenoidalEmbedding c at hmean
    change x = endpointSolenoidalEmbedding c + y - z
    calc
      _ = (x - y + z) + y - z := by abel
      _ = _ := by rw [hmean]
  -- the fixed-time inverses, and the continuous representative that solves (A.9) at every time
  obtain ⟨C, _, e, he, hE, hEc⟩ :=
    exists_endpointInstantaneousInverseFamily hμ hL hK hLip hPos hM
  have hBudget : 0 ≤ C * (4 + μ⁻¹ + M + L) ^ 145 := by
    exact (norm_nonneg ((e 0).symm : S →L[ℝ] S)).trans (hE 0 ⟨le_rfl, hT.le⟩)
  obtain ⟨g, hgc, hEq, hRep, _, hStart, hFinish, hDeriv⟩ :=
    exists_endpointTorusContinuousRepresentative hT u P endpointStrongSpatialProjection_agrees_weak
      K hμ hPos e he hEc.continuousOn c hJc hF hBudget hE hJB hFBound hWeak
  refine ⟨g, hgc, ?_, hRep, hStart, hFinish, hDeriv⟩
  intro t
  rw [← he t t.property, hEq t t.property, hJ t]

end

end TorusEuler
