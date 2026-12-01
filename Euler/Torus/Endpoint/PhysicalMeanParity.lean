/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointPhysicalMeanParity.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.SmoothSlices
public import Euler.Torus.Flow.ParentResidualEstimates
public import Euler.Torus.Flow.PeriodicLift
public import Euler.Torus.Flow.Piola
public import Euler.Torus.Fourier.HolderTail
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# The mean correction can be taken odd in the label

When the coefficients `F`, `G`, `M` of the mean equation are even in space and the force is odd, the
odd parts of `v`, `Z`, `B` and the even part of the pressure `q` of a solution solve the equation
again. `TorusEuler.endpointPhysicalMean_reflectionSelection` proves this, with smoothness,
periodicity, the mean zero of `q`, `div v = 0` and `Z 0 = Z T = 0` kept. By
`TorusEuler.hierarchyFiniteLabelNorm_endpointParityPart_le` the weighted norms do not grow, and
`Euler.Torus.Hierarchy.PhysicalSolvers` uses both to make the mean correction odd.

## Motivation

Can the mean correction of the endpoint problem be chosen odd under the reflection `a ↦ -a`, at
no cost in the estimates? The solution of Theorem 1.1 of the paper is odd, so every correction of
the expansion must be odd. The paper notes in Section 5.5 that the expansion is symmetric under
the reflection when the parent is odd. This module gives that symmetry for the mean equation
(5.11): the outputs of the solve are replaced by their parts of the right parity.

## The idea

For an odd parent the deformation `DₐX`, its inverse and `M = (∇U) ∘ X` are even in the label,
and the force is odd. The reflection then maps a solution `(v, Z, B, q)` of the mean equation to
another solution, with `v`, `Z` and `B` changing sign and `q` unchanged. The equation and its
side conditions are linear, so the half sum of the two solutions is a solution: the odd parts
of `v`, `Z` and `B` with the even part of `q`. Smoothness, periodicity, the mean zero of the
pressure, `div v = 0` and the two end conditions `Z 0 = Z T = 0` pass to these parts. Taking a
part of a field does not increase any weighted norm: a label derivative of order `m` of the part
is the part of the derivative for the sign multiplied by `(-1)^m`, and a half sum of two values
does not exceed a common bound for a supremum or for a Hölder quotient. So the estimate of
Proposition 5.2 holds for the odd mean with the same constants.

## Main results

* **definition** `TorusEuler.endpointParityPart`: the field `x ↦ (f x + sign • f (-x)) / 2`. For
  `sign = -1` it is the odd part of `f`, for `sign = 1` the even part.
* **definition** `TorusEuler.endpointTimeParityPart`: the same part at each time.
* **all** `TorusEuler.endpointPhysicalMean_reflectionSelection`: let `T > 0`, let `F`, `G` and
  `M` be even in space at every time of `[0, T]`, and let the force be odd. For every
  `(v, Z, B, q)` that is smooth on `[0, T] × ℝ³` and periodic, with `q` of mean zero,
  `Z 0 = Z T = 0`, `B = F v`, `∂ₜZ = v`, `div v = 0` and `∂ₜB + M B + Gᵀ ∇q = force`, the odd
  parts of `v`, `Z` and `B` and the even part of `q` have all these properties, and they are odd,
  respectively even, at every time.
* **lemma** `TorusEuler.hierarchyFiniteLabelNorm_endpointParityPart_le`: for a family of smooth
  fields with bounded jet values and `|sign| ≤ 1`, the weighted norm of order `n` of the parts,
  with suprema or with Hölder quotients, is at most that of the fields.
* **lemma** `TorusEuler.hierarchyLabelJetValues_endpointParityPart_le`: the same for the term of
  one derivative word.
* **lemma** `TorusEuler.contDiff_spatialSlice`: a time slice of a field that is smooth on
  `[0, T] × ℝ³` is smooth in space.

## Relations

The module uses `TorusEuler.divergence_eq_trace_fderiv` (`Euler.Torus.Flow.Piola`),
`TorusEuler.spatialDerivativeWord_eq_iteratedFDeriv` (`Euler.Torus.Hierarchy.PhaseJetBounds`)
and `TorusEuler.phaseOperatorWord_hierarchyLabelDirection_eq_smul`
(`Euler.Torus.Flow.ParentResidualEstimates`). The solver of the expansion,
`TorusEuler.HierarchyTwistedProfile.exists_meanResult` in `Euler.Torus.Hierarchy.PhysicalSolvers`,
applies `endpointPhysicalMean_reflectionSelection` to the output of
`TorusEuler.exists_endpointPhysicalForcedMean_withRecovery` when the coefficients are even and
the source is odd, and `hierarchyFiniteLabelNorm_endpointParityPart_le` transfers the bound of
`TorusEuler.exists_endpointPhysicalRecoveredMean_parentBound` to the odd mean.
`Euler.Torus.Terminal.MeanTimeReadout` uses the same lemmas for the time derivatives of the
mean. `contDiff_spatialSlice` is used in `Euler.Torus.Hierarchy.PhysicalPressureBounds`,
`Euler.Torus.Induction.StagePressureBounds`, `Euler.Torus.Paper.GenericPhysicalPressure` and
`Euler.Torus.Paper.PhysicalCutoff`.

## What stays open

The evenness of the three coefficients and the oddness of the force are hypotheses. The
coefficients of an odd parent are even
(`TorusEuler.HierarchyTwistedProfile.ParentGeometry.meanEven`,
`Euler.Torus.Hierarchy.ParentGeometry`). The module does not prove that the solution returned
by the solve is itself odd, which would follow from its uniqueness; it only produces an odd
solution from it.
-/

@[expose] public section

open ContinuousLinearMap MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "TimeSlab(" T ")" => Icc (0 : ℝ) T
local notation "LiftSlab(" T ")" => (Set.prod (TimeSlab(T)) (univ : Set Vec3))

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The reflection projection with sign `-1` for vectors and `1` for pressure.

It is the field `x ↦ (f x + sign • f (-x)) / 2`: the odd part of `f` for `sign = -1` and the
even part for `sign = 1`. The expansion uses it to make the mean correction odd and its
pressure even. -/
def endpointParityPart (sign : ℝ) (f : Vec3 → E) (x : Vec3) : E :=
  (1 / 2 : ℝ) • (f x + sign • f (-x))

/-- The parity part of a field that depends on time, taken in space at each time. It is used for
the label velocity, the displacement, the mean and the pressure of the mean equation. -/
def endpointTimeParityPart (sign : ℝ) (f : ℝ → Vec3 → E) (t : ℝ) : Vec3 → E :=
  endpointParityPart sign (f t)

/-- The part for the sign `-1` is an odd function. -/
theorem odd_endpointParityPart (f : Vec3 → E) : Function.Odd (endpointParityPart (-1) f) := by
  intro x
  simp only [endpointParityPart, neg_neg, neg_one_smul, ← smul_neg]
  congr 1
  abel

/-- The part for the sign `1` is an even function. -/
theorem even_endpointParityPart (f : Vec3 → E) : Function.Even (endpointParityPart 1 f) := by
  intro x
  simp only [endpointParityPart, neg_neg, one_smul, add_comm]

/-- The parity part of a periodic field is periodic, for every sign. -/
theorem spatiallyPeriodic_endpointParityPart {f : Vec3 → E} (hf : SpatiallyPeriodic f)
    (sign : ℝ) : SpatiallyPeriodic (endpointParityPart sign f) := by
  intro n x
  rw [endpointParityPart, endpointParityPart, hf n x, neg_add_rev,
    add_comm (-latticeVector n), ← latticeVector_neg, hf (-n) (-x)]

private theorem contDiffOn_endpointReflectedLift {T : ℝ} {f : ℝ → Vec3 → E}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) LiftSlab(T)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => f z.1 (-z.2)) LiftSlab(T) :=
  hf.comp (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn
    (fun _ hz => ⟨hz.1, mem_univ _⟩)

/-- The parity part of a field that is smooth on the closed slab `[0, T] × Vec3` is smooth on
that slab. -/
theorem contDiffOn_endpointTimeParityPart {T : ℝ} {f : ℝ → Vec3 → E}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) LiftSlab(T)) (sign : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (endpointTimeParityPart sign f)) LiftSlab(T) :=
  (hf.add ((contDiffOn_endpointReflectedLift hf).const_smul sign)).const_smul (1 / 2 : ℝ)

/-- If `f` has the time derivatives `a` at `x` and `b` at `-x`, within `[0, T]`, then its parity
part has the time derivative `(a + sign • b) / 2` at `x`. -/
theorem hasDerivWithinAt_endpointTimeParityPart {T t : ℝ} {f : ℝ → Vec3 → E}
    {x : Vec3} {a b : E} (sign : ℝ)
    (hx : HasDerivWithinAt (fun r => f r x) a TimeSlab(T) t)
    (hneg : HasDerivWithinAt (fun r => f r (-x)) b TimeSlab(T) t) :
    HasDerivWithinAt (fun r => endpointTimeParityPart sign f r x)
      ((1 / 2 : ℝ) • (a + sign • b)) TimeSlab(T) t :=
  (hx.add (hneg.const_smul sign)).const_smul (1 / 2 : ℝ)

private theorem hasFDerivAt_endpointParityPart {f : Vec3 → E} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hneg : DifferentiableAt ℝ f (-x)) (sign : ℝ) :
    HasFDerivAt (endpointParityPart sign f)
      ((1 / 2 : ℝ) • (fderiv ℝ f x + (-sign) • fderiv ℝ f (-x))) x := by
  have hR : HasFDerivAt (fun y => f (-y)) (-fderiv ℝ f (-x)) x := by
    have h := hneg.hasFDerivAt.comp x (hasFDerivAt_id x).neg
    refine h.congr_fderiv ?_
    ext z
    simp
  have h := (hf.hasFDerivAt.add (hR.const_smul sign)).const_smul (1 / 2 : ℝ)
  exact h.congr_fderiv (by rw [smul_neg, neg_smul])

private theorem divergence_endpointOddPart {f : Vec3 → Vec3} {x : Vec3}
    (hf : Differentiable ℝ f) :
    divergence (endpointParityPart (-1) f) x =
      (1 / 2 : ℝ) * (divergence f x + divergence f (-x)) := by
  rw [divergence_eq_trace_fderiv, divergence_eq_trace_fderiv, divergence_eq_trace_fderiv,
    (hasFDerivAt_endpointParityPart (hf x) (hf (-x)) (-1)).fderiv, neg_neg, one_smul]
  change LinearMap.trace ℝ Vec3 ((1 / 2 : ℝ) •
    ((fderiv ℝ f x).toLinearMap + (fderiv ℝ f (-x)).toLinearMap)) = _
  simp only [map_smul, map_add, smul_eq_mul]

/-- The gradient of the even part of a differentiable scalar function at `x` is half the
difference of the gradients at `x` and at `-x`: the gradient of an even function is odd. -/
theorem gradient_endpointEvenPart {f : Vec3 → ℝ} {x : Vec3}
    (hf : Differentiable ℝ f) :
    gradient (endpointParityPart 1 f) x =
      (1 / 2 : ℝ) • (gradient f x - gradient f (-x)) := by
  rw [gradient, (hasFDerivAt_endpointParityPart (hf x) (hf (-x)) 1).fderiv]
  simp [gradient, sub_eq_add_neg]

/-- The parity part of a function of class `C^m` is of class `C^m`. -/
theorem contDiff_endpointParityPart {m : WithTop ℕ∞} {f : Vec3 → E}
    (hf : ContDiff ℝ m f) (sign : ℝ) : ContDiff ℝ m (endpointParityPart sign f) :=
  (hf.add ((hf.comp contDiff_id.neg).const_smul sign)).const_smul (1 / 2 : ℝ)

/-- The derivative of order `m` of the parity part of `f` at `x` is the half sum of the
derivative of `f` at `x` and of `sign * (-1) ^ m` times the derivative of `f` at `-x`: each
derivative of the reflected function contributes one sign. -/
theorem iteratedFDeriv_endpointParityPart {m : ℕ} {f : Vec3 → E} (hf : ContDiff ℝ m f)
    (sign : ℝ) (x : Vec3) :
    iteratedFDeriv ℝ m (endpointParityPart sign f) x =
      (1 / 2 : ℝ) • (iteratedFDeriv ℝ m f x +
        (sign * (-1 : ℝ) ^ m) • iteratedFDeriv ℝ m f (-x)) := by
  have hn : ContDiff ℝ m (fun y => f (-y)) := hf.comp contDiff_id.neg
  have hderiv := congrFun (iteratedFDeriv_comp_const_smul (-1 : ℝ) hf) x
  simp only [neg_one_smul] at hderiv
  unfold endpointParityPart
  rw [iteratedFDeriv_const_smul_apply' (hf.add (hn.const_smul sign)).contDiffAt,
    fun_iteratedFDeriv_add_apply hf.contDiffAt (hn.const_smul sign).contDiffAt,
    iteratedFDeriv_const_smul_apply' hn.contDiffAt, hderiv, smul_smul]

private theorem norm_endpointParityAverage_le {a b : E} {sign D : ℝ}
    (hsign : |sign| ≤ 1) (ha : ‖a‖ ≤ D) (hb : ‖b‖ ≤ D) :
    ‖(1 / 2 : ℝ) • (a + sign • b)‖ ≤ D := by
  have hscale : ‖sign • b‖ ≤ D := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hsign (norm_nonneg b)).trans (by simpa using hb)
  calc
    _ = (1 / 2 : ℝ) * ‖a + sign • b‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * (D + D) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ha hscale)) (by norm_num)
    _ = D := by ring

/-- A bound for the supremum of `f` is a bound for its parity part, when `|sign| ≤ 1`. -/
theorem norm_endpointParityPart_le {f : Vec3 → E} {sign D : ℝ}
    (hsign : |sign| ≤ 1) (hf : ∀ x, ‖f x‖ ≤ D) (x : Vec3) :
    ‖endpointParityPart sign f x‖ ≤ D :=
  norm_endpointParityAverage_le hsign (hf x) (hf (-x))

/-- A Hölder bound of exponent one half, `‖f (x + v) - f x‖ ≤ D * √‖v‖` for all `x` and `v`, is
inherited by the parity part of `f`, when `|sign| ≤ 1`. -/
theorem norm_increment_endpointParityPart_le {f : Vec3 → E} {sign D : ℝ}
    (hsign : |sign| ≤ 1) (hf : ∀ x v, ‖f (x + v) - f x‖ ≤ D * Real.sqrt ‖v‖)
    (x v : Vec3) : ‖endpointParityPart sign f (x + v) - endpointParityPart sign f x‖ ≤
      D * Real.sqrt ‖v‖ := by
  have hreflect : ‖f (-x + -v) - f (-x)‖ ≤ D * Real.sqrt ‖v‖ := by
    simpa only [norm_neg] using hf (-x) (-v)
  have hadd : endpointParityPart sign f (x + v) - endpointParityPart sign f x =
      (1 / 2 : ℝ) • ((f (x + v) - f x) + sign • (f (-x + -v) - f (-x))) := by
    rw [endpointParityPart, endpointParityPart, ← smul_sub, neg_add]
    congr 1
    rw [smul_sub]
    abel
  rw [hadd]
  exact norm_endpointParityAverage_le hsign (hf x v) hreflect

/-- The derivative of the parity part of a smooth `f` along a word `w` of coordinate directions
is the parity part of the derivative of `f` along `w`, for the sign `sign * (-1) ^ |w|`. -/
theorem spatialDerivativeWord_endpointParityPart {f : Vec3 → E} (hf : ContDiff ℝ ∞ f)
    (sign : ℝ) (w : List (Fin 3)) (x : Vec3) :
    spatialDerivativeWord w (endpointParityPart sign f) x =
      endpointParityPart (sign * (-1 : ℝ) ^ w.length) (spatialDerivativeWord w f) x := by
  rw [spatialDerivativeWord_eq_iteratedFDeriv (contDiff_endpointParityPart hf sign),
    iteratedFDeriv_endpointParityPart (hf.of_le (by simp))]
  simp only [endpointParityPart, spatialDerivativeWord_eq_iteratedFDeriv hf,
    smul_apply, add_apply]

/-- The same rule for the label derivatives weighted by the radius `ell`, which are the terms of
the norms of Appendix D of the paper: the weighted derivative of the parity part along `w` is
the parity part of the weighted derivative, for the sign `sign * (-1) ^ |w|`. -/
theorem hierarchyLabelWord_endpointParityPart {f : Vec3 → E} (hf : ContDiff ℝ ∞ f)
    (ell sign : ℝ) (w : List (Fin 3)) (x : Vec3) :
    phaseOperatorWord (hierarchyLabelDirection ell) w (endpointParityPart sign f) x =
      endpointParityPart (sign * (-1 : ℝ) ^ w.length)
        (phaseOperatorWord (hierarchyLabelDirection ell) w f) x := by
  rw [phaseOperatorWord_hierarchyLabelDirection_eq_smul ell (contDiff_endpointParityPart hf sign),
    spatialDerivativeWord_endpointParityPart hf]
  simp only [endpointParityPart, phaseOperatorWord_hierarchyLabelDirection_eq_smul ell hf]
  rw [smul_comm (ell ^ w.length) (1 / 2 : ℝ), smul_add,
    smul_comm (ell ^ w.length) (sign * (-1 : ℝ) ^ w.length)]

/-- The exact weighted label-word measures in the hierarchy are nonincreasing
under compatible reflection, including the spatial half-Hölder choice.

Let `f t` be smooth for every `t`, let `|sign| ≤ 1`, and let the values that the word `w`
contributes to the weighted norm of `f` be bounded above. Then the values for the parity parts
of the `f t` are bounded above, and their supremum is at most that for `f`. This holds for the
suprema (`holder` false) and with the Hölder quotients (`holder` true). It is the term by term
form of `hierarchyFiniteLabelNorm_endpointParityPart_le`. The proof writes the derivative of
the part as the part of the derivative and bounds the half sum by the common bound. -/
theorem hierarchyLabelJetValues_endpointParityPart_le {Time : Type*} {f : Time → Vec3 → E}
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (holder : Prop) (ell : ℝ) (w : List (Fin 3))
    {sign : ℝ} (hsign : |sign| ≤ 1)
    (hb : BddAbove (hierarchyJetValues holder (hierarchyLabelDirection ell) w f)) :
    let J := hierarchyJetValues holder (hierarchyLabelDirection ell) w
      (fun t => endpointParityPart sign (f t))
    BddAbove J ∧ sSup J ≤ sSup (hierarchyJetValues holder (hierarchyLabelDirection ell) w f) := by
  let R := hierarchyJetValues holder (hierarchyLabelDirection ell) w f
  let M := sSup R
  let J := hierarchyJetValues holder (hierarchyLabelDirection ell) w (fun t => endpointParityPart sign (f t))
  let a := sign * (-1 : ℝ) ^ w.length
  have ha : |a| ≤ 1 := by simpa [a, abs_mul, abs_pow] using hsign
  have hM : 0 ≤ M := le_csSup hb (Or.inl rfl)
  have hbounds : ∀ r ∈ J, r ≤ M := by
    rintro r (rfl | ⟨t, x, rfl⟩ | ⟨hH, t, x, y, rfl⟩)
    · exact hM
    · rw [hierarchyLabelWord_endpointParityPart (hf t)]
      exact norm_endpointParityPart_le ha
        (fun z => le_csSup hb (Or.inr (Or.inl ⟨t, z, rfl⟩))) x
    · rw [hierarchyLabelWord_endpointParityPart (hf t), hierarchyLabelWord_endpointParityPart (hf t)]
      by_cases hxy : x = y
      · simpa only [hxy, sub_self, norm_zero, zero_div] using hM
      let g := phaseOperatorWord (hierarchyLabelDirection ell) w (f t)
      change ‖endpointParityPart a g x - endpointParityPart a g y‖ /
        Real.sqrt (dist x y) ≤ M
      apply (div_le_iff₀ (Real.sqrt_pos.2 (dist_pos.2 hxy))).2
      have hincr (z v : Vec3) : ‖g (z + v) - g z‖ ≤ M * Real.sqrt ‖v‖ := by
        by_cases hv : v = 0
        · simp [hv]
        apply (div_le_iff₀ (Real.sqrt_pos.2 (norm_pos_iff.2 hv))).1
        have hq : ‖g (z + v) - g z‖ / Real.sqrt (dist (z + v) z) ≤ M :=
          le_csSup hb (Or.inr (Or.inr ⟨hH, t, z + v, z, rfl⟩))
        simpa only [dist_eq_norm, add_sub_cancel_left] using hq
      simpa only [show y + (x - y) = x by abel, ← dist_eq_norm] using
        norm_increment_endpointParityPart_le ha hincr y (x - y)
  exact ⟨⟨M, hbounds⟩, csSup_le ⟨0, Or.inl rfl⟩ hbounds⟩

/-- The paper's finite weighted label norm is unchanged in its constants by
selecting the compatible parity, including when the input is time-normalized.

Let `f t` be smooth for every `t`, let `|sign| ≤ 1`, and let the values of every sorted word of
length at most `n` be bounded above. Then the norm `‖·‖_[n]` of (D.1) of the paper, or its
Hölder form, of the parity parts of the `f t` is at most that of `f`, for every radius `ell`.
The solver of the expansion uses it to keep the bound of Proposition 5.2 for the odd mean. The
proof sums `hierarchyLabelJetValues_endpointParityPart_le` over the words. -/
theorem hierarchyFiniteLabelNorm_endpointParityPart_le {Time : Type*} {f : Time → Vec3 → E}
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (holder : Prop) (ell : ℝ) (n : ℕ)
    {sign : ℝ} (hsign : |sign| ≤ 1)
    (hb : ∀ w ∈ hierarchyAdmissibleWords (Fin 3) n,
      BddAbove (hierarchyJetValues holder (hierarchyLabelDirection ell) w f)) :
    hierarchyFiniteWordNorm holder (hierarchyLabelDirection ell) n
      (fun t => endpointParityPart sign (f t)) ≤
        hierarchyFiniteWordNorm holder (hierarchyLabelDirection ell) n f := by
  exact Finset.sum_le_sum fun w hw =>
    (hierarchyLabelJetValues_endpointParityPart_le hf holder ell w hsign (hb w hw)).2

end Reflection

private theorem endpointParity_neg_preimage_centeredCell :
    (fun x : Vec3 => -x) ⁻¹' centeredCell = centeredCell := by
  ext x
  change (∀ i, (-x) i ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) ↔
    (∀ i, x i ∈ Icc (-(1 / 2 : ℝ)) (1 / 2))
  simp only [PiLp.neg_apply, mem_Icc, ← abs_le, abs_neg]

private theorem endpointParity_integral_reflect_centeredCell (p : Vec3 → ℝ) :
    (∫ x in centeredCell, p (-x)) = ∫ x in centeredCell, p x := by
  have hMeasure := (Measure.measurePreserving_neg (volume : Measure Vec3)).restrict_preimage
    isCompact_centeredCell.measurableSet
  rw [endpointParity_neg_preimage_centeredCell] at hMeasure
  exact hMeasure.integral_comp (Homeomorph.neg Vec3).measurableEmbedding p

/-- The even part of a continuous scalar function has the same integral over the centered cube
`[-1/2, 1/2]³` as the function, because the cube is symmetric under `x ↦ -x`. So the even part
of a pressure of mean zero has mean zero. -/
theorem integral_endpointEvenPart_centeredCell {p : Vec3 → ℝ} (hp : Continuous p) :
    (∫ x in centeredCell, endpointParityPart 1 p x) = ∫ x in centeredCell, p x := by
  simp only [endpointParityPart, smul_eq_mul, one_mul]
  have hn : IntegrableOn (fun x : Vec3 => p (-x)) centeredCell :=
    (hp.comp continuous_neg).continuousOn.integrableOn_compact isCompact_centeredCell
  rw [integral_const_mul, integral_add (hp.continuousOn.integrableOn_compact isCompact_centeredCell) hn,
    endpointParity_integral_reflect_centeredCell]
  ring

/-- For a field that is smooth on the closed slab `[0, T] × Vec3`, `T > 0`, the time derivative
within `[0, T]` of the parity part is the parity part of the time derivative. -/
theorem derivWithin_endpointTimeParityPart {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T t : ℝ} (hT : 0 < T)
    {f : ℝ → Vec3 → E} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) LiftSlab(T))
    (ht : t ∈ TimeSlab(T)) (sign : ℝ) (x : Vec3) :
    derivWithin (fun r => endpointTimeParityPart sign f r x) TimeSlab(T) t =
      endpointParityPart sign (fun y => derivWithin (fun r => f r y) TimeSlab(T) t) x := by
  have hTime (y : Vec3) : DifferentiableWithinAt ℝ (fun r => f r y) TimeSlab(T) t := by
    have hline : ContDiffOn ℝ ∞ (fun r => f r y) TimeSlab(T) :=
      hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hr => ⟨hr, mem_univ _⟩)
    exact hline.differentiableOn (by simp) t ht
  exact (hasDerivWithinAt_endpointTimeParityPart sign (hTime x).hasDerivWithinAt
    (hTime (-x)).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT t ht)

set_option maxHeartbeats 700000 in
/-- The reflection projection selects odd label velocity, displacement and
physical mean velocity, and even normalized pressure. It keeps the same
forced equation and both endpoint conditions. The coefficients are the
actual periodic lifts of the deformation, inverse coframe and material
gradient.

Let `T > 0`. Let the deformation `F`, its inverse `G` and the gradient `M` be even in space at
every time of `[0, T]`, and let the force be odd. Let `(v, Z, B, q)` be smooth on `[0, T] × ℝ³`
and periodic, `q` with mean zero over the centered cube, with `Z 0 = Z T = 0`, `B = F v`,
`∂ₜZ = v`, `div v = 0` and `∂ₜB + M B + Gᵀ ∇q = force` on `[0, T]`. Then the odd parts `v'`,
`Z'`, `B'` of `v`, `Z`, `B` and the even part `q'` of `q` have all these properties, with the
same coefficients and the same force, and at every time `v'`, `Z'`, `B'` are odd and `q'` is
even. The expansion uses this to make each mean correction odd, as the oddness of the solution
of Theorem 1.1 requires. In the proof the momentum equation at `x` and at `-x` is combined:
the reflected equation has the same coefficients and the opposite force, so half the difference
of the two is the equation for the parts. -/
theorem endpointPhysicalMean_reflectionSelection {T : ℝ} (hT : 0 < T)
    (F G M : ℝ → Vec3 → Vec3 →L[ℝ] Vec3) (force v Z B : Velocity) (q : Pressure)
    (hF : ∀ t ∈ TimeSlab(T), Function.Even (F t))
    (hG : ∀ t ∈ TimeSlab(T), Function.Even (G t))
    (hM : ∀ t ∈ TimeSlab(T), Function.Even (M t))
    (hforce : ∀ t ∈ TimeSlab(T), Function.Odd (force t))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) LiftSlab(T))
    (hZ : ContDiffOn ℝ ∞ (Function.uncurry Z) LiftSlab(T))
    (hB : ContDiffOn ℝ ∞ (Function.uncurry B) LiftSlab(T))
    (hq : ContDiffOn ℝ ∞ (Function.uncurry q) LiftSlab(T))
    (hPer : ∀ t ∈ TimeSlab(T), SpatiallyPeriodic (v t) ∧ SpatiallyPeriodic (Z t) ∧
      SpatiallyPeriodic (B t) ∧ SpatiallyPeriodic (q t) ∧ (∫ x in centeredCell, q t x) = 0)
    (hZero : Z 0 = 0) (hFinish : Z T = 0)
    (hEq : ∀ t ∈ TimeSlab(T), ∀ x,
      B t x = F t x (v t x) ∧
      HasDerivWithinAt (fun r => Z r x) (v t x) TimeSlab(T) t ∧
      divergence (v t) x = 0 ∧
      derivWithin (fun r => B r x) TimeSlab(T) t + M t x (B t x) +
        (G t x).adjoint (gradient (q t) x) = force t x) :
    let v' := endpointTimeParityPart (-1) v
    let Z' := endpointTimeParityPart (-1) Z
    let B' := endpointTimeParityPart (-1) B
    let q' := endpointTimeParityPart 1 q
    ContDiffOn ℝ ∞ (Function.uncurry v') LiftSlab(T) ∧
    ContDiffOn ℝ ∞ (Function.uncurry Z') LiftSlab(T) ∧
    ContDiffOn ℝ ∞ (Function.uncurry B') LiftSlab(T) ∧
    ContDiffOn ℝ ∞ (Function.uncurry q') LiftSlab(T) ∧
    (∀ t ∈ TimeSlab(T), SpatiallyPeriodic (v' t) ∧ SpatiallyPeriodic (Z' t) ∧
      SpatiallyPeriodic (B' t) ∧ SpatiallyPeriodic (q' t) ∧ (∫ x in centeredCell, q' t x) = 0) ∧
    Z' 0 = 0 ∧ Z' T = 0 ∧
    (∀ t ∈ TimeSlab(T), ∀ x,
      B' t x = F t x (v' t x) ∧
      HasDerivWithinAt (fun r => Z' r x) (v' t x) TimeSlab(T) t ∧
      divergence (v' t) x = 0 ∧
      derivWithin (fun r => B' r x) TimeSlab(T) t + M t x (B' t x) +
        (G t x).adjoint (gradient (q' t) x) = force t x) ∧
    ∀ t, Function.Odd (v' t) ∧ Function.Odd (Z' t) ∧ Function.Odd (B' t) ∧ Function.Even (q' t) := by
  let v' := endpointTimeParityPart (-1) v
  let Z' := endpointTimeParityPart (-1) Z
  let B' := endpointTimeParityPart (-1) B
  let q' := endpointTimeParityPart 1 q
  refine ⟨contDiffOn_endpointTimeParityPart hv _, contDiffOn_endpointTimeParityPart hZ _,
    contDiffOn_endpointTimeParityPart hB _, contDiffOn_endpointTimeParityPart hq _, ?_, ?_, ?_, ?_, ?_⟩
  -- periodicity, and the mean zero of the even part of the pressure
  · intro t ht
    obtain ⟨hvp, hZp, hBp, hqp, hq0⟩ := hPer t ht
    exact ⟨spatiallyPeriodic_endpointParityPart hvp _, spatiallyPeriodic_endpointParityPart hZp _,
      spatiallyPeriodic_endpointParityPart hBp _, spatiallyPeriodic_endpointParityPart hqp _,
      (integral_endpointEvenPart_centeredCell
        (contDiff_spatialSlice hq ht).continuous).trans hq0⟩
  -- the two end conditions of the displacement
  · funext x
    change endpointParityPart (-1) (Z 0) x = 0
    rw [hZero]
    simp [endpointParityPart]
  · funext x
    change endpointParityPart (-1) (Z T) x = 0
    rw [hFinish]
    simp [endpointParityPart]
  -- the equations at `x`, from the equations of the given solution at `x` and at `-x`
  · intro t ht x
    obtain ⟨hBx, hZx, hdivx, hEqx⟩ := hEq t ht x
    obtain ⟨hBneg, hZneg, hdivneg, hEqneg⟩ := hEq t ht (-x)
    refine ⟨?_, hasDerivWithinAt_endpointTimeParityPart (-1) hZx hZneg, ?_, ?_⟩
    · change endpointParityPart (-1) (B t) x = F t x (endpointParityPart (-1) (v t) x)
      simp only [endpointParityPart, hBx, hBneg, hF t ht x, map_smul, map_add]
    · change divergence (endpointParityPart (-1) (v t)) x = 0
      rw [divergence_endpointOddPart ((contDiff_spatialSlice hv ht).differentiable (by simp)),
        hdivx, hdivneg, add_zero, mul_zero]
    -- the momentum equation: half the difference of the equations at `x` and at `-x`
    · rw [derivWithin_endpointTimeParityPart hT hB ht (-1)]
      change _ + M t x (endpointParityPart (-1) (B t) x) +
        (G t x).adjoint (gradient (endpointParityPart 1 (q t)) x) = _
      rw [gradient_endpointEvenPart ((contDiff_spatialSlice hq ht).differentiable (by simp))]
      rw [hG t ht x, hM t ht x] at hEqneg
      have hLin := congrArg ((1 / 2 : ℝ) • ·) (congrArg₂ (· - ·) hEqx hEqneg)
      rw [hforce t ht x, sub_neg_eq_add, ← two_smul ℝ (force t x), smul_smul] at hLin
      norm_num at hLin
      convert hLin using 1
      simp only [endpointParityPart, neg_one_smul, map_smul, map_add, map_sub, map_neg,
        smul_sub, smul_add, smul_neg]
      abel
  -- the parities of the four parts
  · intro t
    exact ⟨odd_endpointParityPart _, odd_endpointParityPart _, odd_endpointParityPart _,
      even_endpointParityPart _⟩

end

end TorusEuler
