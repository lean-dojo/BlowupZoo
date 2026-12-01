/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyTreeStateZero

/-!
# Head data and true data of the pressure differ by a constant pressure

The pressure of a perturbation is fixed up to a constant in each time harmonic, and the tree entry
and a cell layout normalize it differently. If the harmonics of index `ν` of the pressure are
gradient fields, `Breakdown.CertCell.Assembly.HeadShiftInternal.headHarmonic_eq_shift` gives a `γ`
in `ℂ` such that `headHarmonic` is `harmonicData` plus `γ · presUnitMoment` at every datum. The two
differ by a multiple of the data of the constant pressure one, under a condition on the radial
pressure segments of the layout. `Breakdown.CertCell.Assembly.treeState_holds` of
`NavierStokes.Unforced.CertCell.AssemblyTreeState` uses this.

## Motivation

The pressure of a perturbation is determined up to a constant in each time harmonic. The
tree entry normalizes it by the mean of the potential over the unit ball (the head data); a
cell layout normalizes it by its own gauge (the true data). The tree state needs the relation
between the two. This module proves that they differ by a multiple of the data of the
constant pressure one. It serves the cell calculus of the chain from a cell system (question
`unforced`): the tree state.

## The idea

A change of the normalizing constant of a potential, from `a` to `e`, adds `e - a` times the
constant one to the potential. The pressure mode of the shifted potential is the pressure
mode of the other one plus `(e - a)` times the pressure mode of the constant one, almost
everywhere (`presMode_shift`). The moments on the pressure segments of a layout are linear in
the pressure mode, with the same gradient data (`radial_add`, `height_add`,
`presMoment_shift`). So each pressure datum changes by `(e - a)` times `presUnitMoment`, and
the other data do not change. For a time harmonic the cosine and sine parts give a complex
factor `γ`.

## Main results

* **all** `Breakdown.CertCell.Assembly.HeadShiftInternal.headHarmonic_eq_shift`: for a layout
  in which every radial pressure segment has `0 < min level other` or `other = 0`, and a
  pressure whose cosine and sine harmonics of index `ν` are gradient fields, there is `γ` in
  `ℂ` with
  `headHarmonic L ν v G H Pg d = harmonicData L ν v G H Pg d + γ · presUnitMoment L d` for
  every datum `d`.
* **all** `Breakdown.CertCell.Assembly.HeadShiftInternal.headData_eq_shift`: for a field tuple
  whose pressure part is a gradient field, `headData L x d` equals `L.trueData x d` plus the
  real number `Re(gaugeValue / gaugeUnit)` minus the mean of the potential over the unit
  ball, times `presUnitMoment L d`.
* **general lemma** `Breakdown.CertCell.Assembly.HeadShiftInternal.presMoment_shift`: the moment of
  a pressure mode on a segment, for the potential minus `a`, equals the moment for the potential
  minus `e` plus `(e - a)` times the moment of the constant one.
* **general lemma** `Breakdown.CertCell.Assembly.HeadShiftInternal.presMode_shift`: the same
  relation for the pressure modes, almost everywhere.
* **general lemma** `Breakdown.CertCell.Assembly.HeadShiftInternal.radial_add`,
  `Breakdown.CertCell.Assembly.HeadShiftInternal.height_add`: the radial and height strip
  moments are additive when a multiple of a continuous function is added to the function.

And 2 further lemmas: the tests of a face segment are continuous, and the pressure mode of
the constant one does not depend on the point.

## Relations

The module imports `NavierStokes.Unforced.CertCell.AssemblyTreeStateZero`; `headData`,
`headHarmonic` and `presUnitMoment` are defined in
`NavierStokes.Unforced.CertCell.TopStatements` and
`NavierStokes.Unforced.CertCell.StatementDefs`.
`Breakdown.CertCell.Assembly.treeState_holds` of
`NavierStokes.Unforced.CertCell.AssemblyTreeState` uses `headHarmonic_eq_shift`.

## What stays open

That the harmonics of the chosen pressure are gradient fields is a hypothesis; it is the
recovery of the pressure, proved in other modules.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace HeadShiftInternal

open CellCalculus CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.CellCoordinates

theorem radial_add (c o lo hi : ℝ) (F G dF : ℝ × ℝ → ℂ) (t : ℝ → ℝ) (K : ℂ) (ht : Continuous t)
    (hG : Continuous G)
    (hint : IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.1 - o) / (c - o) : ℝ) : ℂ) * dF p)
      * ((t p.2 : ℝ) : ℂ)) (Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi)) :
    radialStripMoment c o lo hi (fun p => F p + K * G p) dF t
      = radialStripMoment c o lo hi F dF t + K * radialStripMoment c o lo hi G (fun _ => 0) t := by
  have hB : IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * G p + (((p.1 - o) / (c - o) : ℝ) : ℂ) * 0)
      * ((t p.2 : ℝ) : ℂ)) (Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi) := by
    exact (by fun_prop : Continuous _).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold radialStripMoment
  have h := integral_add hint (hB.const_mul K)
  rw [integral_const_mul] at h
  simp only [mul_zero, add_zero] at h ⊢
  calc _ = edgeSign c o * ((∫ p in Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi,
        ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.1 - o) / (c - o) : ℝ) : ℂ) * dF p) * ((t p.2 : ℝ) : ℂ))
        + K * ∫ p in Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi,
          (((1 / (c - o) : ℝ)) : ℂ) * G p * ((t p.2 : ℝ) : ℂ)) := by
        congr 1
        rw [← h]
        congr 1
        funext p
        ring
    _ = _ := by ring

theorem height_add (c o lo hi : ℝ) (wt : ℝ → ℝ) (F G dF : ℝ × ℝ → ℂ) (t : ℝ → ℝ) (K : ℂ) (ht : Continuous t)
    (hwt : Continuous wt) (hG : Continuous G)
    (hint : IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dF p)
      * ((wt p.1 * t p.1 : ℝ) : ℂ)) (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o))) :
    heightStripMoment c o lo hi wt (fun p => F p + K * G p) dF t
      = heightStripMoment c o lo hi wt F dF t + K * heightStripMoment c o lo hi wt G (fun _ => 0) t := by
  have hB : IntegrableOn (fun p : ℝ × ℝ => ((((1 / (c - o) : ℝ)) : ℂ) * G p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * 0)
      * ((wt p.1 * t p.1 : ℝ) : ℂ)) (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)) := by
    exact (by fun_prop : Continuous _).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold heightStripMoment
  have h := integral_add hint (hB.const_mul K)
  rw [integral_const_mul] at h
  simp only [mul_zero, add_zero] at h ⊢
  calc _ = edgeSign c o * ((∫ p in Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o),
        ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dF p) * ((wt p.1 * t p.1 : ℝ) : ℂ))
        + K * ∫ p in Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o),
          (((1 / (c - o) : ℝ)) : ℂ) * G p * ((wt p.1 * t p.1 : ℝ) : ℂ)) := by
        congr 1
        rw [← h]
        congr 1
        funext p
        ring
    _ = _ := by ring


/-- For a gradient field `Q`, `presMode m n (potentialOf Q - a) = presMode m n (potentialOf Q - e) +
(e - a) presMode m n 1` almost everywhere. So a change of the constant subtracted from the potential
from `e` to `a` adds `(e - a)` times the pressure mode of the constant one. -/
theorem presMode_shift (m : ℕ) (n : ℤ) (Q : Space → Space) (hQ : SteadyCert.IsGradientField Q) (e a : ℝ) :
    (fun p : ℝ × ℝ => presMode m n (fun y => potentialOf Q y - a) p.1 p.2) =ᵐ[volume]
      fun p => presMode m n (fun y => potentialOf Q y - e) p.1 p.2
        + (((e - a : ℝ)) : ℂ) * presMode m n (fun _ => (1 : ℝ)) p.1 p.2 := by
  have hQQ : (1 : ℝ) • Q + (0 : ℝ) • Q = Q := by simp
  have hC : potentialOf ((1 : ℝ) • Q + (0 : ℝ) • Q) =ᵐ[volume]
      fun y => 1 * potentialOf Q y + 0 * potentialOf Q y + 0 := by
    rw [hQQ]
    exact Filter.Eventually.of_forall fun y => by ring
  have hA := MeshDataAffineModes.gradient_modes_affine m Q Q hQ hQ 1 0 0 e e a hC n
  filter_upwards [hA] with p hp
  have h1 := hp.1
  rw [hQQ] at h1
  rw [h1]
  push_cast
  ring

/-- On a face segment, the moment of the pressure mode of `potentialOf Q - a` is that of
`potentialOf Q - e` plus `(e - a)` times the moment of the constant one. Here `Q` is a gradient
field, the moments are `S.moment true` of `presMode m n` with the gradient data `modeVec m n Q`, and
the moment of the constant one has zero gradient data. If the segment `S` is radial, it is assumed
that `0 < min S.level S.other` or `S.other = 0`. -/
theorem presMoment_shift (S : FaceSegment)
    (hS : S.radial = true → 0 < min S.level S.other ∨ S.other = 0) (m : ℕ) (n : ℤ) (Q : Space → Space)
    (hQ : SteadyCert.IsGradientField Q) (e a : ℝ) (d : ℕ) :
    S.moment true (fun p => presMode m n (fun y => potentialOf Q y - a) p.1 p.2)
        (fun p => modeVec m n Q p.1 p.2 0) (fun p => modeVec m n Q p.1 p.2 2) d
      = S.moment true (fun p => presMode m n (fun y => potentialOf Q y - e) p.1 p.2)
          (fun p => modeVec m n Q p.1 p.2 0) (fun p => modeVec m n Q p.1 p.2 2) d
        + (((e - a : ℝ)) : ℂ) * S.moment true (fun p => presMode m n (fun _ => (1 : ℝ)) p.1 p.2)
          (fun _ => 0) (fun _ => 0) d := by
  rw [CellCert.CellFormula.moment_ae_congr _ _ _ _ (presMode_shift m n Q hQ e a)]
  have hG : Continuous (fun p : ℝ × ℝ => presMode m n (fun _ => (1 : ℝ)) p.1 p.2) := by
    rw [CellCert.CellFormula.presMode_one_const]
    exact continuous_const
  have hI := fun r₁ r₂ z₁ z₂ => MeshDataAffineModes.gradient_modes_integrable m Q hQ n e r₁ r₂ z₁ z₂
  have ht := CellCert.CellFormula.test_continuous S d
  unfold FaceSegment.moment
  by_cases hr : S.radial = true
  · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left hr]
    refine radial_add _ _ _ _ _ _ _ (S.test d) _ ht hG ?_
    have hF := (hI (min S.level S.other) (max S.level S.other) S.lo S.hi).1
    have hV := (hI (min S.level S.other) (max S.level S.other) S.lo S.hi).2 0
    have hK : IsCompact (Set.Icc (min S.level S.other) (max S.level S.other) ×ˢ Set.Icc S.lo S.hi) :=
      isCompact_Icc.prod isCompact_Icc
    have hM : MeasurableSet (Set.Icc (min S.level S.other) (max S.level S.other) ×ˢ Set.Icc S.lo S.hi) :=
      measurableSet_Icc.prod measurableSet_Icc
    simp only [add_mul]
    refine IntegrableOn.add ?_ ?_
    · refine (hF.mul_continuousOn (g' := fun p : ℝ × ℝ =>
        (((1 / (S.level - S.other) : ℝ)) : ℂ) * ((S.test d p.2 : ℝ) : ℂ)) (by fun_prop) hK).congr_fun
        (fun p _ => by ring) hM
    · rcases hS hr with hpos | h0
      · have hne : ∀ p ∈ Set.Icc (min S.level S.other) (max S.level S.other) ×ˢ Set.Icc S.lo S.hi, p.1 ≠ 0 :=
          fun p hp => (lt_of_lt_of_le hpos (Set.mem_Icc.mp (Set.mem_prod.mp hp).1).1).ne'
        refine (hV.mul_continuousOn (g' := fun p : ℝ × ℝ =>
          ((((p.1 - S.other) / (S.level - S.other) / p.1 : ℝ)) : ℂ) * ((S.test d p.2 : ℝ) : ℂ)) ?_ hK).congr_fun
          ?_ hM
        · refine ContinuousOn.mul ?_ (by fun_prop : Continuous fun p : ℝ × ℝ => ((S.test d p.2 : ℝ) : ℂ)).continuousOn
          refine Complex.continuous_ofReal.comp_continuousOn ?_
          exact ContinuousOn.div (by fun_prop) (by fun_prop) hne
        · intro p hp
          have hp1 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne p hp)
          push_cast
          field_simp
      · refine (hV.mul_continuousOn (g' := fun p : ℝ × ℝ =>
          (((1 / S.level : ℝ)) : ℂ) * ((S.test d p.2 : ℝ) : ℂ)) (by fun_prop) hK).congr_fun ?_ hM
        intro p _
        rw [h0]
        push_cast
        ring
  · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_right hr]
    have hw : (fun r : ℝ => if true = true then r else (1 : ℝ)) = fun r => r := funext fun r => ite_eq_left rfl
    rw [hw]
    refine height_add _ _ _ _ (fun r => r) _ _ _ (S.test d) _ ht continuous_id hG ?_
    have hF := (hI S.lo S.hi (min S.level S.other) (max S.level S.other)).1
    have hV := (hI S.lo S.hi (min S.level S.other) (max S.level S.other)).2 2
    have hK : IsCompact (Set.Icc S.lo S.hi ×ˢ Set.Icc (min S.level S.other) (max S.level S.other)) :=
      isCompact_Icc.prod isCompact_Icc
    have hM : MeasurableSet (Set.Icc S.lo S.hi ×ˢ Set.Icc (min S.level S.other) (max S.level S.other)) :=
      measurableSet_Icc.prod measurableSet_Icc
    simp only [add_mul]
    refine IntegrableOn.add ?_ ?_
    · refine (hF.mul_continuousOn (g' := fun p : ℝ × ℝ =>
        (((1 / (S.level - S.other) : ℝ)) : ℂ) * ((p.1 * S.test d p.1 : ℝ) : ℂ)) (by fun_prop) hK).congr_fun
        (fun p _ => by ring) hM
    · refine (hV.mul_continuousOn (g' := fun p : ℝ × ℝ =>
        ((((p.2 - S.other) / (S.level - S.other) : ℝ)) : ℂ) * ((S.test d p.1 : ℝ) : ℂ)) (by fun_prop) hK).congr_fun
        ?_ hM
      intro p _
      push_cast
      ring


/-- For a field tuple `x` whose pressure part is a gradient field,
`headData L x d = L.trueData x d + c · presUnitMoment L d` with a real number `c`. Here `c` is
`Re(L.gaugeValue x / L.gaugeUnit)` minus the mean of the potential of the pressure part over the
unit ball. Every radial pressure segment of the layout `L` is assumed to have `0 < min level other`
or `other = 0`. -/
theorem headData_eq_shift (L : CellLayout)
    (hL : ∀ s, (L.presSegment s).radial = true →
      0 < min (L.presSegment s).level (L.presSegment s).other ∨ (L.presSegment s).other = 0)
    (x : Assembly.FieldTuple 0) (hx : SteadyCert.IsGradientField x.2.2.2.2) (d : L.Datum) :
    headData L x d = L.trueData x d
      + ((((L.gaugeValue x / L.gaugeUnit).re - ⨍ z in Metric.ball (0 : Space) 1, potentialOf x.2.2.2.2 z : ℝ)) : ℂ)
        * presUnitMoment L d := by
  rcases d with d | d | d | d | d | d | d | d
  · show L.trueData x _ = L.trueData x _ + _ * 0
    rw [mul_zero, add_zero]
  · show L.trueData x _ = L.trueData x _ + _ * 0
    rw [mul_zero, add_zero]
  · show L.trueData x _ = L.trueData x _ + _ * 0
    rw [mul_zero, add_zero]
  · show L.trueData x _ = L.trueData x _ + _ * 0
    rw [mul_zero, add_zero]
  · simp only [headData, presUnitMoment, CellLayout.trueData, Sum.elim_inl, Sum.elim_inr]
    unfold headPressure headPotential CellLayout.pressMode CellLayout.pressureOf CellLayout.pressureGradMode
    exact presMoment_shift _ (hL _) _ _ _ hx _ _ _
  · show L.trueData x _ = L.trueData x _ + _ * 0
    rw [mul_zero, add_zero]
  · show L.trueData x _ = L.trueData x _ + _ * 0
    rw [mul_zero, add_zero]
  · show L.trueData x _ = L.trueData x _ + _ * 0
    rw [mul_zero, add_zero]

/-- If the cosine and sine harmonics of index `ν` of `Pg` are gradient fields, `headHarmonic` and
`harmonicData` differ by a multiple of `presUnitMoment`. There is `γ` in `ℂ` with `headHarmonic L ν
v G H Pg d = harmonicData L ν v G H Pg d + γ · presUnitMoment L d` for every datum `d`. Here `Pg` is
a pressure, and every radial pressure segment of the layout `L` is assumed to have
`0 < min level other` or `other = 0`. -/
theorem headHarmonic_eq_shift (L : CellLayout)
    (hL : ∀ s, (L.presSegment s).radial = true →
      0 < min (L.presSegment s).level (L.presSegment s).other ∨ (L.presSegment s).other = 0)
    (ν : ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space)
    (hc : SteadyCert.IsGradientField (harmonicCos ν Pg)) (hs : SteadyCert.IsGradientField (harmonicSin ν Pg)) :
    ∃ γ : ℂ, ∀ d, headHarmonic L ν v G H Pg d = harmonicData L ν v G H Pg d + γ * presUnitMoment L d := by
  refine ⟨((((L.gaugeValue (cosTuple ν v G H Pg) / L.gaugeUnit).re
      - ⨍ z in Metric.ball (0 : Space) 1, potentialOf (cosTuple ν v G H Pg).2.2.2.2 z : ℝ)) : ℂ)
    + Complex.I * ((((L.gaugeValue (sinTuple ν v G H Pg) / L.gaugeUnit).re
      - ⨍ z in Metric.ball (0 : Space) 1, potentialOf (sinTuple ν v G H Pg).2.2.2.2 z : ℝ)) : ℂ), fun d => ?_⟩
  simp only [headHarmonic, harmonicData]
  rw [headData_eq_shift L hL (cosTuple ν v G H Pg) hc d, headData_eq_shift L hL (sinTuple ν v G H Pg) hs d]
  ring

end HeadShiftInternal

end Assembly

end CertCell

end Breakdown
