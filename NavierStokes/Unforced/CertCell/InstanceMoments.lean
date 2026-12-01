/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstanceStatements
public import NavierStokes.Unforced.CertCell.InstanceGeneratorForm

/-!
# The pairing with a generator is the upper moment plus the lower moment

The cell layer needs the pairing of a right side `F` with each generator field as an explicit
integral, and the generator has an upper half `0 ≤ y 2` and a lower half.
`Breakdown.CertCell.Instance.generatorPairingMoments_of_halves` proves `GeneratorPairingMoments`,
that the pairing is `upperMoment + lowerMoment`, if the pairings with the two halves are
`upperMoment` and `lowerMoment`. The splitting is
`Breakdown.CertCell.Instance.periodPairing_generator_halves`, for a measurable `F` that is square
integrable over a period. `NavierStokes.Unforced.CertCell.CellLayerConclusion` uses the theorem.

## Motivation

The cell layer needs the pairing of the right side `F` with each generator field as an
explicit integral over the rectangle of one cell. The generator has an upper and a lower
half. This module splits the pairing into the two halves and states the moment formula, the
proposition `GeneratorPairingMoments`, from the formulas for the halves. It serves the
instance part of the cell layer (question `unforced`).

## The idea

The generator field is bounded and measurable and vanishes outside the solid of its cell,
which is bounded. So its inner product with a field `F` that is square integrable over a
period is integrable, and the pairing is an integral over the product measure. The two sets
`y₃ ≥ 0` and `y₃ < 0` are complementary, so the generator is the sum of its two cut parts
and the pairing is the sum of the two pairings.

## Main results

* **all** `Breakdown.CertCell.Instance.periodPairing_generator_halves`: for a measurable `F`
  that is square integrable over a period, the pairing of `F` with the generator of the row
  `a` is the pairing with the generator cut to `y₃ ≥ 0` plus the pairing with the generator
  cut to `y₃ < 0`.
* **all** `Breakdown.CertCell.Instance.generatorPairingMoments_of_halves`: if for all row
  values with `IsRowValues` the pairing with the upper half is `upperMoment` and the pairing
  with the lower half is `lowerMoment`, then `GeneratorPairingMoments` holds: the pairing
  with the generator is `upperMoment + lowerMoment`.

The 18 other declarations are private: continuity and norms of the phase, the frame and the
test values, the bound and the measurability of the generator field, and the integrability
of the pairing.

## Relations

The module uses `Breakdown.CertCell.Instance.generatorField_eq` of
`NavierStokes.Unforced.CertCell.InstanceGeneratorForm`. The second theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerConclusion`, where
`Breakdown.CertCell.generatorPairingMoments_holds` supplies the two hypotheses from
`NavierStokes.Unforced.CertCell.InstanceMomentUpper` and
`NavierStokes.Unforced.CertCell.InstanceMomentLower`.

## What stays open

The formulas for the two halves are hypotheses of the second theorem; the two modules named
above prove them.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Instance

open CellCert.CellAnalysis (CellBox cylRadius cylHeight radialUnit angularUnit axialUnit)

private theorem frameUnit_norm_le (θ : ℝ) (c : Fin 3) : ‖frameUnit θ c‖ ≤ 2 := by
  fin_cases c
  · show ‖radialUnit θ‖ ≤ 2
    unfold radialUnit
    refine (norm_add_le _ _).trans ?_
    rw [PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ]
  · show ‖angularUnit θ‖ ≤ 2
    unfold angularUnit
    refine (norm_add_le _ _).trans ?_
    rw [PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    linarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ]
  · show ‖axialUnit‖ ≤ 2
    unfold axialUnit
    rw [PiLp.norm_single]
    norm_num

private theorem term_norm_le (φ v : ℂ) (hφ : ‖φ‖ = 1) (u : Space) (hu : ‖u‖ ≤ 2) :
    ‖(φ * v).re • u‖ ≤ 2 * ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  calc |(φ * v).re| * ‖u‖ ≤ ‖φ * v‖ * 2 :=
        mul_le_mul (Complex.abs_re_le_norm _) hu (norm_nonneg _) (norm_nonneg _)
    _ = 2 * ‖v‖ := by rw [norm_mul, hφ]; ring

private theorem generatorField_norm_le {rowCount : ℕ} (M : CellMesh) (R : RowValues M.count rowCount)
    (m : ℕ) (a : Fin rowCount) : ∃ B : ℝ, ∀ σ y, ‖R.generatorField M.box m a σ y‖ ≤
      (M.box (R.cellOf a)).solid.indicator (fun _ => B) y := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => ∑ c : Fin 3, ‖R.testValue M.box a c p‖)
    (continuous_finsetSum _ fun c _ => (continuous_testValue R M.box a c).norm).continuousOn
  refine ⟨2 * C, fun σ y => ?_⟩
  rw [generatorField_eq]
  by_cases hy : y ∈ (M.box (R.cellOf a)).solid
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    obtain ⟨h1, h2, h3, h4⟩ := hy
    have hsum : ∀ q : ℝ × ℝ, q ∈ (M.box (R.cellOf a)).rect → ∑ c : Fin 3, ‖R.testValue M.box a c q‖ ≤ C := by
      intro q hq
      have := hC q hq
      rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun c _ => norm_nonneg _)] at this
    refine (norm_sum_le _ _).trans ?_
    by_cases h0 : 0 ≤ y 2
    · have hq : pointPlane y ∈ (M.box (R.cellOf a)).rect := by
        unfold cylHeight at h3 h4
        rw [abs_of_nonneg h0] at h3 h4
        exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      calc ∑ c : Fin 3, ‖(labelPhase m (if 0 ≤ y 2 then R.labelOf a else labelFlip (R.labelOf a)) σ (pointAngle y) *
              (if 0 ≤ y 2 then rowPartFactor (R.realPart a) * R.testValue M.box a c (pointPlane y)
                else (frameSign c : ℂ) * rowPartFactor (R.realPart a) *
                  R.testValue M.box a c ((pointPlane y).1, -(pointPlane y).2))).re • frameUnit (pointAngle y) c‖
          ≤ ∑ c : Fin 3, 2 * ‖R.testValue M.box a c (pointPlane y)‖ := by
            refine Finset.sum_le_sum fun c _ => ?_
            simp only [ite_eq_left h0]
            refine (term_norm_le _ _ (norm_labelPhase _ _ _ _) _ (frameUnit_norm_le _ _)).trans ?_
            rw [norm_mul, norm_rowPartFactor, one_mul]
        _ = 2 * ∑ c : Fin 3, ‖R.testValue M.box a c (pointPlane y)‖ := by rw [Finset.mul_sum]
        _ ≤ 2 * C := by linarith [hsum _ hq]
    · have hq : ((pointPlane y).1, -(pointPlane y).2) ∈ (M.box (R.cellOf a)).rect := by
        unfold cylHeight at h3 h4
        rw [abs_of_neg (lt_of_not_ge h0)] at h3 h4
        exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      calc ∑ c : Fin 3, ‖(labelPhase m (if 0 ≤ y 2 then R.labelOf a else labelFlip (R.labelOf a)) σ (pointAngle y) *
              (if 0 ≤ y 2 then rowPartFactor (R.realPart a) * R.testValue M.box a c (pointPlane y)
                else (frameSign c : ℂ) * rowPartFactor (R.realPart a) *
                  R.testValue M.box a c ((pointPlane y).1, -(pointPlane y).2))).re • frameUnit (pointAngle y) c‖
          ≤ ∑ c : Fin 3, 2 * ‖R.testValue M.box a c ((pointPlane y).1, -(pointPlane y).2)‖ := by
            refine Finset.sum_le_sum fun c _ => ?_
            simp only [ite_eq_right h0]
            refine (term_norm_le _ _ (norm_labelPhase _ _ _ _) _ (frameUnit_norm_le _ _)).trans ?_
            rw [norm_mul, norm_mul, norm_rowPartFactor, frameSign_norm, one_mul, one_mul]
        _ = 2 * ∑ c : Fin 3, ‖R.testValue M.box a c ((pointPlane y).1, -(pointPlane y).2)‖ := by
            rw [Finset.mul_sum]
        _ ≤ 2 * C := by linarith [hsum _ hq]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, norm_zero]

private theorem pairing_integrable (F H : ℝ → Space → Space)
    (hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume)
    (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤)
    (hHm : Measurable fun z : ℝ × Space => H z.1 z.2) (S : Set Space) (hS : MeasurableSet S)
    (hSb : volume S < ⊤) (B : ℝ) (hB : ∀ σ y, ‖H σ y‖ ≤ S.indicator (fun _ => B) y) :
    Integrable (fun z : ℝ × Space => inner ℝ (F z.1 z.2) (H z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
  have hac : (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space) ≪
      (volume : Measure ℝ).prod (volume : Measure Space) :=
    Measure.AbsolutelyContinuous.prod (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      Measure.AbsolutelyContinuous.rfl
  have hFm' : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := hFm.mono_ac hac
  have hF2i : Integrable (fun z : ℝ × Space => ‖F z.1 z.2‖ ^ 2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
    refine ⟨hFm'.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => by positivity),
      lintegral_prod (fun z : ℝ × Space => ENNReal.ofReal (‖F z.1 z.2‖ ^ 2))
        (hFm'.norm.pow 2).aemeasurable.ennreal_ofReal]
    exact hF2
  have hind : Integrable (fun z : ℝ × Space => S.indicator (fun _ => B ^ 2) z.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
    have h : (fun z : ℝ × Space => S.indicator (fun _ => B ^ 2) z.2) =
        (Set.univ ×ˢ S).indicator (fun _ => B ^ 2) := by
      funext z
      by_cases hz : z.2 ∈ S
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ Set.univ ×ˢ S from ⟨Set.mem_univ _, hz⟩)]
      · rw [Set.indicator_of_notMem hz,
          Set.indicator_of_notMem (show z ∉ Set.univ ×ˢ S from fun h => hz h.2)]
    rw [h, integrable_indicator_iff (MeasurableSet.univ.prod hS)]
    refine integrableOn_const ?_
    rw [Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSb.ne
  refine Integrable.mono' (hF2i.add hind) (hFm'.inner hHm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  have h1 := norm_inner_le_norm (𝕜 := ℝ) (F z.1 z.2) (H z.1 z.2)
  have h2 := hB z.1 z.2
  have h3 : S.indicator (fun _ => B) z.2 ^ 2 = S.indicator (fun _ => B ^ 2) z.2 := by
    by_cases hz : z.2 ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
      ring
  have h4 := norm_nonneg (H z.1 z.2)
  have h5 := norm_nonneg (F z.1 z.2)
  have h6 := mul_le_mul_of_nonneg_left h2 h5
  have h7 := sq_nonneg (‖F z.1 z.2‖ - S.indicator (fun _ => B) z.2)
  have h8 : 0 ≤ ‖F z.1 z.2‖ * S.indicator (fun _ => B) z.2 := mul_nonneg h5 (h4.trans h2)
  simp only [Pi.add_apply]
  nlinarith

/-- For a measurable `F` that is square integrable over a period, the pairing of `F` with the
generator of the row `a` splits into the two half spaces. It is the pairing with the generator cut
to `y 2 ≥ 0` plus the pairing with the generator cut to `y 2 < 0`, where the pairing is
`periodPairing` and the generator is `R.generatorField M.box m a`. -/
theorem periodPairing_generator_halves {rowCount : ℕ} (M : CellMesh) (R : RowValues M.count rowCount)
    (m : ℕ) (F : ℝ → Space → Space) (hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume)
    (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) (a : Fin rowCount) :
    periodPairing F (R.generatorField M.box m a) =
      periodPairing F (fun σ y => Set.indicator {y : Space | 0 ≤ y 2} (R.generatorField M.box m a σ) y) +
      periodPairing F (fun σ y => Set.indicator {y : Space | y 2 < 0} (R.generatorField M.box m a σ) y) := by
  obtain ⟨B, hB⟩ := generatorField_norm_le M R m a
  have hG := generator_measurable M R m a
  have hU : MeasurableSet {y : Space | 0 ≤ y 2} :=
    measurableSet_le measurable_const (continuous_coord 2).measurable
  have hL : MeasurableSet {y : Space | y 2 < 0} :=
    measurableSet_lt (continuous_coord 2).measurable measurable_const
  have hS := (CellCert.CellAnalysis.solid_isClosed (M.box (R.cellOf a))).measurableSet
  have hSb : volume (M.box (R.cellOf a)).solid < ⊤ := (CellCert.CellAnalysis.solid_bounded _).measure_lt_top
  have half : ∀ T : Set Space, MeasurableSet T →
      Integrable (fun z : ℝ × Space =>
        inner ℝ (F z.1 z.2) (Set.indicator T (R.generatorField M.box m a z.1) z.2))
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
    intro T hT
    refine pairing_integrable F (fun σ y => Set.indicator T (R.generatorField M.box m a σ) y) hFm hF2 ?_ _ hS
      hSb B fun σ y => ?_
    · have h : (fun z : ℝ × Space => Set.indicator T (R.generatorField M.box m a z.1) z.2) =
          (Prod.snd ⁻¹' T).indicator (fun z => R.generatorField M.box m a z.1 z.2) := by
        funext z
        by_cases hz : z.2 ∈ T
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ Prod.snd ⁻¹' T from hz)]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ Prod.snd ⁻¹' T from hz)]
      exact h ▸ hG.indicator (hT.preimage measurable_snd)
    · exact le_trans (norm_indicator_le_norm_self _ _) (hB σ y)
  rw [periodPairing_eq_integral (A := F) (pairing_integrable F _ hFm hF2 hG _ hS hSb B hB),
    periodPairing_eq_integral (A := F) (B := fun σ y => Set.indicator {y : Space | 0 ≤ y 2} (R.generatorField M.box m a σ) y)
      (half _ hU),
    periodPairing_eq_integral (A := F) (B := fun σ y => Set.indicator {y : Space | y 2 < 0} (R.generatorField M.box m a σ) y)
      (half _ hL)]
  refine Eq.trans ?_ (integral_add (half _ hU) (half _ hL))
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← inner_add_right]
  congr 1
  by_cases h0 : 0 ≤ z.2 2
  · rw [Set.indicator_of_mem (show z.2 ∈ {y : Space | 0 ≤ y 2} from h0),
      Set.indicator_of_notMem (show z.2 ∉ {y : Space | y 2 < 0} from not_lt.2 h0), add_zero]
  · rw [Set.indicator_of_notMem (show z.2 ∉ {y : Space | 0 ≤ y 2} from h0),
      Set.indicator_of_mem (show z.2 ∈ {y : Space | y 2 < 0} from lt_of_not_ge h0), zero_add]

/-- If the pairings of `F` with the upper and lower halves of a generator are `upperMoment` and
`lowerMoment`, then `GeneratorPairingMoments` holds. The hypotheses are for all row values with
`IsRowValues` and every measurable, periodic `F` that is square integrable over a period, with the
generator `R.generatorField M.box m a` cut to `y 2 ≥ 0` and to `y 2 < 0`. The conclusion says that
`periodPairing F (R.generatorField M.box m a)` is
`R.upperMoment M.box m a F + R.lowerMoment M.box m a F`. -/
theorem generatorPairingMoments_of_halves
    (hup : ∀ {rowCount : ℕ} (M : CellMesh) (R : RowValues M.count rowCount) (m : ℕ) (tauMax : ℝ),
      IsRowValues M R m tauMax → ∀ F : ℝ → Space → Space,
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ → ∀ a,
      periodPairing F (fun σ y => Set.indicator {y : Space | 0 ≤ y 2} (R.generatorField M.box m a σ) y) =
        R.upperMoment M.box m a F)
    (hlow : ∀ {rowCount : ℕ} (M : CellMesh) (R : RowValues M.count rowCount) (m : ℕ) (tauMax : ℝ),
      IsRowValues M R m tauMax → ∀ F : ℝ → Space → Space,
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ → ∀ a,
      periodPairing F (fun σ y => Set.indicator {y : Space | y 2 < 0} (R.generatorField M.box m a σ) y) =
        R.lowerMoment M.box m a F) :
    GeneratorPairingMoments := by
  intro rowCount M R m tauMax hR F hFm hFp hF2 a
  rw [periodPairing_generator_halves M R m F hFm hF2 a, hup M R m tauMax hR F hFm hFp hF2 a,
    hlow M R m tauMax hR F hFm hFp hF2 a]

end Instance

end CertCell

end Breakdown
