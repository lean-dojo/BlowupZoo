/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Nodes
public import NavierStokes.Unforced.Cert.ReadingEnergy
public import NavierStokes.Unforced.Cert.PeriodIntegral
public import NavierStokes.Unforced.FreqTr.Realization
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# Translations in space: a modulus of continuity for the fields of a reading

The compactness criterion by translations needs a bound for a field minus its translate by `h`, in
`L²` of a period times a ball. `Breakdown.Cert.spaceModulusHolds_of` derives it from two node
propositions for `(v, G, H) = readingOf u`: over a period and the ball of radius `R`, the norm of
`v(σ, y + h) - v(σ, y)` is at most `|h| ‖gradCLM u‖`. The same difference for each column of `G` has
norm at most `|h| ‖secondCLM u‖`. `Breakdown.certificate_orbit_proved` passes it to the assembly, as
a hypothesis of `LocalCompactnessHolds`.

## Motivation

The compactness criterion by translations needs a bound for a field minus its translate by
`h`, in `L²` of a period times a ball, that is uniform on bounded sets. This module proves
the bound in space for the velocity and the gradient of a reading. It feeds the local
compactness of the step "the linear problem is invertible" of the fixed point of a
certificate (question `unforced`), in the chains certificate, cell and fractional.

## The idea

For a smooth, compactly supported `φ`, `φ(y + h) - φ(y) = ∫₀¹ Dφ(y + th) h dt`, so
`∫ |φ(· + h) - φ|² ≤ |h|² ∫ |∇φ|²` by the inequality of Cauchy and Schwarz and the invariance
of the integral under translations. Divergence-free test fields are dense in `X`, and along
a sequence their velocities converge almost everywhere; Fatou's lemma gives
`∫ |v(· + h) - v|² ≤ |h|² ‖x‖²` for the velocity `v` of every `x` in `X`. At almost every time
the velocity of a reading is the velocity of the gradient part of the slice, and the column
`j` of its gradient is the velocity of `derivX j` of the second part. Integration over a
period gives the two bounds.

## Main results

* **all** `Breakdown.Cert.spaceModulusHolds_of`: from `ReadingExistsHolds` and
  `GraphClosedHolds`, the proposition `SpaceModulusHolds`. For `R > 0`, `u` in `XX` and `h` in
  `ℝ³`, with `(v, G, H) = readingOf u`: the norm of `v(σ, y + h) - v(σ, y)` over a period
  and the ball of radius `R` is at most `|h| ‖gradCLM u‖`, and the norm of the same
  difference for each column of `G` is at most `|h| ‖secondCLM u‖`.
* **all** `Breakdown.Cert.Internal.SpaceModulus.lintegral_velocity_translate_sub_le`: for `x`
  in `X`, `∫ |velocity x (y + h) - velocity x (y)|² ≤ |h|² ‖x‖²`.
* **all** `Breakdown.Cert.Internal.SpaceModulus.exists_test_seq`: every `x` in `X` is the limit
  of `embedX φₙ` for divergence-free test fields `φₙ` that converge to `velocity x` almost
  everywhere.
* **general lemma** `Breakdown.Cert.Internal.SpaceModulus.lintegral_translate_le_of_tendsto`: the
  step with Fatou's lemma, for continuous `φₙ` that converge almost everywhere.
* **all** `Breakdown.Cert.Internal.SpaceModulus.velocity_part`,
  `Breakdown.Cert.Internal.SpaceModulus.column_part`,
  `Breakdown.Cert.Internal.SpaceModulus.column_eq`: the two bounds for an arbitrary reading,
  and the identification of the columns of its gradient.

The other 6 public declarations are steps of these proofs.

## Relations

The module uses the lemmas of `NavierStokes.Unforced.Cert.ReadingEnergy`, the operator
`derivX` of `NavierStokes.Unforced.Cert.SliceFieldsSymbol`, and
`Breakdown.Freq.testDense_holds`, `Breakdown.Freq.testSpan_holds` and
`Breakdown.Freq.velocityDecay_holds` of the realization. `NavierStokes.Unforced.Cert.Main`
and `NavierStokes.Unforced.Cert.ExtendedMain` pass the result to
`Breakdown.Cert.localCompactnessHolds_of`. `NavierStokes.Unforced.FracCert.BallShift` uses
the three elementary lemmas.

The module uses the shared lemmas `Breakdown.translation_bound` of
`NavierStokes.Unforced.Space.Calculus`, `Breakdown.norm_clm_apply_sq_le` of
`NavierStokes.Unforced.Space.Coord`, and `Breakdown.norm_intervalIntegral_sq_le` and
`Breakdown.sub_eq_intervalIntegral` of `NavierStokes.Unforced.Space.Measure`.

## What stays open

The two propositions are hypotheses here; other modules prove them. The bound itself holds
for every `u` and every `h`, without a smallness condition.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.SpaceModulus

open Internal.SliceFields Internal.ReadingEnergy

/-- Every `x` in `X` is the limit of `embedX φₙ` for divergence-free test fields `φₙ` that converge
to `velocity x` almost everywhere. -/
theorem exists_test_seq (x : X) : ∃ φ : ℕ → Space → Space, (∀ n, IsTestField (φ n)) ∧
    Tendsto (fun n => embedX (φ n)) atTop (𝓝 x) ∧
    ∀ᵐ y, Tendsto (fun n => φ n y) atTop (𝓝 ((velocity x : Space → Space) y)) := by
  have hmem : x ∈ closure (testSpan : Set X) := by
    rw [testDense_holds.2.closure_eq]
    exact mem_univ x
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose φ hφ hφe using fun n => testSpan_holds (s n) (hs n)
  have hlim' : Tendsto (fun n => embedX (φ n)) atTop (𝓝 x) :=
    hlim.congr fun n => (hφe n).symm
  have hv : Tendsto (fun n => velocity (embedX (φ n))) atTop (𝓝 (velocity x)) :=
    (velocity.continuous.tendsto x).comp hlim'
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  refine ⟨fun i => φ (ns i), fun i => hφ _, hlim'.comp hns.tendsto_atTop, ?_⟩
  have hdec : ∀ n, (velocity (embedX (φ n)) : Space → Space) =ᵐ[volume] φ n := fun n =>
    velocityDecay_holds (φ n) (isDecayField_of_isTestField (hφ n))
  filter_upwards [ae_all_iff.2 hdec, hae] with y h1 h2
  exact h2.congr fun i => h1 (ns i)

/-- If continuous `φ n` converge to `f` almost everywhere and `∫ ‖φ n (y + h) - φ n y‖² ≤ b n` with
`b n → b₀`, then `∫ ‖f (y + h) - f y‖² ≤ b₀`. This is the step with Fatou's lemma. -/
theorem lintegral_translate_le_of_tendsto {f : Space → Space} {φ : ℕ → Space → Space}
    (hc : ∀ n, Continuous (φ n)) (hae : ∀ᵐ y, Tendsto (fun n => φ n y) atTop (𝓝 (f y)))
    (h : Space) (b : ℕ → ℝ≥0∞) (b₀ : ℝ≥0∞)
    (hb : ∀ n, ∫⁻ y, ENNReal.ofReal (‖φ n (y + h) - φ n y‖ ^ 2) ≤ b n)
    (hbt : Tendsto b atTop (𝓝 b₀)) :
    ∫⁻ y, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 2) ≤ b₀ := by
  have hB := (measurePreserving_add_right (volume : Measure Space) h).quasiMeasurePreserving.ae hae
  have hlimit : ∀ᵐ y, Tendsto (fun n => ENNReal.ofReal (‖φ n (y + h) - φ n y‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (‖f (y + h) - f y‖ ^ 2))) := by
    filter_upwards [hae, hB] with y h1 h2
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((h2.sub h1).norm.pow 2)
  have hmeas : ∀ n, AEMeasurable (fun y => ENNReal.ofReal (‖φ n (y + h) - φ n y‖ ^ 2)) volume :=
    fun n => (ENNReal.continuous_ofReal.comp
      ((((hc n).comp (continuous_id.add continuous_const)).sub (hc n)).norm.pow 2)).measurable.aemeasurable
  calc ∫⁻ y, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 2)
      = ∫⁻ y, liminf (fun n => ENNReal.ofReal (‖φ n (y + h) - φ n y‖ ^ 2)) atTop :=
        lintegral_congr_ae (hlimit.mono fun y hy => hy.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (‖φ n (y + h) - φ n y‖ ^ 2)) atTop :=
        lintegral_liminf_le' hmeas
    _ ≤ liminf b atTop := liminf_le_liminf (Eventually.of_forall hb)
    _ = b₀ := hbt.liminf_eq

/-- For `x` in `X`, `∫ |velocity x (y + h) - velocity x (y)|² ≤ |h|² ‖x‖²`. -/
theorem lintegral_velocity_translate_sub_le (x : X) (h : Space) :
    ∫⁻ y, ENNReal.ofReal (‖(velocity x : Space → Space) (y + h) - (velocity x : Space → Space) y‖ ^ 2) ≤
      ENNReal.ofReal (‖h‖ ^ 2 * ‖x‖ ^ 2) := by
  obtain ⟨φ, hφ, hlim, hae⟩ := exists_test_seq x
  refine lintegral_translate_le_of_tendsto (fun n => (hφ n).1.continuous) hae h
    (fun n => ENNReal.ofReal (‖h‖ ^ 2 * ‖embedX (φ n)‖ ^ 2)) _ (fun n => ?_)
    ((ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.mul (((continuous_norm.tendsto x).comp hlim).pow 2)))
  rw [embedNormLinear_holds.1 _ (isDecayField_of_isTestField (hφ n))]
  exact translation_bound (hφ n).1 (hφ n).2.1 h

theorem slice_bound (R : ℝ) {F : Space → Space} (z : X)
    (hF : F =ᵐ[volume] (velocity z : Space → Space)) (h : Space) :
    ∫⁻ y in Metric.closedBall (0 : Space) R, ENNReal.ofReal (‖F (y + h) - F y‖ ^ 2) ≤
      ENNReal.ofReal (‖h‖ ^ 2 * ‖z‖ ^ 2) := by
  have hT := (measurePreserving_add_right (volume : Measure Space) h).quasiMeasurePreserving.ae hF
  refine (setLIntegral_le_lintegral _ _).trans ?_
  refine (lintegral_congr_ae ?_).trans_le (lintegral_velocity_translate_sub_le z h)
  filter_upwards [hF, hT] with y h1 h2
  rw [h1, h2]

theorem periodBallNorm_le {F : ℝ → Space → Space} (R : ℝ) (c : UnitAddCircle → ℝ)
    (hc : Integrable c) (hc0 : ∀ t, 0 ≤ c t) (a : ℝ) (ha : 0 ≤ a) (hca : ∫ t, c t = a ^ 2)
    (hb : ∀ᵐ σ : ℝ, ∫⁻ y in Metric.closedBall (0 : Space) R, ENNReal.ofReal (‖F σ y‖ ^ 2) ≤
      ENNReal.ofReal (c σ)) :
    periodBallNorm R F ≤ a := by
  have h1 : periodBallLIntegral R (fun σ y => ‖F σ y‖ ^ 2) ≤ ENNReal.ofReal (a ^ 2) := by
    unfold periodBallLIntegral
    calc ∫⁻ σ in Icc (0 : ℝ) 1, ∫⁻ y in Metric.closedBall (0 : Space) R,
          ENNReal.ofReal (‖F σ y‖ ^ 2)
        ≤ ∫⁻ σ in Icc (0 : ℝ) 1, ENNReal.ofReal (c σ) := lintegral_mono_ae (ae_restrict_of_ae hb)
      _ = ∫⁻ t, ENNReal.ofReal (c t) :=
          lintegral_Icc_coe_addCircle (fun t => ENNReal.ofReal (c t))
      _ = ENNReal.ofReal (a ^ 2) := by
          rw [← hca, ofReal_integral_eq_lintegral_ofReal hc (ae_of_all _ hc0)]
  unfold periodBallNorm
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (sq_nonneg a)] at h2
  calc Real.sqrt _ ≤ Real.sqrt (a ^ 2) := Real.sqrt_le_sqrt h2
    _ = a := Real.sqrt_sq ha

theorem norm_derivX_sq_le (j : Fin 3) (k : X) : ‖derivX j k‖ ^ 2 ≤ ‖k‖ ^ 2 := by
  rw [← sum_norm_derivX_sq k]
  exact Finset.single_le_sum (f := fun i => ‖derivX i k‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ j)

theorem integral_scaled_gradSq (u : XX) (s : Space) :
    ∫ t, ‖s‖ ^ 2 * ‖gradPart ((u : UnitAddCircle → XBar) t)‖ ^ 2 = (‖s‖ * ‖gradCLM u‖) ^ 2 :=
  calc _ = ‖s‖ ^ 2 * ∫ t, ‖gradPart ((u : UnitAddCircle → XBar) t)‖ ^ 2 := integral_const_mul _ _
    _ = ‖s‖ ^ 2 * ‖gradCLM u‖ ^ 2 := congrArg (‖s‖ ^ 2 * ·) (norm_sq_gradCLM u).symm
    _ = _ := (mul_pow _ _ _).symm

theorem integral_scaled_secondSq (u : XX) (s : Space) :
    ∫ t, ‖s‖ ^ 2 * ‖secondPart ((u : UnitAddCircle → XBar) t)‖ ^ 2 = (‖s‖ * ‖secondCLM u‖) ^ 2 :=
  calc _ = ‖s‖ ^ 2 * ∫ t, ‖secondPart ((u : UnitAddCircle → XBar) t)‖ ^ 2 := integral_const_mul _ _
    _ = ‖s‖ ^ 2 * ‖secondCLM u‖ ^ 2 := congrArg (‖s‖ ^ 2 * ·) (norm_sq_secondCLM u).symm
    _ = _ := (mul_pow _ _ _).symm

theorem velocity_part (R : ℝ) (u : XX) (s : Space) (r : VelField × GradField × SecondField)
    (hr : IsReadingOf u r.1 r.2.1 r.2.2) :
    periodBallNorm R (fun σ y => r.1 σ (y + s) - r.1 σ y) ≤ ‖s‖ * ‖gradCLM u‖ := by
  refine periodBallNorm_le (F := fun σ y => r.1 σ (y + s) - r.1 σ y) R
    (fun t => ‖s‖ ^ 2 * ‖gradPart ((u : UnitAddCircle → XBar) t)‖ ^ 2)
    ((integrable_gradSq u).const_mul _) (fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (‖s‖ * ‖gradCLM u‖)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ ?_
  · exact integral_scaled_gradSq u s
  · filter_upwards [hr.velocity_eq] with σ hσ
    exact slice_bound R _ hσ s

theorem column_eq (h2 : GraphClosedHolds) (u : XX) (r : VelField × GradField × SecondField)
    (hr : IsReadingOf u r.1 r.2.1 r.2.2) (j : Fin 3) :
    ∀ᵐ σ : ℝ, gradColumn r.2.1 j σ =ᵐ[volume]
      (velocity (derivX j (secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle)))) :
        Space → Space) := by
  filter_upwards [hr.velocity_eq, hr.weak_gradient] with σ hσ hg
  have hcol := column_ae h2 ((u : UnitAddCircle → XBar) (σ : UnitAddCircle)) hσ hg j
  have hinv := velocityInverts_holds _ _
    (halfSsp_derivX j (h2 ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))))
  have hp := partialX_eq j (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle)))
  filter_upwards [hcol, hinv] with y h1 h3
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [hp]

theorem column_part (R : ℝ) (h2 : GraphClosedHolds) (u : XX) (s : Space)
    (r : VelField × GradField × SecondField)
    (hr : IsReadingOf u r.1 r.2.1 r.2.2) (j : Fin 3) :
    periodBallNorm R (fun σ y => gradColumn r.2.1 j σ (y + s) - gradColumn r.2.1 j σ y) ≤
      ‖s‖ * ‖secondCLM u‖ := by
  refine periodBallNorm_le
    (F := fun σ y => gradColumn r.2.1 j σ (y + s) - gradColumn r.2.1 j σ y) R
    (fun t => ‖s‖ ^ 2 * ‖secondPart ((u : UnitAddCircle → XBar) t)‖ ^ 2)
    ((integrable_secondSq u).const_mul _) (fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (‖s‖ * ‖secondCLM u‖)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ ?_
  · exact integral_scaled_secondSq u s
  · filter_upwards [column_eq h2 u r hr j] with σ hF
    refine (slice_bound R _ hF s).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (norm_derivX_sq_le j _) (sq_nonneg _)

end Internal.SpaceModulus

open Internal.SpaceModulus Internal.SliceFields Internal.ReadingEnergy

/-- From `ReadingExistsHolds` and `GraphClosedHolds`, a translation by `h` in space changes the
fields of a reading by at most `|h|` times a norm. Precisely, `SpaceModulusHolds`: for `R > 0`, `u`
in `XX` and `(v, G, H) = readingOf u`, the norm `periodBallNorm R` of `v(σ, y + h) - v(σ, y)` is at
most `‖h‖ * ‖gradCLM u‖`, and that of the same difference for each column of `G` is at most
`‖h‖ * ‖secondCLM u‖`. The proof applies `velocity_part` and `column_part` to `readingOf u`, which
is a reading by `isReadingOf_readingOf`. -/
theorem spaceModulusHolds_of (h : ReadingExistsHolds) (h2 : GraphClosedHolds) :
    SpaceModulusHolds := fun R _ u s =>
  ⟨velocity_part R u s (readingOf u) (isReadingOf_readingOf h u),
    fun j => column_part R h2 u s (readingOf u) (isReadingOf_readingOf h u) j⟩

end Breakdown.Cert
