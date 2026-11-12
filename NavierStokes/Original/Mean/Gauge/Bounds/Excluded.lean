/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Mean.Gauge.Bounds.AliasDecay
import NavierStokes.Original.Mean.Stage.StateRegularity

/-!
# Full-vector bounds for the moving-gauge excluded aliases

The pressure source class is derived from the primitive base, operators, mean and covariance.
The scalar alias estimates are then applied to that source and lifted through fixed linear
component maps. All regularity comes from the incoming primitive fields and the pressure
reconstruction, not from a hypothesis on an alias output.

## Main results

* `state_gr_mem`: the radial source `g_r` of (8.3) built from the state lies in the mean class.
* `pressureAliasState_mean_bounds`: bounds for the full pressure alias vector.
* `temporalAliasState_mean_bounds`: bounds for the full temporal alias vector.
-/

open NavierStokes.MeanStateRegularity (Point)

noncomputable section

namespace NavierStokes.GaugeExcludedBounds

open Set Function Filter WeightedClasses MeanIncrementBounds
open VariableGaugeMean
open LocalSignedRequest hiding Point
open scoped Topology ContDiff BigOperators

section RadialSource

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- An ordinary class for the radial forcing, before pressure
reconstruction.  No class of `gr` is an input. -/
private theorem radialSource_mem {s : StripData D} {o : Operators D} {base mean : Triple D}
    {κ γ : ℝ} (ho : OperatorBounds s o κ) (hb : BaseBounds s base)
    (hm : MeanIncrementBounds.CumulativeBounds s mean)
    (W : Fin 3 → Fin 3 → MeanIncrementBounds.Field D) (hW : ∀ i j, MeanClass s γ (W i j)) :
    MeanClass s (min (9 / 10) γ - 2 * κ) (gr o base mean W) := by
  let ν : ℝ := min (9 / 10) γ
  have hν : ν ≤ 9 / 10 := min_le_left _ _
  have hνγ : ν ≤ γ := min_le_right _ _
  have hκ := ho.kappa_nonneg
  have hrr : MeanClass s ν (radialRadial base mean) :=
    ((Class.smul (Class.coefficient_mul hb.radial hm.radial) 2).mono_exponent (by linarith)).add
      ((Class.product hm.radial hm.radial ho.weight_le_one).mono_exponent (by linarith))
  have hzr : MeanClass s ν (axialRadial base mean) :=
    (((Class.coefficient_mul hb.radial hm.axial).mono_exponent (by linarith)).add
      ((Class.mul_coefficient hm.radial hb.axial).mono_exponent (by linarith))).add
        ((Class.product hm.radial hm.axial ho.weight_le_one).mono_exponent (by linarith))
  have hθ : MeanClass s ν (radialAngular base mean) :=
    ((Class.smul (Class.coefficient_mul hb.angular hm.angular) 2).mono_exponent (by linarith)).add
      ((Class.product hm.angular hm.angular ho.weight_le_one).mono_exponent (by linarith))
  have ht : MeanClass s (ν - 2 * κ) (o.time mean.radial) :=
    (ho.time hm.radial).mono_exponent (by linarith)
  have hr : MeanClass s (ν - 2 * κ) (o.radialDiv 1 (radialRadial base mean + W 0 0)) :=
    (ho.radialDiv (hrr.add ((hW 0 0).mono_exponent hνγ)) 1).mono_exponent (by linarith)
  have hz : MeanClass s (ν - 2 * κ) (o.dz (axialRadial base mean + W 2 0)) :=
    (ho.dz (hzr.add ((hW 2 0).mono_exponent hνγ))).mono_exponent (by linarith)
  have hi : MeanClass s (ν - 2 * κ) (o.invRadius * (radialAngular base mean + W 1 1)) :=
    (ho.inv_mul (hθ.add ((hW 1 1).mono_exponent hνγ))).mono_exponent (by linarith)
  have hv : MeanClass s (ν - 2 * κ) (o.viscosity 1 mean.radial) :=
    (ho.viscosity hm.radial 1).mono_exponent (by linarith)
  exact Class.neg (Class.sub (Class.sub ((ht.add hr).add hz) hi) hv)

/-- The radial source g_r of (8.3) built from the state lies in the mean class with exponent
`min (9/10) γ - 2κ`. -/
private theorem state_gr_mem {s : StripData D} {c : CorrectionState.Context D}
    {u : CorrectionState.State D} {κ γ : ℝ}
    (ho : OperatorBounds s c.operators κ) (hb : BaseBounds s c.base)
    (hu : CorrectionState.CumulativeBounds s u)
    (hW : ∀ i j, MeanClass s γ (u.covariance i j)) :
    MeanClass s (min (9 / 10) γ - 2 * κ) (u.gr c) :=
  radialSource_mem ho hb hu.velocity u.covariance hW

end RadialSource

/-- The moving strip, with the paper's band scale. -/
noncomputable abbrev movingStrip {a b h cL cR : ℝ}
    (U : SlowRegion (2 * h)) (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR) (hh : 0 < h)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) : StripData MeanStateRegularity.Point :=
  movingStripData U a b cL cR ha hcL hcR (ChartScales.epsilon h) L
    (ChartScales.epsilon_pos h) (ChartScales.epsilon_le_one h hh.le) hL

/-- The moving gauge shared by the pressure and the stream. -/
noncomputable abbrev movingGauge (h a b Mbase : ℝ) (hab : a < b) (index : ℕ → ℕ) :=
  similarityGauge h (ChartScales.radialExponent h) a b Mbase hab index

section Aliases

variable {a b h Mbase cL cR : ℝ}
  (U : SlowRegion (2 * h)) (ha : 0 < a) (hab : a < b)
  (hcL : 0 < cL) (hcR : 0 < cR) (hh : 0 < h) (hM : Mbase ≠ 0)
  (index : ℕ → ℕ) (D : ℕ)
  (hgapLower : ∀ n, ChartScales.nativeIndex h n ≤ index n + D)
  (hgapUpper : ∀ n, index n ≤ ChartScales.nativeIndex h n + D)
  (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hS : ∀ n, ChartScales.S n ≤ L n)
  (c : CorrectionState.Context Point) (u : CorrectionState.State Point)

include hM D hgapLower hS in
/-- The pressure alias as a full vector, both on the stripped
domain and on its angular lift.  Its source class is derived internally. -/
theorem pressureAliasState_mean_bounds {κ γ : ℝ}
    (H : MeanStateRegularity.PrimitiveData U a b c u)
    (ho : OperatorBounds (movingStrip (b := b) U ha hcL hcR hh L hL) c.operators κ)
    (hb : BaseBounds (movingStrip (b := b) U ha hcL hcR hh L hL) c.base)
    (hu : CorrectionState.CumulativeBounds (movingStrip (b := b) U ha hcL hcR hh L hL) u)
    (hW : ∀ i j, MeanClass (movingStrip (b := b) U ha hcL hcR hh L hL) γ
        (u.covariance i j)) (β : ℝ) :
    MeanClass (movingStrip (b := b) U ha hcL hcR hh L hL) β
      (fun n z ↦ pressureAliasState (movingGauge h a b Mbase hab index) c u n (z, 0)) ∧
      MeanClass (HarmonicWaveInteraction.productStrip (movingStrip (b := b) U ha hcL hcR hh L hL)) β
        (pressureAliasState (movingGauge h a b Mbase hab index) c u) := by
  have hreg := H.source ha hab
  have hgr := state_gr_mem ho hb hu hW
  have hs := GaugeAliasDecay.pressureAliasState_radial_mem U ha hab hcL hcR hh hM index D
    hgapLower L hL hS c u hreg.smooth hreg.supported hreg.periodic hgr β
  -- Embed the radial component linearly; the same vector bound lifts in the unused angle.
  have hvec : MeanClass (movingStrip (b := b) U ha hcL hcR hh L hL) β
      (fun n z ↦ pressureAliasState (movingGauge h a b Mbase hab index) c u n (z, 0)) := by
    have hm := hs.map (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 0)
    convert! hm using 1
    funext n z i
    fin_cases i <;> simp [pressureAliasState]
  exact ⟨hvec, HarmonicWaveInteraction.class_lift hvec⟩

include hM D hgapLower hgapUpper hS in
/-- Regularity of the raw axial residual follows from the
primitive fields and the pressure reconstruction invariant.  Only its
ordinary incoming class is an induction input. -/
theorem temporalAliasState_mean_bounds {α : ℝ}
    (H : MeanStateRegularity.PrimitiveData U a b c u)
    (hfixed : (reconstructState (movingGauge h a b Mbase hab index) c u).pressure = u.pressure)
    (hfast : c.operators.fastCoefficient =
      fun n ↦ ChartScales.Tg ^ index n * ChartScales.Q n ^ (1 + h))
    (hv : c.operators.vT = (0, (0, TorusInverse.vector .temporal)))
    (hraw : MeanClass (movingStrip (b := b) U ha hcL hcR hh L hL) α (u.axialResidual c)) (β : ℝ) :
    MeanClass (movingStrip (b := b) U ha hcL hcR hh L hL) β
      (fun n z ↦ temporalAliasState (movingGauge h a b Mbase hab index) h index c u n (z, 0)) ∧
      MeanClass (HarmonicWaveInteraction.productStrip (movingStrip (b := b) U ha hcL hcR hh L hL)) β
        (temporalAliasState (movingGauge h a b Mbase hab index) h index c u) := by
  have hreg := H.axial_reconstructed (g := movingGauge h a b Mbase hab index) ha
    (ChartScales.radialExponent_pos h hh.le) (fun _ ↦ rfl) hfixed
  have hs := GaugeAliasDecay.temporalAliasState_axial_mem U ha hab hcL hcR hh hM index D
    hgapLower hgapUpper L hL hS c u hfast hv hreg.smooth hreg.supported hreg.periodic hraw β
  -- Only the axial component is nonzero, so a fixed linear inclusion preserves the class.
  have hvec : MeanClass (movingStrip (b := b) U ha hcL hcR hh L hL) β
      (fun n z ↦ temporalAliasState (movingGauge h a b Mbase hab index) h index c u n (z, 0)) := by
    have hm := hs.map (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 2)
    convert! hm using 1
    funext n z i
    fin_cases i <;> simp [temporalAliasState]
  exact ⟨hvec, HarmonicWaveInteraction.class_lift hvec⟩

end Aliases

end NavierStokes.GaugeExcludedBounds
