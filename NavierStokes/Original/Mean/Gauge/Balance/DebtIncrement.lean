/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Mean.Moments.MovingBounds
import NavierStokes.Original.Mean.Gauge.Balance.MeanGain

/-!
# Debt changes under gauge updates

The debt of a correction state is the triple of radial moments `(P, J_θ, J_z)` of (8.12) and
(8.15): the zeroth moment of the radial source `g_r`, the second moment of the `θz` flux, and the
first moment of the `zz` flux corrected by the second moment of `g_r`. For a wave stage and for the
temporal stage of the moving-gauge mean update, the change of each debt component is bounded by the
class of the velocity and covariance increments. No improved bound on the whole updated covariance
or debt is assumed; the next debt is controlled by the old debt plus the change.

## Main definitions

* `Regular`: local smoothness and moving radial support of a field, without a class estimate.
* `RegularTriple`: all three components of a mean triple are `Regular`.
* `momentChange`: the change of the three debt moments produced by given flux changes.

## Main results

* `debt_sub_eq`: the difference of two debts is the `momentChange` of the flux differences.
* `waveStage_debt_change_mem`, `temporalStage_debt_change_mem`: the debt change of a wave stage
  and of the temporal stage lies in the class of the increment.
* `waveStage_debt_mem`, `temporalStage_debt_mem`: the debt after either stage keeps the
  requested order.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.6: the changes of the defects `(P, Jθ, Jz)` of (8.12) and (8.15) after
  each correction, computed from the updated state.
-/

namespace NavierStokes.GaugeDebtIncrement

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff Topology Interval BigOperators
open WeightedClasses MeanIncrementBounds CorrectionState LocalSignedRequest

/-- A point `(R, (s, Y))`: radius, slow variable and torus variable. -/
abbrev Point := PressureStream.Lift Plane
/-- A scalar field sequence on the lifted domain. -/
abbrev Scalar := MeanIncrementBounds.Field Point
/-- A 3 by 3 tensor of scalar field sequences, such as the covariance W_ab of (8.1). -/
abbrev Tensor := Fin 3 → Fin 3 → Scalar

/-- Primitive local smoothness and support, without a class estimate. -/
structure Regular {coord : ℝ} (U : SlowRegion coord) (a b : ℝ) (f : Scalar) : Prop where
  /-- The increment is smooth on the slow physical domain at every band. -/
  smooth : SmoothOn (PhysicalMeanDomain.slowDomain U.carrier) f
  /-- The increment is supported in the prescribed moving radial gauge annulus at every band. -/
  supported : ∀ n, VariableGaugeMean.SupportedGauge a b
      (VariableGaugeMean.qLength coord) U.carrier (f n)

namespace Regular

variable {coord a b : ℝ} {U : SlowRegion coord} {f g : Scalar}

/-- A regular field supported in `[q a, q b]` is supported in any larger radial interval. -/
theorem containing (hf : Regular U a b f) {lo hi : ℝ}
    (hl : ∀ x ∈ U.carrier, lo ≤ VariableGaugeMean.qLength coord x * a)
    (hr : ∀ x ∈ U.carrier, VariableGaugeMean.qLength coord x * b ≤ hi) :
    LocalRankDefect.LocalShell lo hi U.carrier f :=
  ⟨hf.smooth, fun n x hx hn ↦ ⟨(hl _ hx).trans (hf.supported n x hx hn).1,
    (hf.supported n x hx hn).2.trans (hr _ hx)⟩⟩

/-- The zero field is regular. -/
theorem zero : Regular U a b (0 : Scalar) :=
  ⟨fun _ ↦ contDiffOn_const, fun _ _ _ hn ↦ (hn rfl).elim⟩

/-- Regular fields are closed under addition. -/
theorem add (hf : Regular U a b f) (hg : Regular U a b g) : Regular U a b (f + g) := by
  refine ⟨hf.smooth.add hg.smooth, ?_⟩
  intro n x hx hn
  by_cases hz : f n x = 0
  · exact hg.supported n x hx (fun hz' ↦ hn (by simp [hz, hz']))
  · exact hf.supported n x hx hz

/-- Regular fields are closed under negation. -/
theorem neg (hf : Regular U a b f) : Regular U a b (-f) :=
  ⟨hf.smooth.neg, fun n x hx hn ↦ hf.supported n x hx (neg_ne_zero.mp hn)⟩

/-- Regular fields are closed under subtraction. -/
theorem sub (hf : Regular U a b f) (hg : Regular U a b g) : Regular U a b (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Regular fields are closed under multiplication. -/
theorem mul (hf : Regular U a b f) (hg : Regular U a b g) : Regular U a b (f * g) :=
  ⟨hf.smooth.mul hg.smooth, fun n x hx hn ↦ hf.supported n x hx (left_ne_zero_of_mul hn)⟩

/-- Regular fields are closed under scalar multiplication. -/
theorem smul (hf : Regular U a b f) (c : ℝ) : Regular U a b (c • f) :=
  ⟨hf.smooth.smul c, fun n x hx hn ↦ hf.supported n x hx (right_ne_zero_of_mul hn)⟩

/-- Multiplying by a band-dependent constant keeps a field regular. -/
theorem band_mul (hf : Regular U a b f) (c : ℕ → ℝ) :
    Regular U a b (fun n x ↦ c n * f n x) :=
  ⟨fun n ↦ contDiffOn_const.mul (hf.smooth n),
    fun n x hx hn ↦ hf.supported n x hx (right_ne_zero_of_mul hn)⟩

/-- Directional derivatives of regular fields are regular. -/
theorem directional (hf : Regular U a b f) (v : Point) :
    Regular U a b (fun n x ↦ fderiv ℝ (f n) x v) := by
  refine ⟨hf.smooth.directional (PhysicalMeanDomain.slowDomain_open U.isOpen) v, ?_⟩
  exact fun n ↦ VariableGaugeMean.fderiv_apply_supportedGauge U.isOpen
    U.qLength_contDiffOn.continuousOn (hf.supported n) (fun _ ↦ v)

/-- Multiplying by a local coefficient keeps a field regular. -/
theorem coefficient_mul (hf : Regular U a b f) (ha : 0 < a) (hab : a < b)
    (hg : SmoothOn (LocalRankDefect.positiveDomain U.carrier) g) : Regular U a b (g * f) := by
  obtain ⟨lo, hi, _, hlo, _, _, _, hl, hr, _⟩ := VariableGaugeMean.qLength_reference_bounds U ha hab
  exact ⟨((hf.containing hl hr).coefficient_mul hlo U.isOpen hg).smooth,
    fun n x hx hn ↦ hf.supported n x hx (right_ne_zero_of_mul hn)⟩

/-- Multiplying by a local coefficient on the right keeps a field regular. -/
theorem mul_coefficient (hf : Regular U a b f) (ha : 0 < a) (hab : a < b)
    (hg : SmoothOn (LocalRankDefect.positiveDomain U.carrier) g) : Regular U a b (f * g) := by
  simpa only [mul_comm] using hf.coefficient_mul ha hab hg

/-- The radial derivative of a regular field is regular. -/
theorem dr (hf : Regular U a b f) (ha : 0 < a) (hab : a < b) {o : Operators Point}
    (ho : LocalRankDefect.LocalOperators U.carrier o) : Regular U a b (o.dr f) := by
  exact (hf.directional o.eR).add
    (((hf.directional o.vR).coefficient_mul ha hab (fun _ ↦ ho.radialProfile)).band_mul
        o.radialFrequency)

/-- The axial derivative of a regular field is regular. -/
theorem dz (hf : Regular U a b f) (o : Operators Point) : Regular U a b (o.dz f) :=
  (hf.directional o.eZ).band_mul o.epsilon

/-- The time derivative of a regular field is regular. -/
theorem time (hf : Regular U a b f) (o : Operators Point) : Regular U a b (o.time f) :=
  ((hf.directional o.eT).band_mul o.epsilon).neg.add
    ((hf.directional o.vT).band_mul o.fastCoefficient)

/-- Division by the radial profile keeps a field regular. -/
theorem inv_mul (hf : Regular U a b f) (ha : 0 < a) (hab : a < b) {o : Operators Point}
    (ho : LocalRankDefect.LocalOperators U.carrier o) : Regular U a b (o.invRadius * f) :=
  hf.coefficient_mul ha hab ho.invRadius_smooth

/-- The radial divergence of a regular field is regular. -/
theorem radialDiv (hf : Regular U a b f) (ha : 0 < a) (hab : a < b) {o : Operators Point}
    (ho : LocalRankDefect.LocalOperators U.carrier o) (c : ℝ) : Regular U a b (o.radialDiv c f) :=
  (hf.dr ha hab ho).add ((hf.inv_mul ha hab ho).smul c)

/-- The viscous operator keeps a field regular. -/
theorem viscosity (hf : Regular U a b f) (ha : 0 < a) (hab : a < b) {o : Operators Point}
    (ho : LocalRankDefect.LocalOperators U.carrier o) (c : ℝ) : Regular U a b (o.viscosity c f) :=
  (((((hf.dr ha hab ho).dr ha hab ho).add ((hf.dr ha hab ho).inv_mul ha hab ho)).add
    ((hf.dz o).dz o)).sub (((hf.inv_mul ha hab ho).inv_mul ha hab ho).smul c)).band_mul o.epsilon

end Regular

/-- All three components of a mean triple are regular. -/
def RegularTriple {coord : ℝ} (U : SlowRegion coord) (a b : ℝ) (m : Triple Point) : Prop :=
  m.Properties (Regular U a b) (Regular U a b) (Regular U a b)

namespace RegularTriple

variable {coord a b : ℝ} {U : SlowRegion coord} {m h base : Triple Point}

/-- A regular triple is smooth on the slow domain. -/
theorem smooth (hm : RegularTriple U a b m) : SmoothTriple
    (PhysicalMeanDomain.slowDomain U.carrier) m :=
  ⟨hm.radial.smooth, hm.angular.smooth, hm.axial.smooth⟩

/-- Adding a regular increment to a regular triple gives a regular triple. -/
theorem updated (hm : RegularTriple U a b m) (hh : RegularTriple U a b h) :
    RegularTriple U a b (MeanIncrementBounds.updated m h) :=
  ⟨hm.radial.add hh.radial, hm.angular.add hh.angular, hm.axial.add hh.axial⟩

/-- The θz flux of a regular mean over a smooth base is regular. -/
theorem thetaAxial (hm : RegularTriple U a b m) (ha : 0 < a) (hab : a < b)
    (hb : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) base) :
    Regular U a b (MeanIncrementBounds.thetaAxial base m) :=
  ((hm.angular.coefficient_mul ha hab hb.axial).add
    (hm.axial.coefficient_mul ha hab hb.angular)).add (hm.axial.mul hm.angular)

/-- The zz flux of a regular mean over a smooth base is regular. -/
theorem axialAxial (hm : RegularTriple U a b m) (ha : 0 < a) (hab : a < b)
    (hb : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) base) :
    Regular U a b (MeanIncrementBounds.axialAxial base m) :=
  ((hm.axial.coefficient_mul ha hab hb.axial).smul 2).add (hm.axial.mul hm.axial)

/-- The zr flux of a regular mean over a smooth base is regular. -/
theorem axialRadial (hm : RegularTriple U a b m) (ha : 0 < a) (hab : a < b)
    (hb : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) base) :
    Regular U a b (MeanIncrementBounds.axialRadial base m) :=
  ((hm.axial.coefficient_mul ha hab hb.radial).add
    (hm.radial.mul_coefficient ha hab hb.axial)).add (hm.radial.mul hm.axial)

/-- The rr flux of a regular mean over a smooth base is regular. -/
theorem radialRadial (hm : RegularTriple U a b m) (ha : 0 < a) (hab : a < b)
    (hb : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) base) :
    Regular U a b (MeanIncrementBounds.radialRadial base m) :=
  ((hm.radial.coefficient_mul ha hab hb.radial).smul 2).add (hm.radial.mul hm.radial)

/-- The rθ flux of a regular mean over a smooth base is regular. -/
theorem radialAngular (hm : RegularTriple U a b m) (ha : 0 < a) (hab : a < b)
    (hb : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) base) :
    Regular U a b (MeanIncrementBounds.radialAngular base m) :=
  ((hm.angular.coefficient_mul ha hab hb.angular).smul 2).add (hm.angular.mul hm.angular)

/-- The radial source g_r of (8.3) is regular for a regular mean and regular covariance. -/
theorem gr (hm : RegularTriple U a b m) (ha : 0 < a) (hab : a < b)
    (hb : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) base) {o : Operators Point}
    (ho : LocalRankDefect.LocalOperators U.carrier o) (W : Tensor)
    (hW : ∀ i j, Regular U a b (W i j)) : Regular U a b (MeanIncrementBounds.gr o base m W) :=
  (((((hm.radial.time o).add
    (((hm.radialRadial ha hab hb).add (hW 0 0)).radialDiv ha hab ho 1)).add
    (((hm.axialRadial ha hab hb).add (hW 2 0)).dz o)).sub
    (((hm.radialAngular ha hab hb).add (hW 1 1)).inv_mul ha hab ho)).sub
    (hm.radial.viscosity ha hab ho 1)).neg

end RegularTriple

/-- The change of the three debt moments `(P, J_θ, J_z)` of (8.12) and (8.15): the zeroth moment of
the g_r change, the second moment of the θz flux change, and the first moment of the zz flux change
minus half the second moment of the g_r change. -/
noncomputable def momentChange (G T Z : Scalar) : ℕ → Plane → Fin 3 → ℝ :=
  fun n x ↦ ![radialMoment 0 G n x, radialMoment 2 T n x,
    radialMoment 1 Z n x - (1 / 2 : ℝ) * radialMoment 2 G n x]

section DebtIdentity

variable {coord a b : ℝ} (U : SlowRegion coord) (ha : 0 < a) (hab : a < b)
    (c : Context Point) (u v : State Point)
    (hgu : Regular U a b (u.gr c)) (hgv : Regular U a b (v.gr c))
    (htu : Regular U a b (thetaAxial c.base u.mean + u.covariance 2 1))
    (htv : Regular U a b (thetaAxial c.base v.mean + v.covariance 2 1))
    (hzu : Regular U a b (axialAxial c.base u.mean + u.covariance 2 2))
    (hzv : Regular U a b (axialAxial c.base v.mean + v.covariance 2 2))

include ha hab hgu hgv htu htv hzu hzv in
/-- The state debt difference consists of the three moment
changes, with the pressure-source contribution in the axial row retained. -/
private theorem debt_sub_eq (n : ℕ) {x : Plane} (hx : x ∈ U.carrier) :
    debt c v n x - debt c u n x =
      momentChange (v.gr c - u.gr c)
        ((thetaAxial c.base v.mean + v.covariance 2 1) -
            (thetaAxial c.base u.mean + u.covariance 2 1))
        ((axialAxial c.base v.mean + v.covariance 2 2) -
            (axialAxial c.base u.mean + u.covariance 2 2)) n x := by
  obtain ⟨lo, hi, _, _, _, _, _, hl, hr, _⟩ := VariableGaugeMean.qLength_reference_bounds U ha hab
  have hs : ∀ {f g : Scalar}, Regular U a b f → Regular U a b g → ∀ k : ℕ,
      radialMoment k (f - g) n x = radialMoment k f n x - radialMoment k g n x :=
    fun hf hg k ↦ LocalRankDefect.barMoment_sub_on U.isOpen (hf.containing hl hr)
      (hg.containing hl hr) k n hx
  funext i
  fin_cases i
  · exact (hs hgv hgu 0).symm
  · exact (hs htv htu 2).symm
  · change (radialMoment 1 _ n x - (1 / 2 : ℝ) * radialMoment 2 _ n x) -
        (radialMoment 1 _ n x - (1 / 2 : ℝ) * radialMoment 2 _ n x) =
      radialMoment 1 ((axialAxial c.base v.mean + v.covariance 2 2) -
        (axialAxial c.base u.mean + u.covariance 2 2)) n x -
      (1 / 2 : ℝ) * radialMoment 2 (v.gr c - u.gr c) n x
    rw [hs hzv hzu 1, hs hgv hgu 2]
    ring

end DebtIdentity

section MomentClasses

variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

include hab

/-- If the three changes lie in the mean class `H`, each debt-change component is unweighted of
order `H` on the local strip. -/
private theorem momentChange_mem {H : ℝ} {G T Z : Scalar}
    (hG : Regular U a b G) (hT : Regular U a b T) (hZ : Regular U a b Z)
    (hcG : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) H G)
    (hcT : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) H T)
    (hcZ : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) H Z) (i : Fin 3) :
    UnweightedClass (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL) H
      (fun n x ↦ momentChange G T Z n x i) := by
  have h0 := MovingMomentBounds.radialMoment_mem U ha hab hcL hcR ε L hε hεone hL hG.smooth
      hG.supported hcG 0
  have h1 := MovingMomentBounds.radialMoment_mem U ha hab hcL hcR ε L hε hεone hL hT.smooth
      hT.supported hcT 2
  have h2 := MovingMomentBounds.radialMoment_mem U ha hab hcL hcR ε L hε hεone hL hZ.smooth
      hZ.supported hcZ 1
  have h3 := MovingMomentBounds.radialMoment_mem U ha hab hcL hcR ε L hε hεone hL hG.smooth
      hG.supported hcG 2
  fin_cases i
  · exact h0
  · exact h1
  · exact Class.sub h2 (Class.smul h3 (1 / 2))

end MomentClasses

section DomainTools

/-- Smoothness of a triple passes to subsets. -/
theorem smoothTriple_mono {V W : Set Point} {m : Triple Point}
    (hm : SmoothTriple W m) (hVW : V ⊆ W) : SmoothTriple V m :=
  ⟨fun n ↦ (hm.radial n).mono hVW, fun n ↦ (hm.angular n).mono hVW,
    fun n ↦ (hm.axial n).mono hVW⟩

/-- A regular field vanishes at nonpositive radius. -/
theorem Regular.zero_of_nonpositive {coord a b : ℝ} {U : SlowRegion coord} {f : Scalar}
    (hf : Regular U a b f) (ha : 0 < a) (n : ℕ) {z : Point}
    (hz : z.2.1 ∈ U.carrier) (hR : z.1 ≤ 0) : f n z = 0 := by
  by_contra hn
  have hs := hf.supported n z hz hn
  have hp := mul_pos (U.qLength_pos _ hz) ha
  exact (not_lt_of_ge hR) (hp.trans_le hs.1)

/-- Fields that agree on the slow domain have the same radial moments over it. -/
private theorem radialMoment_congr_on {U : Set Plane} {f g : Scalar}
    (he : Agree (PhysicalMeanDomain.slowDomain U) f g) (k n : ℕ) {x : Plane} (hx : x ∈ U) :
    radialMoment k f n x = radialMoment k g n x := by
  exact PhysicalMeanDomain.liftedPressureMass_fiberLocal
    (fun z ↦ z.1 ^ k * f n z) (fun z ↦ z.1 ^ k * g n z) x
    (fun R Y ↦ congrArg (fun q : ℝ ↦ R ^ k * q)
        (show f n (R, (x, Y)) = g n (R, (x, Y)) from he n hx)) 0 0

end DomainTools

section WaveAlgebra

variable (g : VariableGaugeMean.GaugeData Plane) (c : Context Point) (u : State Point)
    (w : Oscillation Point) (q : OscillatoryScalar Point) (gaussian : Oscillation Point)

/-- The θz flux change of a wave stage is the (2,1) covariance increment. -/
private theorem wave_thetaFlux_change :
    (thetaAxial c.base (SignedMeanGain.waveStage g c u w q gaussian).mean +
      (SignedMeanGain.waveStage g c u w q gaussian).covariance 2 1) -
        (thetaAxial c.base u.mean + u.covariance 2 1) =
      SignedMeanGain.covarianceIncrement u.oscillation w 2 1 := by
  rw [SignedMeanGain.waveStage_mean, SignedMeanGain.waveStage_covariance]
  change (thetaAxial c.base u.mean + (u.covariance 2 1 + _)) - _ = _
  abel

/-- The zz flux change of a wave stage is the (2,2) covariance increment. -/
private theorem wave_axialFlux_change :
    (axialAxial c.base (SignedMeanGain.waveStage g c u w q gaussian).mean +
      (SignedMeanGain.waveStage g c u w q gaussian).covariance 2 2) -
        (axialAxial c.base u.mean + u.covariance 2 2) =
      SignedMeanGain.covarianceIncrement u.oscillation w 2 2 := by
  rw [SignedMeanGain.waveStage_mean, SignedMeanGain.waveStage_covariance]
  change (axialAxial c.base u.mean + (u.covariance 2 2 + _)) - _ = _
  abel

end WaveAlgebra

section WaveRegularity

variable {coord a b : ℝ} (U : SlowRegion coord) (ha : 0 < a) (hab : a < b)
    (g : VariableGaugeMean.GaugeData Plane) (c : Context Point) (u : State Point)
    (w : Oscillation Point) (q : OscillatoryScalar Point) (gaussian : Oscillation Point)
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hb : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) c.base)
    (hm : RegularTriple U a b u.mean)
    (hW : ∀ i j, Regular U a b (u.covariance i j))
    (hX : ∀ i j, Regular U a b (SignedMeanGain.covarianceIncrement u.oscillation w i j))

include hm in
/-- The mean of a wave stage stays regular. -/
theorem waveStage_mean_regular : RegularTriple U a b
    (SignedMeanGain.waveStage g c u w q gaussian).mean := by
  rw [SignedMeanGain.waveStage_mean]
  exact hm

include hW hX in
/-- The covariance of a wave stage stays regular. -/
theorem waveStage_covariance_regular (i j : Fin 3) :
    Regular U a b ((SignedMeanGain.waveStage g c u w q gaussian).covariance i j) := by
  rw [SignedMeanGain.waveStage_covariance]
  exact (hW i j).add (hX i j)

include ha hab hop hb hm hW hX

/-- The g_r change of a wave stage is the radial covariance change of the increment. -/
theorem waveStage_gr_agree :
    Agree (PhysicalMeanDomain.slowDomain U.carrier)
      ((SignedMeanGain.waveStage g c u w q gaussian).gr c - u.gr c)
      (SignedMeanGain.radialCovarianceChange c.operators
          (SignedMeanGain.covarianceIncrement u.oscillation w)) := by
  have hmu := waveStage_mean_regular U g c u w q gaussian hm
  have hWv := waveStage_covariance_regular U g c u w q gaussian hW hX
  have hgu := hm.gr ha hab hb hop u.covariance hW
  have hgv := hmu.gr ha hab hb hop (SignedMeanGain.waveStage g c u w q gaussian).covariance hWv
  have hR : Regular U a b (SignedMeanGain.radialCovarianceChange c.operators
      (SignedMeanGain.covarianceIncrement u.oscillation w)) :=
    (((hX 0 0).radialDiv ha hab hop 1).neg.sub ((hX 2 0).dz c.operators)).add
      ((hX 1 1).inv_mul ha hab hop)
  intro n z hz
  by_cases hR0 : 0 < z.1
  · exact SignedMeanGain.waveStage_gr_change (LocalRankDefect.positiveDomain_open U.isOpen) g c u w
      q gaussian hb (smoothTriple_mono hm.smooth (fun _ hx ↦ hx.2))
      (fun i j n ↦ ((hW i j).smooth n).mono (fun _ hx ↦ hx.2))
      (fun i j n ↦ ((hX i j).smooth n).mono (fun _ hx ↦ hx.2)) n ⟨hR0, hz⟩
  · exact ((hgv.sub hgu).zero_of_nonpositive ha n hz (le_of_not_gt hR0)).trans
      (hR.zero_of_nonpositive ha n hz (le_of_not_gt hR0)).symm

end WaveRegularity

section WaveBounds

variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (g : VariableGaugeMean.GaugeData Plane) (c : Context Point) (u : State Point)
    (w : Oscillation Point) (q : OscillatoryScalar Point) (gaussian : Oscillation Point)
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hb : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) c.base)
    (hm : RegularTriple U a b u.mean)
    (hW : ∀ i j, Regular U a b (u.covariance i j))
    (hX : ∀ i j, Regular U a b (SignedMeanGain.covarianceIncrement u.oscillation w i j))

include hab hop hb hm hW hX

/-- The debt change of a wave stage has order `α - κ`, the order of the covariance increment. -/
theorem waveStage_debt_change_mem {κ α : ℝ}
    (ho : OperatorBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) c.operators κ)
    (hcX : SignedMeanGain.TensorClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (SignedMeanGain.covarianceIncrement u.oscillation w)) (i : Fin 3) :
    UnweightedClass (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε
        hεone hL) (α - κ)
      (fun n x ↦ debt c (SignedMeanGain.waveStage g c u w q gaussian) n x i - debt c u n x i) := by
  have hR : Regular U a b (SignedMeanGain.radialCovarianceChange c.operators
      (SignedMeanGain.covarianceIncrement u.oscillation w)) :=
    (((hX 0 0).radialDiv ha hab hop 1).neg.sub ((hX 2 0).dz c.operators)).add
      ((hX 1 1).inv_mul ha hab hop)
  have hclass := momentChange_mem U ha hab hcL hcR ε L hε hεone hL hR (hX 2 1) (hX 2 2)
    (SignedMeanGain.radialCovarianceChange_mem ho hcX)
    ((hcX 2 1).mono_exponent (by linarith [ho.kappa_nonneg]))
    ((hcX 2 2).mono_exponent (by linarith [ho.kappa_nonneg])) i
  refine class_congr hclass fun n x hx ↦ congrFun (?_ : debt c _ n x - debt c u n x =
    momentChange (SignedMeanGain.radialCovarianceChange c.operators
      (SignedMeanGain.covarianceIncrement u.oscillation w))
      (SignedMeanGain.covarianceIncrement u.oscillation w 2 1)
      (SignedMeanGain.covarianceIncrement u.oscillation w 2 2) n x) i
  have hmu := waveStage_mean_regular U g c u w q gaussian hm
  have hWv := waveStage_covariance_regular U g c u w q gaussian hW hX
  have he := debt_sub_eq U ha hab c u (SignedMeanGain.waveStage g c u w q gaussian)
    (hm.gr ha hab hb hop u.covariance hW)
    (hmu.gr ha hab hb hop (SignedMeanGain.waveStage g c u w q gaussian).covariance hWv)
    ((hm.thetaAxial ha hab hb).add (hW 2 1)) ((hmu.thetaAxial ha hab hb).add (hWv 2 1))
    ((hm.axialAxial ha hab hb).add (hW 2 2)) ((hmu.axialAxial ha hab hb).add (hWv 2 2)) n hx
  rw [wave_thetaFlux_change, wave_axialFlux_change] at he
  have hg := waveStage_gr_agree U ha hab g c u w q gaussian hop hb hm hW hX
  have h0 := radialMoment_congr_on hg 0 n hx
  have h2 := radialMoment_congr_on hg 2 n hx
  simpa only [momentChange, h0, h2] using he

end WaveBounds

section TemporalAlgebra

variable (g : VariableGaugeMean.GaugeData Plane) (h : ℝ) (index : ℕ → ℕ)
    (axial : Plane × Plane) (c : Context Point) (u : State Point)

/-- The temporal stage adds the temporal increment to the mean. -/
private theorem temporalStage_mean :
    (VariableGaugeMean.temporalStageState g h index axial c u).mean =
      updated u.mean (VariableGaugeMean.temporalIncrementState g h index axial c u) := rfl

/-- The temporal stage leaves the covariance unchanged. -/
theorem temporalStage_covariance :
    (VariableGaugeMean.temporalStageState g h index axial c u).covariance = u.covariance := by
  change bilinearCovariance (u.oscillation + 0) (u.oscillation + 0) =
    bilinearCovariance u.oscillation u.oscillation
  simp only [add_zero]

/-- The θz flux change of the temporal stage is the linear θz change of the increment. -/
private theorem temporal_thetaFlux_change :
    (thetaAxial c.base (VariableGaugeMean.temporalStageState g h index axial c u).mean +
      (VariableGaugeMean.temporalStageState g h index axial c u).covariance 2 1) -
        (thetaAxial c.base u.mean + u.covariance 2 1) =
      deltaThetaAxial c.base u.mean
          (VariableGaugeMean.temporalIncrementState g h index axial c u) := by
  rw [temporalStage_mean, temporalStage_covariance, thetaAxial_updated]
  abel

/-- The zz flux change of the temporal stage is the linear zz change of the increment. -/
private theorem temporal_axialFlux_change :
    (axialAxial c.base (VariableGaugeMean.temporalStageState g h index axial c u).mean +
      (VariableGaugeMean.temporalStageState g h index axial c u).covariance 2 2) -
        (axialAxial c.base u.mean + u.covariance 2 2) =
      deltaAxialAxial c.base u.mean
          (VariableGaugeMean.temporalIncrementState g h index axial c u) := by
  rw [temporalStage_mean, temporalStage_covariance, axialAxial_updated]
  abel

end TemporalAlgebra

section TemporalBounds

variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (g : VariableGaugeMean.GaugeData Plane) (h : ℝ) (index : ℕ → ℕ)
    (axial : Plane × Plane) (c : Context Point) (u : State Point)
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hb : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) c.base)
    (hm : RegularTriple U a b u.mean)
    (hi : RegularTriple U a b (VariableGaugeMean.temporalIncrementState g h index axial c u))
    (hW : ∀ i j, Regular U a b (u.covariance i j))

include hab hop hb hm hi hW

/-- The debt change of the temporal stage has order `H` when the increment's flux changes do. -/
private theorem temporalStage_debt_change_mem {κ H : ℝ}
    (ho : OperatorBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) c.operators κ)
    (hbC : BaseBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) c.base)
    (hmC : MeanIncrementBounds.CumulativeBounds
        (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) u.mean)
    (hiC : IncrementBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) H
      (VariableGaugeMean.temporalIncrementState g h index axial c u))
    (hH : 9 / 10 ≤ H) (hκ : 2 * κ ≤ 9 / 10) (i : Fin 3) :
    UnweightedClass (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL) H
      (fun n x ↦ debt c (VariableGaugeMean.temporalStageState g h index axial c u) n x i -
          debt c u n x i) := by
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  have hsub : st.domain ⊆ PhysicalMeanDomain.slowDomain U.carrier := fun z hz ↦
    ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).mp hz).1
  have hmu : RegularTriple U a b (VariableGaugeMean.temporalStageState g h index axial c u).mean :=
    hm.updated hi
  have hWv : ∀ i j, Regular U a b
      ((VariableGaugeMean.temporalStageState g h index axial c u).covariance i j) := by
    rw [temporalStage_covariance]
    exact hW
  have hcg : MeanClass st H
      ((VariableGaugeMean.temporalStageState g h index axial c u).gr c - u.gr c) := by
    simpa only [State.gr, temporalStage_mean, temporalStage_covariance] using
      gr_change_mem ho hbC hmC hiC hH u.covariance
        (fun i j n ↦ ((hW i j).smooth n).mono hsub) hκ
  have hct : MeanClass st H
      ((thetaAxial c.base (VariableGaugeMean.temporalStageState g h index axial c u).mean +
        (VariableGaugeMean.temporalStageState g h index axial c u).covariance 2 1) -
          (thetaAxial c.base u.mean + u.covariance 2 1)) := by
    rw [temporal_thetaFlux_change]
    exact deltaThetaAxial_mem ho hbC hmC hiC hH
  have hcz : MeanClass st H
      ((axialAxial c.base (VariableGaugeMean.temporalStageState g h index axial c u).mean +
        (VariableGaugeMean.temporalStageState g h index axial c u).covariance 2 2) -
          (axialAxial c.base u.mean + u.covariance 2 2)) := by
    rw [temporal_axialFlux_change]
    exact deltaAxialAxial_mem ho hbC hmC hiC hH
  have hgu := hm.gr ha hab hb hop u.covariance hW
  have hgv := hmu.gr ha hab hb hop
      (VariableGaugeMean.temporalStageState g h index axial c u).covariance hWv
  have htu := (hm.thetaAxial ha hab hb).add (hW 2 1)
  have htv := (hmu.thetaAxial ha hab hb).add (hWv 2 1)
  have hzu := (hm.axialAxial ha hab hb).add (hW 2 2)
  have hzv := (hmu.axialAxial ha hab hb).add (hWv 2 2)
  exact class_congr (momentChange_mem U ha hab hcL hcR ε L hε hεone hL (hgv.sub hgu) (htv.sub htu)
    (hzv.sub hzu) hcg hct hcz i) fun n x hx ↦
      congrFun (debt_sub_eq U ha hab c u _ hgu hgv htu htv hzu hzv n hx) i

end TemporalBounds

section DebtPropagation

/-- Old measured debt plus the proved change controls the next debt.
The two input exponents may be weakened to a common requested exponent. -/
theorem debt_mem_after_change (s : StripData Plane) (c : Context Point) (u v : State Point)
    {α β H : ℝ} (hα : H ≤ α) (hβ : H ≤ β)
    (hold : ∀ i : Fin 3, UnweightedClass s α (fun n x ↦ debt c u n x i))
    (hchange : ∀ i : Fin 3, UnweightedClass s β (fun n x ↦ debt c v n x i - debt c u n x i)) :
    ∀ i : Fin 3, UnweightedClass s H (fun n x ↦ debt c v n x i) := by
  intro i
  apply class_congr (((hold i).mono_exponent hα).add ((hchange i).mono_exponent hβ))
  intro n x _
  change debt c v n x i = debt c u n x i + (debt c v n x i - debt c u n x i)
  ring

end DebtPropagation

section WaveNextDebt

variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (g : VariableGaugeMean.GaugeData Plane) (c : Context Point) (u : State Point)
    (w : Oscillation Point) (q : OscillatoryScalar Point) (gaussian : Oscillation Point)
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hb : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) c.base)
    (hm : RegularTriple U a b u.mean)
    (hW : ∀ i j, Regular U a b (u.covariance i j))
    (hX : ∀ i j, Regular U a b (SignedMeanGain.covarianceIncrement u.oscillation w i j))
    {κ α : ℝ}
    (ho : OperatorBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) c.operators κ)
    (hcX : SignedMeanGain.TensorClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (SignedMeanGain.covarianceIncrement u.oscillation w))

include hab hop hb hm hW hX ho hcX

/-- After a wave stage the debt has order `α - κ` when it had order `β ≥ α - κ` before. -/
theorem waveStage_debt_mem {β : ℝ} (hβ : α - κ ≤ β)
    (hold : ∀ i : Fin 3, UnweightedClass (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen
      ε L hε hεone hL) β (fun n x ↦ debt c u n x i)) :
    ∀ i : Fin 3, UnweightedClass (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen
      ε L hε hεone hL) (α - κ)
      (fun n x ↦ debt c (SignedMeanGain.waveStage g c u w q gaussian) n x i) :=
  debt_mem_after_change _ c u _ hβ le_rfl hold
    (waveStage_debt_change_mem U ha hab hcL hcR ε L hε hεone hL g c u w q gaussian hop hb hm
        hW hX ho hcX)

/-- A wave stage keeps the defect bounds of order `τ`. -/
theorem waveStage_defectBounds {σ τ : ℝ} (hσ : τ ≤ σ) (hτ : 1 + τ ≤ α - κ)
    (hold : DefectBounds (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen
      ε L hε hεone hL) σ c u) :
    DefectBounds (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen
      ε L hε hεone hL) τ c (SignedMeanGain.waveStage g c u w q gaussian) :=
  debt_mem_after_change _ c u _ (by linarith) hτ hold
    (waveStage_debt_change_mem U ha hab hcL hcR ε L hε hεone hL g c u w q gaussian hop hb hm
        hW hX ho hcX)

end WaveNextDebt

section TemporalNextDebt

variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (g : VariableGaugeMean.GaugeData Plane) (h : ℝ) (index : ℕ → ℕ)
    (axial : Plane × Plane) (c : Context Point) (u : State Point)
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hb : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) c.base)
    (hm : RegularTriple U a b u.mean)
    (hi : RegularTriple U a b (VariableGaugeMean.temporalIncrementState g h index axial c u))
    (hW : ∀ i j, Regular U a b (u.covariance i j))
    {κ H : ℝ}
    (ho : OperatorBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) c.operators κ)
    (hbC : BaseBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) c.base)
    (hmC : MeanIncrementBounds.CumulativeBounds
        (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) u.mean)
    (hiC : IncrementBounds (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) H
      (VariableGaugeMean.temporalIncrementState g h index axial c u))
    (hH : 9 / 10 ≤ H) (hκ : 2 * κ ≤ 9 / 10)

include hab hop hb hm hi hW ho hbC hmC hiC hH hκ

/-- After the temporal stage the debt has order `H` when it had order `β ≥ H` before. -/
theorem temporalStage_debt_mem {β : ℝ} (hβ : H ≤ β)
    (hold : ∀ i : Fin 3, UnweightedClass (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen
      ε L hε hεone hL) β (fun n x ↦ debt c u n x i)) :
    ∀ i : Fin 3, UnweightedClass (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen
      ε L hε hεone hL) H
      (fun n x ↦ debt c (VariableGaugeMean.temporalStageState g h index axial c u) n x i) :=
  debt_mem_after_change _ c u _ hβ le_rfl hold
    (temporalStage_debt_change_mem U ha hab hcL hcR ε L hε hεone hL g h index axial c u
      hop hb hm hi hW ho hbC hmC hiC hH hκ)

end TemporalNextDebt

end

end NavierStokes.GaugeDebtIncrement
