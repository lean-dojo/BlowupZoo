/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Mean.Local.RankDefect

/-!
# Moving-strip bounds for the rank increment

This is the estimate part of Lemma 8.7 (Section 8.6) for the rank correction used in the
cycle. The input is the measured slow debt `(P, Jθ, Jz)`; the rank coefficients are the
normalized coordinate formulas built from the slow base (8.24), and the output is the
variable-gauge increment of the state. A fixed containing shell is used to estimate the radial
integrals, and the final class keeps the moving profile weight.

## Main definitions

* `NormalizedParameters`: rank data given by the normalized formulas.
* `normalizedData`: the normalized rank data.

## Main results

* `rankSources_fixedClass`: the rank sources in the fixed-shell class.
* `fixedClass_to_moving`: passage from the fixed shell to the moving strip.
* `rankIncrementState_bounds`: bounds for the rank increment from the measured debt.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 8.7: targets in `Sα` give increments in `Mα`, for the base (8.24).
-/

namespace NavierStokes.RankStateBounds

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff Topology Interval BigOperators
open WeightedClasses MeanIncrementBounds

/-- Points of the rank-update chart. -/
abbrev Point := MeanRankUpdate.ChartPoint

/-! ## Lifting the slow debt -/

/-- Projection of a chart point `(R, (s, Y))` onto its slow coordinate `s`. -/
private noncomputable def slowProjection : Point →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ Plane Plane).comp
    (ContinuousLinearMap.snd ℝ ℝ (Plane × Plane))

/-- A slow class member on the plane lifts along the slow projection to the strip class. -/
theorem slowClass_lift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : StripData Point) {U : Set Plane} (hU : IsOpen U)
    (hSU : ∀ x ∈ s.domain, x.2.1 ∈ U) {α : ℝ} {f : ℕ → Plane → F}
    (hf : UnweightedClass (PhysicalMeanDomain.localSlowStripData U hU s.epsilon s.slow
      s.epsilon_pos s.epsilon_le_one s.one_le_slow) α f) :
    UnweightedClass s α (fun n x ↦ f n x.2.1) := by
  refine ⟨fun _ _ _ ↦ zero_le_one, ?_, ?_⟩
  · intro n
    exact ((hf.smooth n).comp_continuousLinearMap slowProjection).mono (fun x hx ↦ hSU x hx)
  · intro m
    obtain ⟨C, hC, k, hb⟩ := hf.bounds m
    refine ⟨C, hC, k, ?_⟩
    intro n x hx j hj
    have hxu : slowProjection x ∈ U := hSU x hx
    have hpre : IsOpen (slowProjection ⁻¹' U) := hU.preimage slowProjection.continuous
    have he := slowProjection.iteratedFDerivWithin_comp_right (hf.smooth n) hU.uniqueDiffOn
      hpre.uniqueDiffOn hxu (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
    change iteratedFDerivWithin ℝ j (f n ∘ slowProjection) (slowProjection ⁻¹' U) x =
      (iteratedFDerivWithin ℝ j (f n) U (slowProjection x)).compContinuousLinearMap
        (fun _ ↦ slowProjection) at he
    rw [iteratedFDerivWithin_of_isOpen j hpre hxu,
      iteratedFDerivWithin_of_isOpen (f := f n) j hU hxu] at he
    have hn : ‖iteratedFDeriv ℝ j (fun y : Point ↦ f n y.2.1) x‖ ≤
        ‖iteratedFDeriv ℝ j (f n) x.2.1‖ := by
      change ‖iteratedFDeriv ℝ j (f n ∘ slowProjection) x‖ ≤ _
      rw [he]
      apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (slowProjection.opNorm_le_bound zero_le_one fun x ↦ by
          change ‖x.2.1‖ ≤ 1 * ‖x‖
          simp only [one_mul, Prod.norm_def]
          exact (le_max_left _ _).trans (le_max_right _ _)))
    have hs : ‖iteratedFDeriv ℝ j (f n) x.2.1‖ ≤ C * s.epsilon n ^ α * s.slow n ^ k := by
      simpa only [majorant, StripData.growth, PhysicalMeanDomain.localSlowStripData,
        MeanMomentBounds.slowStripData, inv_one, max_self, mul_one] using hb n x.2.1 hxu j hj
    apply hn.trans (hs.trans _)
    simpa only [majorant, mul_one] using
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (s.one_le_slow n)) (s.slow_le_growth n x) k)
        (mul_nonneg hC (Real.rpow_pos_of_pos (s.epsilon_pos n) α).le)

/-- A debt vector lies in the unweighted class when each of its three components does. -/
theorem debtClass_of_components (s : StripData Plane) {α : ℝ} {d : ℕ → Plane → Fin 3 → ℝ}
    (hd : ∀ i, UnweightedClass s α (fun n x ↦ d n x i)) : UnweightedClass s α d := by
  have ht := MemClass.sum Finset.univ
    (fun i n x ↦ (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) i) (d n x i))
    (fun _ _ _ ↦ zero_le_one)
    (fun i _ ↦ (hd i).map (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) i))
  have he : (fun n x ↦ ∑ i : Fin 3,
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) i) (d n x i)) = d := by
    funext n x i
    simp
  rwa [he] at ht

/-! ## Explicit normalized primitive data -/

/-- Rank data given by the normalized formulas: length `√q`, velocity `q^(-A)` and the shaped
amplitude in `η`. -/
structure NormalizedParameters (coord A B : ℝ) (r : CorrectionState.RankData Plane)
    (U : Set Plane) : Prop where
  /-- The rank length scale equals the canonical slow-chart length. -/
  length : ∀ n x, x ∈ U → r.length n x = VariableGaugeMean.qLength coord x
  /-- The rank velocity equals the prescribed power of the chart similarity coordinate. -/
  velocity : ∀ n x, x ∈ U →
    r.velocity n x = MeanRankUpdate.chartQ coord (0, x, 0) ^ (-A)
  /-- The rank coefficient equals the prescribed shaped amplitude of the chart parameter. -/
  coefficient : ∀ n x, x ∈ U →
    r.coefficient n x = MeanRankUpdate.shapedAmplitude B (MeanRankUpdate.chartEta coord (0, x, 0))

/-- The normalized rank data: length `√q`, velocity `q^(-A)` and the shaped amplitude in `η`. -/
noncomputable def normalizedData (coord A B lam a b : ℝ) : CorrectionState.RankData Plane where
  lambda := lam
  inner := a
  outer := b
  length := fun _ x ↦ Real.sqrt (MeanRankUpdate.chartQ coord (0, x, 0))
  velocity := fun _ x ↦ MeanRankUpdate.chartQ coord (0, x, 0) ^ (-A)
  coefficient := fun _ x ↦ MeanRankUpdate.shapedAmplitude B
    (MeanRankUpdate.chartEta coord (0, x, 0))

/-- The normalized rank data satisfy the normalized parameter identities on every set. -/
theorem normalizedData_parameters (coord A B lam a b : ℝ) (U : Set Plane) :
    NormalizedParameters coord A B (normalizedData coord A B lam a b) U :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-! ## A fixed shell used for intermediate estimates -/

open LocalSignedRequest WeightedRadialPrimitive

/-- A fixed radial shell `(lo, hi)` contains the moving support band on the slow region. -/
theorem containingShell {coord a b : ℝ} (U : SlowRegion coord) (ha : 0 < a) (hab : a < b) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ lo < Real.sqrt U.qlo * a ∧ Real.sqrt U.qhi * b < hi ∧
      (∀ x ∈ U.carrier, lo ≤ VariableGaugeMean.qLength coord x * a) ∧
      (∀ x ∈ U.carrier, VariableGaugeMean.qLength coord x * b ≤ hi) := by
  let lo := Real.sqrt U.qlo * a / 2
  let hi := lo + Real.sqrt U.qhi * b + 1
  have hbase : 0 < Real.sqrt U.qlo * a := mul_pos (Real.sqrt_pos.mpr U.qlo_pos) ha
  have hlo : 0 < lo := div_pos hbase (by norm_num)
  have hlo' : lo < Real.sqrt U.qlo * a := by dsimp [lo]; linarith
  have hb : 0 < b := ha.trans hab
  have htop : 0 ≤ Real.sqrt U.qhi * b := mul_nonneg (Real.sqrt_nonneg _) hb.le
  have horder : lo < hi := by dsimp [hi]; linarith
  have hhi : Real.sqrt U.qhi * b < hi := by dsimp [hi]; linarith
  refine ⟨lo, hi, hlo, horder, hlo', hhi, ?_, ?_⟩
  · intro x hx
    exact hlo'.le.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (U.q_mem x hx).1) ha.le)
  · intro x hx
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (U.q_mem x hx).2) hb.le).trans hhi.le

section Sources

variable {coord A B cL cR : ℝ} (U : SlowRegion coord)
    {g : VariableGaugeMean.GaugeData Plane} {r : CorrectionState.RankData Plane}
    {c : CorrectionState.Context Point} {u : CorrectionState.State Point}
    (hg : LocalRankDefect.RankGeometry g r U.carrier c u)
    (hparam : NormalizedParameters coord A B r U.carrier) (hB : B ≠ 0)
    {lo hi : ℝ} (hlo : 0 < lo) (hcL : 0 < cL) (hcR : 0 < cR)
    (hleft : lo < Real.sqrt U.qlo * r.inner) (hright : Real.sqrt U.qhi * r.outer < hi)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

include hg hparam hB hleft hright in
/-- If the measured debt lies in the unweighted class of exponent `H`, the angular and desired
axial rank sources lie in the fixed-shell mean class of exponent `H`. -/
theorem rankSources_fixedClass {H : ℝ}
    (hdebt : UnweightedClass (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen
      ε L hε hεone hL) H (CorrectionState.debt c u)) :
    MeanClass (PhysicalMeanDomain.localStripData lo hi cL cR hlo hcL hcR ε L hε hεone hL
      U.carrier U.isOpen) H
      (fun n ↦ MeanRankUpdate.slowLift (CorrectionState.rankAngular r c u n)) ∧
    MeanClass (PhysicalMeanDomain.localStripData lo hi cL cR hlo hcL hcR ε L hε hεone hL
      U.carrier U.isOpen) H
      (fun n ↦ MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial r c u n)) := by
  let st := PhysicalMeanDomain.localStripData lo hi cL cR hlo hcL hcR ε L hε hεone hL U.carrier
    U.isOpen
  have hd := slowClass_lift st U.isOpen (fun _ hx ↦ hx.2) hdebt
  have hz : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ st.domain,
      p ∈ MeanRankUpdate.supportBand r.inner r.outer U.qlo U.qhi → δ ≤ st.zeta p := by
    let base : StripData Point := logStripData lo hi cL cR hlo hcL hcR ε L hε hεone hL
    have hmem : ∀ R ∈ Icc (Real.sqrt U.qlo * r.inner) (Real.sqrt U.qhi * r.outer), R ∈ Ioo lo hi :=
      fun R hR ↦ ⟨hleft.trans_le hR.1, hR.2.trans_lt hright⟩
    have hcont : ContinuousOn (fun R : ℝ ↦ base.zeta (R, 0))
        (Icc (Real.sqrt U.qlo * r.inner) (Real.sqrt U.qhi * r.outer)) :=
      base.zeta_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun R hR ↦ hmem R hR)
    obtain ⟨δ, hδ, hbound⟩ := IsCompact.exists_forall_le' (a := (0 : ℝ)) isCompact_Icc hcont
      (fun R hR ↦ zeta_pos cL cR (logPosition_mem hlo (hmem R hR)))
    exact ⟨δ, hδ, fun p _ hp ↦ hbound p.1 hp⟩
  have hr := MeanRankUpdate.meanClass_chartAngular_chartAxial (A := A) (B := B) (lam := r.lambda)
    st U.coord_pos U.coord_lt_one hg.inner_pos hg.inner_lt_outer hB U.qlo_pos
    (fun x hx ↦ U.time_pos x.2.1 hx.2) (fun x hx ↦ U.q_mem x.2.1 hx.2)
    (fun x hx ↦ ⟨hx.1.1.le, hx.1.2.le⟩) hz hd
  refine ⟨MeanRankUpdate.meanClass_congr_on hr.1 fun n z hz ↦ ?_,
    MeanRankUpdate.meanClass_congr_on hr.2 fun n z hz ↦ ?_⟩
  · change MeanRankUpdate.angularIncrement r.lambda (r.coefficient n z.2.1) r.inner r.outer
      (r.length n z.2.1) (r.velocity n z.2.1) (CorrectionState.debt c u n z.2.1) z.1 = _
    rw [hparam.length n _ hz.2, hparam.velocity n _ hz.2, hparam.coefficient n _ hz.2]
    rfl
  · change MeanRankUpdate.desiredAxialIncrement r.lambda (r.coefficient n z.2.1) r.inner r.outer
      (r.length n z.2.1) (r.velocity n z.2.1) (CorrectionState.debt c u n z.2.1) z.1 = _
    rw [hparam.length n _ hz.2, hparam.velocity n _ hz.2, hparam.coefficient n _ hz.2]
    rfl

end Sources

section MovingTransfer

variable {coord a b inner outer lo hi cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hlo : 0 < lo) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hleft : a < inner) (hright : outer < b)

include hlo hleft hright in
/-- A field in the fixed-shell mean class with support in the moving gauge lies in the moving
strip class of the same exponent. -/
theorem fixedClass_to_moving {H : ℝ} {f : ℕ → Point → ℝ}
    (hf : LocalRankDefect.LocalShell lo hi U.carrier f)
    (hs : ∀ n, VariableGaugeMean.SupportedGauge inner outer
      (VariableGaugeMean.qLength coord) U.carrier (f n))
    (hclass : MeanClass (PhysicalMeanDomain.localStripData lo hi cL cR hlo hcL hcR
      ε L hε hεone hL U.carrier U.isOpen) H f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) H f :=
  VariableGaugeMean.localBandJets_meanClass_of_gaugeInteriorSupport U ha hcL hcR ε L hε hεone hL
    hleft hright hf.smooth hs
    (PhysicalMeanDomain.meanClass_localBandJets hlo hcL hcR ε L hε hεone hL U.carrier U.isOpen
      hf.smooth hf.supported hclass)

end MovingTransfer

section Increment

variable {coord A B cL cR : ℝ} (U : SlowRegion coord)
    (g : VariableGaugeMean.GaugeData Plane) (r : CorrectionState.RankData Plane)
    (ha : 0 < g.radial.inner) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point)
    (hg : LocalRankDefect.RankGeometry g r U.carrier c u)
    (hparam : NormalizedParameters coord A B r U.carrier) (hB : B ≠ 0)
    (hleft : g.radial.inner < r.inner) (hright : r.outer < g.radial.outer)
    (axial : Plane × Plane)

include hg hparam hB hleft hright

/-- If the measured debt lies in the unweighted class of exponent `H`, the variable-gauge rank
increment satisfies `IncrementBounds` of exponent `H`; the radial field gains a factor `ε`. -/
theorem rankIncrementState_bounds {H : ℝ}
    (heps : BandBound (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR
      ε L hε hεone hL) 1 c.operators.epsilon)
    (hdebt : UnweightedClass (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen
      ε L hε hεone hL) H (CorrectionState.debt c u)) :
    IncrementBounds (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR
      ε L hε hεone hL) H (VariableGaugeMean.rankIncrementState g r axial c u) := by
  obtain ⟨lo, hi, hlo, horder, hlo', hhi', hlow, hupp⟩ :=
    containingShell U hg.inner_pos hg.inner_lt_outer
  have hlow' (n : ℕ) (x : Plane) (hx : x ∈ U.carrier) : lo ≤ r.length n x * r.inner := by
    rw [hparam.length n x hx]
    exact hlow x hx
  have hupp' (n : ℕ) (x : Plane) (hx : x ∈ U.carrier) : r.length n x * r.outer ≤ hi := by
    rw [hparam.length n x hx]
    exact hupp x hx
  have hsource := rankSources_fixedClass U hg hparam hB hlo hcL hcR hlo' hhi' ε L hε hεone hL hdebt
  have heps' : BandBound (PhysicalMeanDomain.localStripData lo hi cL cR hlo hcL hcR
      ε L hε hεone hL U.carrier U.isOpen) 1 c.operators.epsilon := heps
  have hfixed := LocalRankDefect.RankGeometry.increment_bounds hlo horder hcL hcR ε L hε hεone hL
    U.carrier U.isOpen hg hlow' hupp' axial hsource.1 hsource.2 heps'
  have hlocal := hg.increment_localTriple hlo horder U.isOpen hlow' hupp' axial
  have hsup (n : ℕ) := hg.increment_supportedGauge hlo horder U.isOpen hlow' hupp' axial n
  have hsR (n : ℕ) : VariableGaugeMean.SupportedGauge r.inner r.outer
      (VariableGaugeMean.qLength coord) U.carrier
      ((VariableGaugeMean.rankIncrementState g r axial c u).radial n) := by
    intro z hz hn
    have hh := (hsup n).1 z hz hn
    rwa [hparam.length n _ hz] at hh
  have hsT (n : ℕ) : VariableGaugeMean.SupportedGauge r.inner r.outer
      (VariableGaugeMean.qLength coord) U.carrier
      ((VariableGaugeMean.rankIncrementState g r axial c u).angular n) := by
    intro z hz hn
    have hh := (hsup n).2.1 z hz hn
    rwa [hparam.length n _ hz] at hh
  have hsZ (n : ℕ) : VariableGaugeMean.SupportedGauge r.inner r.outer
      (VariableGaugeMean.qLength coord) U.carrier
      ((VariableGaugeMean.rankIncrementState g r axial c u).axial n) := by
    intro z hz hn
    have hh := (hsup n).2.2 z hz hn
    rwa [hparam.length n _ hz] at hh
  exact ⟨fixedClass_to_moving U ha hlo hcL hcR ε L hε hεone hL hleft hright hlocal.radial hsR
    hfixed.radial,
    fixedClass_to_moving U ha hlo hcL hcR ε L hε hεone hL hleft hright hlocal.angular hsT
      hfixed.angular,
    fixedClass_to_moving U ha hlo hcL hcR ε L hε hεone hL hleft hright hlocal.axial hsZ
      hfixed.axial⟩

end Increment

end

end NavierStokes.RankStateBounds
