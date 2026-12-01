/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.Harmonics.Residual.Grouping

/-!
# Harmonic residual grouping on a valid open chart

The wave residual of a correction state splits label by label, and its
angular mean gives the mean residual of Proposition 8.1 (Section 8.1),
with components as in (8.3). Closed wave supports of different labels need
be disjoint only inside the valid chart. At a point of that chart, a
nonzero wave of one label forces every other label to have a zero germ, so
all cross-label transport terms vanish. The full residual is then the sum
of the label oscillations, the mean coefficient minus the axisymmetric
alias, and the recorded errors.

## Main definitions

* `ExtractionRegular`: regularity of the extracted blocks on the chart.

## Main results

* `stateGoodWaveResidual_grouped`: the wave residual splits by label.
* `stateGoodResidual_angularAverage`: its angular mean is the mean residual.
* `stateFullResidual_reconstructed`: the full residual as oscillations, mean
  coefficient and errors.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 8.1: the angular mean (8.3) of the residual; Lemma 9.2: distinct labels have zero
  products.
-/

noncomputable section

namespace NavierStokes.LocalResidualGrouping

open Set Function Filter MeasureTheory CorrectionState
open HarmonicResidual HarmonicFields HarmonicCalculus
open scoped Topology ContDiff BigOperators

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The transport term of two waves vanishes at chart points where their supports are disjoint
inside the chart: a nonzero value of `u` forces a zero germ of `v`. -/
private theorem transport_zero_of_disjoint_on (R : D → ℝ) (Vr Vθ Vz : D → D)
    {U : Set D} {u v : D → ComplexVector}
    (hd : Disjoint (U ∩ tsupport u) (U ∩ tsupport v)) {x : D} (hx : x ∈ U) :
    LinearWaveResidual.transport R Vr Vθ Vz u v x = 0 := by
  by_cases hu : u x = 0
  · ext i
    simp [LinearWaveResidual.transport, hu]
  · have he : v =ᶠ[𝓝 x] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp fun hv ↦
      Set.disjoint_left.mp hd ⟨hx, subset_closure hu⟩ ⟨hx, hv⟩
    have hv : v x = 0 := he.eq_of_nhds
    have hvd (i : Fin 3) (V : D → D) : along V (fun y ↦ v y i) x = 0 := by
      have hei : (fun y ↦ v y i) =ᶠ[𝓝 x] (fun _ : D ↦ (0 : ℂ)) :=
        he.mono (fun _ hy ↦ congrFun hy i)
      simp only [along, hei.fderiv_eq, fderiv_fun_const, Pi.zero_apply,
        _root_.zero_apply]
    ext i
    fin_cases i <;> simp [LinearWaveResidual.transport, hv, hvd, angularGenerator]

/-- Inside the chart, the transport of a sum of waves with pairwise disjoint supports is the sum of
the self-transports. -/
private theorem transport_sum_self {ι : Type*} (s : Finset ι) (R : D → ℝ)
    (Vr Vθ Vz : D → D) (u : ι → D → ComplexVector) {U : Set D} {x : D}
    (hu : ∀ l ∈ s, ∀ i, DifferentiableAt ℝ (fun y ↦ u l y i) x)
    (hdisj : ∀ l ∈ s, ∀ j ∈ s, l ≠ j →
      Disjoint (U ∩ tsupport (u l)) (U ∩ tsupport (u j))) (hx : x ∈ U) :
    LinearWaveResidual.transport R Vr Vθ Vz (∑ l ∈ s, u l) (∑ l ∈ s, u l) x =
      ∑ l ∈ s, LinearWaveResidual.transport R Vr Vθ Vz (u l) (u l) x := by
  classical
  rw [Pointwise.transport_sum_left]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Pointwise.transport_sum_right s R Vr Vθ Vz (u l) u hu]
  apply Finset.sum_eq_single l
  · intro j hj hjl
    exact transport_zero_of_disjoint_on R Vr Vθ Vz
      (hdisj l hl j hj (Ne.symm hjl)) hx
  · exact fun h ↦ (h hl).elim

/-- Only the nonlinear transport uses separation; all remaining terms use
the already proved linear finite-sum identity on the open chart. -/
private theorem nonlinearResidual_sum {ι : Type*} (s : Finset ι) {U : Set D} (hU : IsOpen U)
    (ε : ℝ) (R : D → ℝ) {Vr Vθ Vz : D → D} (Vt : D → D)
    (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U)
    (hz : ContDiffOn ℝ ∞ Vz U) (B : D → ComplexVector)
    (u : ι → D → ComplexVector) (p : ι → D → ℂ)
    (hu : ∀ l ∈ s, ∀ i, ContDiffOn ℝ ∞ (fun y ↦ u l y i) U)
    (hp : ∀ l ∈ s, ContDiffOn ℝ ∞ (p l) U)
    (hdisj : ∀ l ∈ s, ∀ j ∈ s, l ≠ j →
      Disjoint (U ∩ tsupport (u l)) (U ∩ tsupport (u j)))
    {x : D} (hx : x ∈ U) :
    Pointwise.nonlinearResidual ε R Vr Vθ Vz Vt B (∑ l ∈ s, u l) (∑ l ∈ s, p l) x =
      ∑ l ∈ s, Pointwise.nonlinearResidual ε R Vr Vθ Vz Vt B (u l) (p l) x := by
  unfold Pointwise.nonlinearResidual
  rw [Pointwise.linearResidual_sum s hU ε R Vt hr hθ hz B u p hu hp hx,
    transport_sum_self s R Vr Vθ Vz u (fun l hl i ↦
      ((hu l hl i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) hdisj hx,
    Finset.sum_add_distrib]

/-- The coefficient formula is unchanged; the wave supports are
separated only inside the lifted valid domain. -/
private theorem goodResidual_grouped {ι : Type*} (labels : Finset ι) (data : ι → LabelData D)
    {U : Set D} (hU : IsOpen U) {g : Frame D} (hg : g.Regular U)
    (B M : D → ComplexVector) (p : D → ℂ) (virtual : D → Fin 3 → ℝ)
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ B y i) U)
    (hM : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ M y i) U) (hp : ContDiffOn ℝ ∞ p U)
    (hd : ∀ l ∈ labels, (data l).Regular U)
    (hdisj : ∀ l ∈ labels, ∀ j ∈ labels, l ≠ j →
      Disjoint (liftDomain U ∩ tsupport (data l).wave)
        (liftDomain U ∩ tsupport (data j).wave))
    {x : D × ℝ} (hx : x ∈ liftDomain U) (i : Fin 3) :
    goodResidual labels data g B M p virtual x i =
      (meanCoefficients g B M p i 0 x.1).re + virtual x.1 i +
      ∑ l ∈ labels, (field ((data l).residualCoefficients g B M i)
        (data l).frequency (data l).phase (data l).angularFrequency x).re := by
  have hlu := liftDomain_open hU
  have hf : MapsTo (Prod.fst : D × ℝ → D) (liftDomain U) U := fun _ hy ↦ hy.1
  have hBl i : ContDiffOn ℝ ∞ (fun y : D × ℝ ↦ B y.1 i) (liftDomain U) :=
    (hB i).comp contDiffOn_fst hf
  have hMl i : ContDiffOn ℝ ∞ (fun y : D × ℝ ↦ M y.1 i) (liftDomain U) :=
    (hM i).comp contDiffOn_fst hf
  have hpl : ContDiffOn ℝ ∞ (fun y : D × ℝ ↦ p y.1) (liftDomain U) :=
    hp.comp contDiffOn_fst hf
  have hvel (l) (hl : l ∈ labels) (j : Fin 3) :
      ContDiffOn ℝ ∞ (fun y ↦ (data l).wave y j) (liftDomain U) :=
    field_smoothOn ((hd l hl).velocity j) (hd l hl).phase _ _
  have hpres (l) (hl : l ∈ labels) :
      ContDiffOn ℝ ∞ (data l).pressureField (liftDomain U) :=
    field_smoothOn (hd l hl).pressure (hd l hl).phase _ _
  have hsumv (j : Fin 3) : ContDiffOn ℝ ∞
      (fun y ↦ (∑ l ∈ labels, (data l).wave) y j) (liftDomain U) := by
    simpa only [Finset.sum_apply] using ContDiffOn.sum (fun l hl ↦ hvel l hl j)
  have hsump : ContDiffOn ℝ ∞ (∑ l ∈ labels, (data l).pressureField) (liftDomain U) := by
    convert! ContDiffOn.sum hpres using 1
    ext y
    simp only [Finset.sum_apply]
  have hm := Pointwise.nonlinearResidual_mean_add (Vθ := angularDirection) hlu g.viscosity
    (fun y ↦ g.radius y.1) (liftDirection g.time) (liftDirection_smooth hg.radial)
    contDiffOn_const (liftDirection_smooth hg.axial) (fun y ↦ B y.1) (fun y ↦ M y.1)
    (∑ l ∈ labels, (data l).wave) (fun y ↦ p y.1) (∑ l ∈ labels, (data l).pressureField)
    hBl hMl hsumv hpl hsump hx
  have hs := nonlinearResidual_sum (Vθ := angularDirection) labels hlu g.viscosity
    (fun y ↦ g.radius y.1) (liftDirection g.time) (liftDirection_smooth hg.radial)
    contDiffOn_const (liftDirection_smooth hg.axial) ((fun y ↦ B y.1) + (fun y ↦ M y.1))
    (fun l ↦ (data l).wave) (fun l ↦ (data l).pressureField) hvel hpres hdisj hx
  have hcoef := meanCoefficients_field hU g hg.radial hg.axial B M p hB hM hp hx
  have hsumcoef := Finset.sum_congr (s₁ := labels) (s₂ := labels) rfl (fun l hl ↦
    LabelData.residualCoefficients_field hU g hg.radial hg.axial B M hB hM
      (data l) (hd l hl) hx i)
  unfold goodResidual
  rw [hm, hs, hcoef]
  simp only [Pi.add_apply, Finset.sum_apply, Complex.add_re, Complex.re_sum]
  rw [hsumcoef]
  simp only [Finset.sum_sub_distrib]
  ring

/-- At chart points the angular mean of the good residual is the mean residual value. -/
private theorem goodResidual_angularMean {ι : Type*} (labels : Finset ι) (data : ι → LabelData D)
    {U : Set D} (hU : IsOpen U) {g : Frame D} (hg : g.Regular U)
    (B M : D → ComplexVector) (p : D → ℂ) (virtual : D → Fin 3 → ℝ)
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ B y i) U)
    (hM : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ M y i) U) (hp : ContDiffOn ℝ ∞ p U)
    (hd : ∀ l ∈ labels, (data l).Regular U)
    (hdisj : ∀ l ∈ labels, ∀ j ∈ labels, l ≠ j →
      Disjoint (liftDomain U ∩ tsupport (data l).wave)
        (liftDomain U ∩ tsupport (data j).wave))
    (hkp : ∀ l ∈ labels, (data l).angularFrequency ≠ 0)
    {x : D} (hx : x ∈ U) (i : Fin 3) :
    realAngularMean (fun θ ↦ goodResidual labels data g B M p virtual (x, θ) i) =
      meanResidualValue labels data g B M p virtual x i := by
  have he : (fun θ ↦ goodResidual labels data g B M p virtual (x, θ) i) =
      fun θ ↦ (meanCoefficients g B M p i 0 x).re + virtual x i +
        ∑ l ∈ labels, (field ((data l).residualCoefficients g B M i)
          (data l).frequency (data l).phase (data l).angularFrequency (x, θ)).re := by
    funext θ
    exact goodResidual_grouped labels data hU hg B M p virtual hB hM hp hd hdisj
      ⟨hx, mem_univ θ⟩ i
  let F : ι → ℝ → ℝ := fun l θ ↦ (field ((data l).residualCoefficients g B M i)
    (data l).frequency (data l).phase (data l).angularFrequency (x, θ)).re
  have hF (l : ι) : Continuous (F l) :=
    Complex.continuous_re.comp (field_angular_continuous _ _ _ _ _)
  rw [he]
  change realAngularMean (fun θ ↦ (meanCoefficients g B M p i 0 x).re + virtual x i +
    ∑ l ∈ labels, F l θ) = _
  rw [realAngularMean_add (f := fun _ ↦ (meanCoefficients g B M p i 0 x).re + virtual x i)
    (g := fun θ ↦ ∑ l ∈ labels, F l θ) continuous_const
    (continuous_finsetSum labels (fun l _ ↦ hF l)),
    realAngularMean_const, realAngularMean_sum labels F (fun l _ ↦ hF l)]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  exact realAngularMean_field _ _ _ (hkp l hl) x

/-- On the lifted chart the good wave residual is the sum over labels of the real parts of the label
wave residuals. -/
private theorem goodWaveResidual_grouped {ι : Type*} (labels : Finset ι) (data : ι → LabelData D)
    {U : Set D} (hU : IsOpen U) {g : Frame D} (hg : g.Regular U)
    (B M : D → ComplexVector) (p : D → ℂ) (virtual : D → Fin 3 → ℝ)
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ B y i) U)
    (hM : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ M y i) U) (hp : ContDiffOn ℝ ∞ p U)
    (hd : ∀ l ∈ labels, (data l).Regular U)
    (hdisj : ∀ l ∈ labels, ∀ j ∈ labels, l ≠ j →
      Disjoint (liftDomain U ∩ tsupport (data l).wave)
        (liftDomain U ∩ tsupport (data j).wave))
    (hkp : ∀ l ∈ labels, (data l).angularFrequency ≠ 0)
    {x : D × ℝ} (hx : x ∈ liftDomain U) (i : Fin 3) :
    goodWaveResidual labels data g B M p virtual x i =
      ∑ l ∈ labels, (field ((data l).waveResidualCoefficients g B M i)
        (data l).frequency (data l).phase (data l).angularFrequency x).re := by
  rw [goodWaveResidual, goodResidual_grouped labels data hU hg B M p virtual
    hB hM hp hd hdisj hx i, goodResidual_angularMean labels data hU hg B M p virtual
    hB hM hp hd hdisj hkp hx.1 i]
  simp only [meanResidualValue, LabelData.waveResidualCoefficients, field_nonconstant,
    Complex.sub_re, Finset.sum_sub_distrib]
  ring

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The lifted chart is the preimage of the chart under the projection. -/
theorem liftDomain_eq_preimage (U : Set D) :
    liftDomain U = (Prod.fst : D × ℝ → D) ⁻¹' U := by
  ext x
  simp [liftDomain]

/-- The regularity needed for extraction, with separation only inside
the valid lifted open domain. -/
structure ExtractionRegular {ι : Type*} (U : Set D) (c : Context D) (s : State D)
    (labels : ℕ → Finset ι) (blockFamily : ι → HarmonicBlock D)
    (gaussianCoeffs aliasCoeffs : ι → BlockCoefficients D) (n : ℕ) : Prop where
  /-- The context frame is regular on the extraction region. -/
  frame : (contextFrame c n).Regular U
  /-- Every base velocity component is smooth on the extraction region. -/
  base : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ contextBase c n x i) U
  /-- Every mean velocity component is smooth on the extraction region. -/
  mean : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ stateMean s n x i) U
  /-- The state pressure is smooth on the extraction region. -/
  pressure : ContDiffOn ℝ ∞ (s.pressure n) U
  /-- Every active harmonic block has smooth phase, velocity and pressure coefficients. -/
  blocks : ∀ l ∈ labels n, (ofBlock (blockFamily l) (gaussianCoeffs l) (aliasCoeffs l) n).Regular U
  /-- Every active Gaussian coefficient is smooth on the extraction region. -/
  gaussian : ∀ l ∈ labels n, ∀ i, SmoothCoefficients U (gaussianCoeffs l n i)
  /-- Every active alias coefficient is smooth on the extraction region. -/
  aliasError : ∀ l ∈ labels n, ∀ i, SmoothCoefficients U (aliasCoeffs l n i)
  /-- Distinct active blocks have disjoint closed velocity supports within the lifted region. -/
  disjoint : ∀ l ∈ labels n, ∀ j ∈ labels n, l ≠ j →
    Disjoint (liftDomain U ∩ tsupport ((blockFamily l).oscillation n))
      (liftDomain U ∩ tsupport ((blockFamily j).oscillation n))
  /-- Every active block has nonzero angular frequency. -/
  angular_nonzero : ∀ l ∈ labels n, (blockFamily l).angularFrequency n ≠ 0

/-- Regular extraction makes the wave supports of distinct labels disjoint on the lifted chart. -/
private theorem ExtractionRegular.dataDisjoint {ι : Type*} {U : Set D} {c : Context D}
    {s : State D} {labels : ℕ → Finset ι} {blocks : ι → HarmonicBlock D}
    {gaussian aliasCoeffs : ι → BlockCoefficients D} {n : ℕ}
    (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n) :
    ∀ l ∈ labels n, ∀ j ∈ labels n, l ≠ j →
      Disjoint (liftDomain U ∩ tsupport (ofBlock (blocks l) (gaussian l) (aliasCoeffs l) n).wave)
        (liftDomain U ∩ tsupport (ofBlock (blocks j) (gaussian j) (aliasCoeffs j) n).wave) := by
  intro l hl j hj hlj
  simpa only [ofBlock_tsupport_wave] using h.disjoint l hl j hj hlj

/-- Regular extraction persists after erasing the axisymmetric alias. -/
private theorem ExtractionRegular.erase {ι : Type*} {U : Set D} {c : Context D} {s : State D}
    {labels : ℕ → Finset ι} {blocks : ι → HarmonicBlock D}
    {gaussian aliasCoeffs : ι → BlockCoefficients D} {n : ℕ}
    (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n) (axis : MeanVector D) :
    ExtractionRegular U c (AxisymmetricResidualGrouping.eraseAxisymmetricAlias s axis)
      labels blocks gaussian aliasCoeffs n :=
  ⟨h.frame, h.base, h.mean, h.pressure, h.blocks, h.gaussian, h.aliasError,
    h.disjoint, h.angular_nonzero⟩

/-- At chart points the good residual of a represented state is continuous in the angle. -/
private theorem represented_goodResidual_angular_continuous {ι : Type*} {U : Set D}
    (hU : IsOpen U) {c : Context D} {s : State D} {labels : ℕ → Finset ι}
    {blocks : ι → HarmonicBlock D} {gaussian aliasCoeffs : ι → BlockCoefficients D}
    (hrep : BlockRepresentation labels blocks gaussian aliasCoeffs s) {n : ℕ}
    (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n)
    {x : D} (hx : x ∈ U) (i : Fin 3) :
    Continuous (fun θ ↦ stateGoodResidual c s n (x, θ) i) := by
  let data := fun l ↦ ofBlock (blocks l) (gaussian l) (aliasCoeffs l) n
  have he : (fun θ ↦ stateGoodResidual c s n (x, θ) i) =
      fun θ ↦ (meanCoefficients (contextFrame c n) (contextBase c n) (stateMean s n)
        (fun y ↦ (s.pressure n y : ℂ)) i 0 x).re + contextVirtual c n x i +
        ∑ l ∈ labels n, (field ((data l).residualCoefficients (contextFrame c n)
          (contextBase c n) (stateMean s n) i)
          (data l).frequency (data l).phase (data l).angularFrequency (x, θ)).re := by
    funext θ
    rw [hrep.goodResidual_eq c n (x, θ) i]
    exact goodResidual_grouped (labels n) data hU h.frame _ _ _ _ h.base h.mean
      (Complex.ofRealCLM.contDiff.comp_contDiffOn h.pressure)
      h.blocks h.dataDisjoint ⟨hx, mem_univ θ⟩ i
  rw [he]
  exact continuous_const.add (continuous_finsetSum (labels n) (fun l _ ↦
    Complex.continuous_re.comp (field_angular_continuous _ _ _ _ _)))

/-- On the lifted chart the good wave residual of a represented state is the sum of the block
oscillations. -/
private theorem stateGoodWaveResidual_grouped_of_blockRepresentation {ι : Type*} {U : Set D}
    (hU : IsOpen U) {c : Context D} {s : State D} {labels : ℕ → Finset ι}
    {blocks : ι → HarmonicBlock D} {gaussian aliasCoeffs : ι → BlockCoefficients D}
    (hrep : BlockRepresentation labels blocks gaussian aliasCoeffs s) {n : ℕ}
    (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n)
    {x : D × ℝ} (hx : x ∈ liftDomain U) (i : Fin 3) :
    stateGoodWaveResidual c s n x i = ∑ l ∈ labels n,
      (residualBlock c s (blocks l) (gaussian l) (aliasCoeffs l)).oscillation n x i := by
  rw [hrep.goodWaveResidual_eq c n x i]
  exact goodWaveResidual_grouped (labels n) _ hU h.frame _ _ _ _ h.base h.mean
    (Complex.ofRealCLM.contDiff.comp_contDiffOn h.pressure)
    h.blocks h.dataDisjoint h.angular_nonzero hx i

/-- Nonconstant grouping with local support separation and an
arbitrary independent axisymmetric alias. -/
private theorem stateGoodWaveResidual_grouped {ι : Type*} {U : Set D} (hU : IsOpen U)
    {c : Context D} {s : State D} {labels : ℕ → Finset ι}
    {blocks : ι → HarmonicBlock D} {gaussian aliasCoeffs : ι → BlockCoefficients D}
    {axis : MeanVector D}
    (hrep : AxisymmetricResidualGrouping.Representation labels blocks gaussian aliasCoeffs s axis)
    {n : ℕ} (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n)
    {x : D × ℝ} (hx : x ∈ liftDomain U) (i : Fin 3) :
    stateGoodWaveResidual c s n x i = ∑ l ∈ labels n,
      (residualBlock c s (blocks l) (gaussian l) (aliasCoeffs l)).oscillation n x i := by
  have hr := h.erase axis
  have hc := represented_goodResidual_angular_continuous hU hrep.erase hr hx.1 i
  have he := AxisymmetricResidualGrouping.stateGoodWaveResidual_addAxisymmetricAlias c
    (AxisymmetricResidualGrouping.eraseAxisymmetricAlias s axis) axis n x i
    (hc.intervalIntegrable _ _)
  rw [AxisymmetricResidualGrouping.add_eraseAxisymmetricAlias] at he
  rw [he, stateGoodWaveResidual_grouped_of_blockRepresentation hU hrep.erase hr hx i]
  rfl

/-- At chart points the angular average of the good residual is the mean coefficient minus the
axisymmetric alias. -/
theorem stateGoodResidual_angularAverage {ι : Type*} {U : Set D} (hU : IsOpen U)
    {c : Context D} {s : State D} {labels : ℕ → Finset ι}
    {blocks : ι → HarmonicBlock D} {gaussian aliasCoeffs : ι → BlockCoefficients D}
    {axis : MeanVector D}
    (hrep : AxisymmetricResidualGrouping.Representation labels blocks gaussian aliasCoeffs s axis)
    {n : ℕ} (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n)
    {x : D} (hx : x ∈ U) (i : Fin 3) :
    angularAverage (fun m y ↦ stateGoodResidual c s m y i) n x =
      stateMeanCoefficientValue labels blocks gaussian aliasCoeffs c s n x i - axis n x i := by
  have hr := h.erase axis
  have hc := represented_goodResidual_angular_continuous hU hrep.erase hr hx i
  have he := AxisymmetricResidualGrouping.angularAverage_sub_axisymmetric
    (fun m y ↦ stateGoodResidual c (AxisymmetricResidualGrouping.eraseAxisymmetricAlias s axis)
      m y i) (fun m y ↦ axis m y i) n x (hc.intervalIntegrable _ _)
  have hb : (fun m y ↦ stateGoodResidual c
      (AxisymmetricResidualGrouping.eraseAxisymmetricAlias s axis) m y i - axis m y.1 i) =
      (fun m y ↦ stateGoodResidual c s m y i) := by
    funext m y
    rw [AxisymmetricResidualGrouping.stateGoodResidual_eraseAxisymmetricAlias]
    exact add_sub_cancel_right _ _
  have hmean : stateMeanCoefficientValue labels blocks gaussian aliasCoeffs c
      (AxisymmetricResidualGrouping.eraseAxisymmetricAlias s axis) n x i =
      angularAverage (fun m y ↦ stateGoodResidual c
        (AxisymmetricResidualGrouping.eraseAxisymmetricAlias s axis) m y i) n x := by
    simp only [angularAverage]
    simp_rw [hrep.erase.goodResidual_eq c n]
    exact (goodResidual_angularMean (labels n) _ hU hr.frame _ _ _ _ hr.base hr.mean
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hr.pressure)
      hr.blocks hr.dataDisjoint hr.angular_nonzero hx i).symm
  rw [hb, ← hmean, AxisymmetricResidualGrouping.stateMeanCoefficientValue_erase] at he
  exact he

/-- On the lifted chart the full residual is the block oscillations plus the mean coefficient minus
the alias plus the recorded errors. -/
theorem stateFullResidual_reconstructed {ι : Type*} {U : Set D} (hU : IsOpen U)
    {c : Context D} {s : State D} {labels : ℕ → Finset ι}
    {blocks : ι → HarmonicBlock D} {gaussian aliasCoeffs : ι → BlockCoefficients D}
    {axis : MeanVector D}
    (hrep : AxisymmetricResidualGrouping.Representation labels blocks gaussian aliasCoeffs s axis)
    {n : ℕ} (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n)
    {x : D × ℝ} (hx : x ∈ liftDomain U) (i : Fin 3) :
    stateFullResidual c s n x i =
      (∑ l ∈ labels n,
        (residualBlock c s (blocks l) (gaussian l) (aliasCoeffs l)).oscillation n x i) +
      (stateMeanCoefficientValue labels blocks gaussian aliasCoeffs c s n x.1 i - axis n x.1 i) +
      s.errors.total n x i := by
  have he := stateGoodWaveResidual_grouped hU hrep h hx i
  simp only [stateGoodWaveResidual] at he
  rw [stateGoodResidual_angularAverage hU hrep h hx.1 i] at he
  simp only [stateGoodResidual, Pi.sub_apply] at he
  linarith

end NavierStokes.LocalResidualGrouping
