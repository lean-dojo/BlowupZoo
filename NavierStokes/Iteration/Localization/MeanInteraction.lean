/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Localization.Bounds
import NavierStokes.Torus.Harmonics.Interaction.WaveInteraction

/-!
# Mean interactions from support-local phase estimates

The mean-wave part of Lemma 9.2 holds on localized wave copies: the nonzero harmonics of
`(w · ∇)v + (v · ∇)w` lie in `W^{α+μ-1/2}` when the mean field has tangential components in `M^μ`
and radial component in `M^{μ+1}`. The phase normal is estimated only on the native phase patch.

Outside that patch the wave coefficients have zero germs, which force the mean interaction to have
a zero germ as well. The resulting residual block classes feed the mean update in the correction
cycle of Proposition 9.6.

## Main definitions

* `LocalMean`: the local class with the edge weight `ζ`.
* `LocalMeanVector`: a mean vector with a radial component one order better.

## Main results

* `local_mean_advects_wave`: mean advection of a local wave is a local wave with the loss of
  Lemma 9.2.
* `local_of_uniform`: a uniform class restricts to a local class on the cells.
* `uniform_realMeanCross_class`: the real mean cross term lies in a uniform class.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 9.2: the interaction of a wave with a mean field.
-/

noncomputable section

namespace NavierStokes.LocalizedMeanInteraction

open Set Function Filter WeightedClasses HarmonicCalculus HarmonicFields
open LocalizedWaveBounds WaveInteractionBounds HarmonicMeanInteraction
open scoped Topology ContDiff BigOperators ComplexConjugate

variable {D : Type} {I E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The local mean class: the local class with the edge weight `ζ`. -/
abbrev LocalMean (s : StripData D) (C : ℕ → I → Set D) (α : ℝ)
    (f : ℕ → I → D → E) : Prop := LocalClass s C (fun _ _ x ↦ s.zeta x) α f

/-- A mean vector with radial component in order `H + 1` and tangential components in order `H`. -/
noncomputable def LocalMeanVector (s : StripData D) (C : ℕ → I → Set D) (H : ℝ)
    (m : ℕ → I → D → ComplexVector) : Prop :=
  LocalMean s C (H + 1) (fun n l x ↦ m n l x 0) ∧
    LocalMean s C H (fun n l x ↦ m n l x 1) ∧
    LocalMean s C H (fun n l x ↦ m n l x 2)

/-- Each component of a local mean vector lies in the local mean class. -/
private theorem localMean_component {s : StripData D} {C : ℕ → I → Set D} {H : ℝ}
    {m : ℕ → I → D → ComplexVector} (hm : LocalMeanVector s C H m) (i : Fin 3) :
    LocalMean s C H (fun n l x ↦ m n l x i) := by
  fin_cases i
  · exact hm.1.mono_exponent (by linarith)
  · exact hm.2.1
  · exact hm.2.2

/-- Local classes are closed under complex multiplication, with added orders. -/
private theorem local_cmul {s : StripData D} {C : ℕ → I → Set D}
    {w v : ℕ → I → D → ℝ} {α β : ℝ} {f g : ℕ → I → D → ℂ}
    (hf : LocalClass s C w α f) (hg : LocalClass s C v β g) :
    LocalClass s C (fun n l x ↦ w n l x * v n l x) (α + β)
      (fun n l x ↦ f n l x * g n l x) :=
  hf.bilinear hg (ContinuousLinearMap.mul ℝ ℂ)

/-- A local mean times a local wave is a local wave. -/
private theorem local_mean_wave_cmul {s : StripData D} {C : ℕ → I → Set D}
    {P : ℕ → I → D → ℝ} {α β : ℝ} {f g : ℕ → I → D → ℂ}
    (hf : LocalMean s C α f) (hg : LocalWave s C P β g)
    (hζ : ∀ x ∈ s.domain, s.zeta x ≤ 1) :
    LocalWave s C P (α + β) (fun n l x ↦ f n l x * g n l x) := by
  apply (local_cmul hf hg).mono_weight hg.weight_nonneg
  intro n l x hx _
  exact mul_le_of_le_one_left (hg.weight_nonneg n l x hx) (hζ x hx)

/-- A local wave times a local mean is a local wave. -/
private theorem local_wave_mean_cmul {s : StripData D} {C : ℕ → I → Set D}
    {P : ℕ → I → D → ℝ} {α β : ℝ} {f g : ℕ → I → D → ℂ}
    (hf : LocalWave s C P α f) (hg : LocalMean s C β g)
    (hζ : ∀ x ∈ s.domain, s.zeta x ≤ 1) :
    LocalWave s C P (α + β) (fun n l x ↦ f n l x * g n l x) := by
  simpa only [add_comm β α, mul_comm] using local_mean_wave_cmul hg hf hζ

/-- Differentiating along an unweighted vector field adds its order. -/
private theorem local_along {s : StripData D} {C : ℕ → I → Set D}
    {w : ℕ → I → D → ℝ} {α β : ℝ} {f : ℕ → I → D → E} {V : ℕ → I → D → D}
    (hf : LocalClass s C w α f) (hV : LocalUnweighted s C β V) :
    LocalClass s C w (α + β) (fun n l ↦ along (V n l) (f n l)) := by
  have hh := hV.bilinear hf.fderiv (ContinuousLinearMap.apply ℝ E)
  simp only [one_mul, add_comm β α, ContinuousLinearMap.apply_apply] at hh
  exact hh

/-- Dividing by the radius preserves a local class. -/
private theorem local_div_radius {s : StripData D} {C : ℕ → I → Set D}
    {w : ℕ → I → D → ℝ} {α κ : ℝ} (G : Geometry s κ)
    {f : ℕ → I → D → ℂ} (hf : LocalClass s C w α f) :
    LocalClass s C w α (fun n l x ↦ f n l x / (G.radius n x : ℂ)) := by
  have hi : LocalUnweighted s C 0 (fun n _ x ↦ ((G.radius n x : ℂ))⁻¹) :=
    LocalClass.of_global (inverse_radius_complex G)
  simpa only [zero_add, one_mul, mul_one, div_eq_mul_inv, mul_comm] using local_cmul hi hf

/-- Mean advection of a local wave is a local wave with the loss of Lemma 9.2. -/
theorem local_mean_advects_wave {s : StripData D} {C : ℕ → I → Set D}
    {P : ℕ → I → D → ℝ} {α H κ : ℝ} (G : Geometry s κ) (hκ : κ ≤ 1)
    {m a : ℕ → I → D → ComplexVector} (hm : LocalMeanVector s C H m)
    (ha : ∀ i, LocalWave s C P α (fun n l x ↦ a n l x i))
    (hζ : ∀ x ∈ s.domain, s.zeta x ≤ 1) (i : Fin 3) :
    LocalWave s C P (α + H) (fun n l x ↦
      strippedTransport G (fun n ↦ m n l) (fun n ↦ a n l) n x i) := by
  have hr := local_mean_wave_cmul hm.1
    (local_along (ha i) (LocalClass.of_global G.radial_class)) hζ
  have hr' := hr.mono_exponent (show α + H ≤ H + 1 + (α + -κ) by linarith)
  have hc := local_mean_wave_cmul (local_div_radius G hm.2.1)
    (LocalizedWaveBounds.angular_classes ha i) hζ
  have hc' : LocalWave s C P (α + H) (fun n l x ↦
      m n l x 1 / (G.radius n x : ℂ) * angularGenerator (a n l x) i) := by
    simpa only [add_comm H α] using hc
  have hz := local_mean_wave_cmul hm.2.2
    (local_along (ha i) (LocalClass.of_global G.axial_class)) hζ
  have hz' := hz.mono_exponent (show α + H ≤ H + (α + 1) by linarith)
  exact (hr'.add hc').add hz'

/-- Wave advection of a local mean is a local wave with the loss of Lemma 9.2. -/
private theorem local_wave_advects_mean {s : StripData D} {C : ℕ → I → Set D}
    {P : ℕ → I → D → ℝ} {α H κ : ℝ} (G : Geometry s κ) (hκ : 0 ≤ κ)
    {m a : ℕ → I → D → ComplexVector} (hm : LocalMeanVector s C H m)
    (ha : ∀ i, LocalWave s C P α (fun n l x ↦ a n l x i))
    (hζ : ∀ x ∈ s.domain, s.zeta x ≤ 1) (i : Fin 3) :
    LocalWave s C P (α + H - κ) (fun n l x ↦
      strippedTransport G (fun n ↦ a n l) (fun n ↦ m n l) n x i) := by
  have hr := local_wave_mean_cmul (ha 0)
    (local_along (localMean_component hm i) (LocalClass.of_global G.radial_class)) hζ
  have hr' : LocalWave s C P (α + H - κ) (fun n l x ↦
      a n l x 0 * along (G.radial n) (fun y ↦ m n l y i) x) := by grind
  have hc := local_wave_mean_cmul (local_div_radius G (ha 1))
    (LocalizedWaveBounds.angular_classes (localMean_component hm) i) hζ
  have hc' := hc.mono_exponent (show α + H - κ ≤ α + H by linarith)
  have hz := local_wave_mean_cmul (ha 2)
    (local_along (localMean_component hm i) (LocalClass.of_global G.axial_class)) hζ
  have hz' := hz.mono_exponent (show α + H - κ ≤ α + (H + 1) by linarith)
  exact (hr'.add hc').add hz'

/-- Pairing a local wave with an unweighted normal gives a local wave. -/
private theorem local_normalDot {s : StripData D} {C : ℕ → I → Set D}
    {w : ℕ → I → D → ℝ} {α : ℝ}
    {N : ℕ → I → D → ℝ^3} {a : ℕ → I → D → ComplexVector}
    (hN : ∀ i, LocalUnweighted s C 0 (fun n l x ↦ N n l x i))
    (ha : ∀ i, LocalClass s C w α (fun n l x ↦ a n l x i)) :
    LocalClass s C w α (fun n l x ↦ normalDot (N n l x) (a n l x)) := by
  have hh (i : Fin 3) : LocalClass s C w α
      (fun n l x ↦ (N n l x i : ℂ) * a n l x i) := by
    simpa only [zero_add] using LocalizedWaveBounds.real_mul_complex (hN i) (ha i)
  exact ((hh 0).add (hh 1)).add (hh 2)

/-- The wave-mean interaction coefficient lies in the local wave class. -/
private theorem local_waveMeanCoefficient {s : StripData D} {C : ℕ → I → Set D}
    {P : ℕ → I → D → ℝ} {α H κ : ℝ} (G : Geometry s κ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2)
    {Φ : ℕ → I → D → ℝ} {ν : ℕ → I → ℝ} {m a : ℕ → I → D → ComplexVector}
    (hm : LocalMeanVector s C H m)
    (ha : ∀ i, LocalWave s C P α (fun n l x ↦ a n l x i))
    (hN : ∀ i, LocalUnweighted s C 0 (fun n l x ↦
      phaseNormal (G.radius n) (G.radial n) (G.angular n) (G.axial n) (Φ n l) x i))
    (hν : LocalUnweighted s C (-(1 / 2)) (fun n l _ ↦ ν n l))
    (hζ : ∀ x ∈ s.domain, s.zeta x ≤ 1) (i : Fin 3) :
    LocalWave s C P (α + H - 1 / 2) (fun n l x ↦
      waveMeanCoefficient G (fun n ↦ Φ n l) (fun n ↦ ν n l)
        (fun n ↦ m n l) (fun n ↦ a n l) n x i) := by
  have hma := (local_mean_advects_wave G (by linarith) hm ha hζ i).mono_exponent
    (show α + H - 1 / 2 ≤ α + H by linarith)
  have ham := (local_wave_advects_mean G hκ0 hm ha hζ i).mono_exponent
    (show α + H - 1 / 2 ≤ α + H - κ by linarith)
  have hphase := local_mean_wave_cmul
    (LocalizedWaveBounds.frequency_mul (local_normalDot hN (localMean_component hm)) hν) (ha i) hζ
  have hphase' : LocalWave s C P (α + H - 1 / 2) (fun n l x ↦
      phaseFactor (ν n l) * normalDot
        (phaseNormal (G.radius n) (G.radial n) (G.angular n) (G.axial n) (Φ n l) x)
        (m n l x) * a n l x i) := by grind
  exact (hma.add ham).add hphase'

/-- The real part of a pair of opposite harmonics lies in the local wave class. -/
private theorem local_realCoefficient {s : StripData D} {C : ℕ → I → Set D}
    {P : ℕ → I → D → ℝ} {α : ℝ} (a : ℕ → I → Coefficients D) (j : ℤ)
    (ha : LocalWave s C P α (fun n l x ↦ a n l j x))
    (han : LocalWave s C P α (fun n l x ↦ a n l (-j) x)) :
    LocalWave s C P α (fun n l x ↦ HarmonicResidual.realCoefficients (a n l) j x) := by
  have hh := LocalizedWaveBounds.constant_complex_mul
    (ha.add (han.map (Complex.conjCLE : ℂ →L[ℝ] ℂ))) ((2 : ℂ)⁻¹)
  apply hh.congr
  intro n l x
  exact (HarmonicResidual.realCoefficients_apply (a n l) j x).symm

/-- Nonzero harmonics of a harmonic block amplitude lie in the local wave class. -/
private theorem local_blockAmplitude {s : StripData D} {C : ℕ → I → Set D}
    {P : ℕ → I → D → ℝ} {α : ℝ} {b : I → CorrectionState.HarmonicBlock D}
    (hb : ∀ i j, j ≠ 0 → LocalWave s C P α (fun n l x ↦ (b l).velocity n i j x))
    {j : ℤ} (hj : j ≠ 0) (i : Fin 3) :
    LocalWave s C P α (fun n l x ↦ blockAmplitude (b l) n i j x) :=
  local_realCoefficient (fun n l ↦ (b l).velocity n i) j (hb i j hj)
    (hb i (-j) (neg_ne_zero.mpr hj))

/-- The mean cross term of Lemma 9.2 lies in the local wave class. -/
private theorem local_meanCross {s : StripData D} {C : ℕ → I → Set D}
    {P : ℕ → I → D → ℝ} {α H κ : ℝ}
    (c : CorrectionState.Context D) (ho : MeanIncrementBounds.OperatorBounds s c.operators κ)
    (hκ : κ ≤ 1 / 2) (hR : ∀ x ∈ s.domain, 0 < c.operators.radius x)
    {h : I → MeanIncrementBounds.Triple D} {b : I → CorrectionState.HarmonicBlock D}
    (hm : LocalMeanVector s C H (fun n l ↦ tripleField (h l) n))
    (hb : ∀ i j, j ≠ 0 → LocalWave s C P α (fun n l x ↦ (b l).velocity n i j x))
    (hN : ∀ i, LocalUnweighted s C 0 (fun n l x ↦ slowNormal c ho hR (b l).phase n x i))
    (hk : LocalUnweighted s C (-(1 / 2)) (fun n l _ ↦ (b l).frequency n))
    (hkp : LocalUnweighted s C (-(1 / 2)) (fun n l _ ↦ ((b l).angularFrequency n : ℝ)))
    {j : ℤ} (hj : j ≠ 0) (i : Fin 3) :
    LocalWave s C P (α + H - 1 / 2) (fun n l x ↦ meanCross c (h l) (b l) n i j x) := by
  have ha := local_blockAmplitude hb hj
  have hν : LocalUnweighted s C (-(1 / 2)) (fun n l _ ↦ (b l).frequency n * j) :=
    (LocalizedWaveBounds.constant_real_mul hk j).congr fun _ _ _ ↦ mul_comm _ _
  have hνp : LocalUnweighted s C (-(1 / 2)) (fun n l _ ↦ ((b l).angularFrequency n : ℝ) * j) :=
    (LocalizedWaveBounds.constant_real_mul hkp j).congr fun _ _ _ ↦ mul_comm _ _
  have hs := local_waveMeanCoefficient (slowGeometry c ho hR) ho.kappa_nonneg hκ
    hm ha hN hν ho.weight_le_one i
  have hθ := local_mean_wave_cmul
    (LocalizedWaveBounds.frequency_mul (local_div_radius (slowGeometry c ho hR) hm.2.1)
      hνp) (ha i) ho.weight_le_one
  have hθ' : LocalWave s C P (α + H - 1 / 2)
      (fun n l x ↦ angularCarrierTerm c (b l) (h l) j n x i) := by
    convert! hθ using 1
    ring
  apply (hs.add hθ').congr
  intro n l x
  exact (meanCross_eq c ho hR (h l) (b l) j n x i).symm

/-! ## Zero germs and globalization -/

omit [NormedSpace ℝ D] in
/-- Zero germs of opposite harmonics give a zero germ of their real part. -/
private theorem realCoefficient_zero_germ {a : Coefficients D} {j : ℤ} {x : D}
    (ha : a j =ᶠ[𝓝 x] fun _ ↦ 0) (han : a (-j) =ᶠ[𝓝 x] fun _ ↦ 0) :
    HarmonicResidual.realCoefficients a j =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [ha, han] with y hy hyn
  simp only [HarmonicResidual.realCoefficients_apply, hy, hyn, map_zero, add_zero, mul_zero]

/-- Zero germs of the amplitudes give a zero germ of the cross coefficients. -/
private theorem crossCoefficients_zero_germ (g : HarmonicResidual.Frame D)
    (k : ℝ) (Φ : D → ℝ) (kp : ℤ) (m : D → ComplexVector)
    (a : HarmonicResidual.VectorCoefficients D) (j : ℤ) {x : D}
    (ha : ∀ i, a i j =ᶠ[𝓝 x] fun _ ↦ 0) (i : Fin 3) :
    crossCoefficients g k Φ kp m a i j =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hr (r : Fin 3) : along g.radial (a r j) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    simpa only [PeriodizedWaveBounds.along_zero] using
      ParticularWaveAssembly.along_germ (ha r) g.radial
  have hz (r : Fin 3) : along g.axial (a r j) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    simpa only [PeriodizedWaveBounds.along_zero] using
      ParticularWaveAssembly.along_germ (ha r) g.axial
  filter_upwards [Filter.eventually_all.mpr ha, Filter.eventually_all.mpr hr,
    Filter.eventually_all.mpr hz] with y hay hry hzy
  simp only [crossCoefficients, coeff_add, transport_constant_left, transport_constant_right,
    derivativeCoefficient, hry, hzy, hay]
  fin_cases i <;> simp [angularGenerator]

/-- Zero germs of all nonzero block harmonics give a zero germ of the real mean cross term. -/
private theorem realMeanCross_zero_germ (c : CorrectionState.Context D)
    (h : MeanIncrementBounds.Triple D) (b : CorrectionState.HarmonicBlock D)
    (n : ℕ) {j : ℤ} (hj : j ≠ 0) {x : D}
    (hz : ∀ i k, k ≠ 0 → b.velocity n i k =ᶠ[𝓝 x] fun _ ↦ 0) (i : Fin 3) :
    HarmonicResidual.realCoefficients (meanCross c h b n i) j =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hm (k : ℤ) (hk : k ≠ 0) (hk' : -k ≠ 0) : meanCross c h b n i k =ᶠ[𝓝 x] fun _ ↦ 0 :=
    crossCoefficients_zero_germ (HarmonicResidual.contextFrame c n)
      (b.frequency n) (b.phase n) (b.angularFrequency n) (tripleField h n)
      (blockAmplitude b n) k (fun r ↦ realCoefficient_zero_germ (hz r k hk) (hz r (-k) hk')) i
  exact realCoefficient_zero_germ (hm j hj (neg_ne_zero.mpr hj))
    (hm (-j) (neg_ne_zero.mpr hj) (by simpa using hj))

/-- A uniform class restricts to a local class on the cells. -/
theorem local_of_uniform {s : StripData D} {C : ℕ → I → Set D}
    {w : ℕ → I → D → ℝ} {α : ℝ} {f : I → ℕ → D → E}
    (hf : LabelSumBounds.UniformClass s (fun l n ↦ w n l) α f) :
    LocalClass s C w α (fun n l ↦ f l n) := by
  refine ⟨fun n l x hx ↦ hf.weight_nonneg l n x hx,
    fun n l x hx _ ↦ (hf.smooth l n).contDiffAt (s.isOpen_domain.mem_nhds hx), ?_⟩
  intro m
  obtain ⟨A, hA, p, hb⟩ := hf.bounds m
  exact ⟨A, hA, p, fun n l x hx _ j hj ↦ hb l n x hx j hj⟩

/-- A local class with zero germs off the cells is a uniform class. -/
private theorem uniform_of_supported_local {s : StripData D} {C : ℕ → I → Set D}
    {w : ℕ → I → D → ℝ} {α : ℝ} {f : ℕ → I → D → E}
    (hf : LocalClass s C w α f)
    (hz : ∀ n l x, x ∈ s.domain → x ∉ C n l → f n l =ᶠ[𝓝 x] fun _ ↦ 0) :
    LabelSumBounds.UniformClass s (fun l n ↦ w n l) α (fun l n ↦ f n l) := by
  have hall : LocalClass s (fun _ _ ↦ Set.univ) w α f := hf.enlarge (by grind)
  refine ⟨fun l n x hx ↦ hall.weight_nonneg n l x hx,
    fun l n x hx ↦ (hall.smooth n l x hx (Set.mem_univ x)).contDiffWithinAt, ?_⟩
  intro m
  obtain ⟨A, hA, p, hb⟩ := hall.bounds m
  exact ⟨A, hA, p, fun l n x hx j hj ↦ hb n l x hx (Set.mem_univ x) j hj⟩

/-- The nonzero harmonics of the real mean cross term lie in a uniform class, with constants
chosen before the external label and the band. Only the phase patch carries a normal estimate. -/
theorem uniform_realMeanCross_class {s : StripData D} {C : ℕ → I → Set D}
    {P : ℕ → I → D → ℝ} {α H κ : ℝ}
    (c : CorrectionState.Context D) (ho : MeanIncrementBounds.OperatorBounds s c.operators κ)
    (hκ : κ ≤ 1 / 2) (hR : ∀ x ∈ s.domain, 0 < c.operators.radius x)
    {h : MeanIncrementBounds.Triple D} (hh : MeanIncrementBounds.IncrementBounds s H h)
    {b : I → CorrectionState.HarmonicBlock D}
    (hb : ∀ i j, j ≠ 0 → LabelSumBounds.UniformClass s
      (fun l n x ↦ Real.sqrt (s.zeta x) * P n l x) α (fun l n x ↦ (b l).velocity n i j x))
    (hN : ∀ i, LocalUnweighted s C 0 (fun n l x ↦ slowNormal c ho hR (b l).phase n x i))
    (hk : LocalUnweighted s C (-(1 / 2)) (fun n l _ ↦ (b l).frequency n))
    (hkp : LocalUnweighted s C (-(1 / 2)) (fun n l _ ↦ ((b l).angularFrequency n : ℝ)))
    (hz : ∀ n l x, x ∈ s.domain → x ∉ C n l →
      ∀ i j, j ≠ 0 → (b l).velocity n i j =ᶠ[𝓝 x] fun _ ↦ 0)
    {j : ℤ} (hj : j ≠ 0) (i : Fin 3) :
    LabelSumBounds.UniformClass s (fun l n x ↦ Real.sqrt (s.zeta x) * P n l x)
      (α + H - 1 / 2) (fun l n x ↦
        HarmonicResidual.realCoefficients (meanCross c h (b l) n i) j x) := by
  have hm : LocalMeanVector s C H (fun n (_ : I) ↦ tripleField h n) :=
    ⟨LocalClass.of_global (tripleField_bound hh).1,
      LocalClass.of_global (tripleField_bound hh).2.1,
      LocalClass.of_global (tripleField_bound hh).2.2⟩
  have hc k (hk0 : k ≠ 0) := local_meanCross c ho hκ hR hm
    (fun i j hj ↦ local_of_uniform (hb i j hj)) hN hk hkp hk0 i
  have hr := local_realCoefficient (fun n l ↦ meanCross c h (b l) n i) j
    (hc j hj) (hc (-j) (neg_ne_zero.mpr hj))
  exact uniform_of_supported_local hr (fun n l x hx hC ↦
    realMeanCross_zero_germ c h (b l) n hj (hz n l x hx hC) i)

end NavierStokes.LocalizedMeanInteraction
