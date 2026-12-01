/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Waves.Primary.Bounds.TargetBounds
import NavierStokes.Waves.Primary.UniformWeights
import NavierStokes.Waves.Periodic.PeriodizedWaveBounds

/-!
# Weighted native estimates for the constructed primary copies

Sections 7.2 to 7.4 of the paper bound every derivative of the pulses,
the covariance amplitudes and the projected pressure with constants that
are uniform over bands, labels and rectangle copies. Those bounds are
stated as `NativeJets`: smooth on each label-dependent slow cell, with every
derivative bounded by a polynomial in the growth function times a fixed
weight. The class is closed under sums, bounded linear maps, bilinear
products, band scalars and affine changes of variables, and every constant
is chosen before the label, its band and the lattice copy. The square-root
estimates keep the vanishing flat weight. These estimates apply to the pulse
matrix and vectors, the phase pressure, the Gaussian cutoff, the copy
coordinates, the prepared prefactor and the native mask.

## Main definitions

* `pulseMatrix`, `pulseVector`, `primaryVelocity`: the pulse data at a slow point.
* `phasePressure`: the projected pressure at the phase point.
* `pulseCutoff`: the outer cutoff.
* `preparedPrefactor`: the prepared prefactor.

## Main results

* `covariance_weights_jets`: jets of the Cramer weights.
* `primaryVelocity_jets`, `projectedPressure_jets`: jets of the primary and its pressure.
* `NativeJets.copy_localJets`: transfer to copy coordinates.
* `nativeMask_jets`, `leadingTarget_jets`: jets of the mask and the leading target.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.4 and the proof of Proposition 7.5, Step 3: the derivative bounds of the pulses and
  their pressure, the bounds (7.25) and the bounds on `aσ`.
-/

noncomputable section

namespace NavierStokes.PrimaryCopyBounds

open Set Function Filter PhaseJetBounds PrimaryPulseBounds WeightedClasses
open scoped Topology ContDiff BigOperators InnerProductSpace

variable {ι : Type*} {D : Type} {E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace NativeJets

variable {V : JetDomain ι D} {w v : ι → D → ℝ} {f g : ι → D → E}

/-- Envelope jets give native jets. -/
theorem of_envelope (hf : EnvelopeJets V.toDomain w f) : NativeJets V w f := by
  refine ⟨hf.nonneg, hf.smooth, fun m ↦ ?_⟩
  obtain ⟨C, hC, p, hb⟩ := hf.bound m
  refine ⟨C, hC, p, fun i x hx j hj ↦ (hb i x hx j hj).trans ?_⟩
  have := V.one_le_scale i
  have := hf.nonneg i x hx
  have := V.scale_le_growth i x hx
  gcongr

/-- Polynomial jets are native jets with weight one. -/
theorem of_polynomial (hf : PolynomialJets V.toDomain f) :
    NativeJets V (fun _ _ ↦ 1) f := of_envelope (EnvelopeJets.of_polynomial hf)

/-- A bounded bilinear map of native jets has native jets with the product weight. -/
theorem bilinear {f : ι → D → E} {g : ι → D → F}
    (hf : NativeJets V w f) (hg : NativeJets V v g) (L : E →L[ℝ] F →L[ℝ] G) :
    NativeJets V (fun i x ↦ w i x * v i x) (fun i x ↦ L (f i x) (g i x)) := by
  refine ⟨fun i x hx ↦ mul_nonneg (hf.nonneg i x hx) (hg.nonneg i x hx),
    fun i ↦ (L.contDiff.comp_contDiffOn (hf.smooth i)).clm_apply (hg.smooth i), ?_⟩
  intro m
  obtain ⟨A, hA, p, ha⟩ := hf.bound m
  obtain ⟨B, hB, q, hb⟩ := hg.bound m
  refine ⟨(‖L‖ + 1) * 2 ^ m * A * B, ?_, p + q, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg L])
            (one_le_pow₀ (by norm_num))) hA) hB
  intro i x hx j hj
  have hG : 0 ≤ V.growth i x := zero_le_one.trans (V.one_le_growth i hx)
  have hw := hf.nonneg i x hx
  have hv := hg.nonneg i x hx
  have h := L.norm_iteratedFDeriv_le_of_bilinear_of_bounds
    ((hf.smooth i).contDiffAt ((V.isOpen i).mem_nhds hx))
    ((hg.smooth i).contDiffAt ((V.isOpen i).mem_nhds hx)) (Core.natCast_le_infty j) hj
    (ha i x hx) (hb i x hx)
  calc
    _ ≤ ‖L‖ * 2 ^ m * (A * V.growth i x ^ p * w i x) *
        (B * V.growth i x ^ q * v i x) := h
    _ ≤ (‖L‖ + 1) * 2 ^ m * (A * V.growth i x ^ p * w i x) *
        (B * V.growth i x ^ q * v i x) := by gcongr; linarith
    _ = _ := by rw [pow_add]; ring

/-- The scalar product `f • g` of native jets has native jets with the product weight. -/
theorem smul {f : ι → D → ℝ} {g : ι → D → E}
    (hf : NativeJets V w f) (hg : NativeJets V v g) :
    NativeJets V (fun i x ↦ w i x * v i x) (fun i x ↦ f i x • g i x) :=
  hf.bilinear hg (ContinuousLinearMap.lsmul ℝ ℝ)

/-- Multiplying native jets by a function with polynomial jets keeps their weight. -/
theorem polynomial_smul {a : ι → D → ℝ} (hf : NativeJets V w f)
    (ha : PolynomialJets V.toDomain a) :
    NativeJets V w (fun i x ↦ a i x • f i x) := by
  simpa only [one_mul] using (of_polynomial ha).smul hf

private theorem polynomial_mul {f a : ι → D → ℝ} (hf : NativeJets V w f)
    (ha : PolynomialJets V.toDomain a) :
    NativeJets V w (fun i x ↦ a i x * f i x) := by
  simpa only [smul_eq_mul] using hf.polynomial_smul ha

/-- Multiplying by a nonnegative band scalar multiplies the weight by it. -/
theorem band_smul (hf : NativeJets V w f) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    NativeJets V (fun i x ↦ a i * w i x) (fun i x ↦ a i • f i x) := by
  refine ⟨fun i x hx ↦ mul_nonneg (ha i) (hf.nonneg i x hx),
    fun i ↦ (hf.smooth i).const_smul _, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bound m
  refine ⟨C, hC, p, ?_⟩
  intro i x hx j hj
  rw [iteratedFDeriv_const_smul_apply'
    (((hf.smooth i).contDiffAt ((V.isOpen i).mem_nhds hx)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)),
    norm_smul (a i) (iteratedFDeriv ℝ j (f i) x), Real.norm_of_nonneg (ha i)]
  exact (mul_le_mul_of_nonneg_left (hb i x hx j hj) (ha i)).trans_eq (by ring)

/-- The exact square root of a vanishing weight is retained.  The lower
bound is proportional to that weight; no positive minimum is introduced. -/
theorem sqrt {g : ι → D → ℝ} (hg : NativeJets V w g)
    (hw : ∀ i x, x ∈ V.carrier i → 0 < w i x)
    {c : ℝ} (hc : 0 < c)
    (hlower : ∀ i x, x ∈ V.carrier i → c * w i x ≤ g i x) :
    NativeJets V (fun i x ↦ Real.sqrt (w i x)) (fun i x ↦ Real.sqrt (g i x)) := by
  have hpos : ∀ i x, x ∈ V.carrier i → 0 < g i x :=
    fun i x hx ↦ (mul_pos hc (hw i x hx)).trans_le (hlower i x hx)
  refine ⟨fun _ _ _ ↦ Real.sqrt_nonneg _,
    fun i ↦ (hg.smooth i).sqrt (fun x hx ↦ (hpos i x hx).ne'), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hg.bound m
  let K := C + c⁻¹ + 1
  have hK : 1 ≤ K := by dsimp [K]; have := inv_pos.mpr hc; linarith
  have hCK : C ≤ K := by dsimp [K]; have := inv_pos.mpr hc; linarith
  have hiK : c⁻¹ ≤ K := by dsimp [K]; linarith
  let A := WeightedQuotients.orderBound (1 / 2) m + 1
  have hA : 1 ≤ A := by dsimp [A]; linarith [WeightedQuotients.orderBound_nonneg (1 / 2) m]
  refine ⟨A * K ^ (2 * m + 1), one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hK),
    p * (2 * m + 1), ?_⟩
  intro i x hx j hj
  have hG := V.one_le_growth i hx
  let B := K * V.growth i x ^ p
  have hKB : K ≤ B := le_mul_of_one_le_right (zero_le_one.trans hK) (one_le_pow₀ hG)
  have hB : 1 ≤ B := hK.trans hKB
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hcb : 1 ≤ c * B := by
    have h : 1 / c ≤ B := by simpa only [one_div] using hiK.trans hKB
    simpa only [mul_comm] using (div_le_iff₀ hc).mp h
  have hlo : w i x / B ≤ g i x := by
    apply (div_le_iff₀ hBpos).mpr
    calc
      w i x = w i x * 1 := (mul_one _).symm
      _ ≤ w i x * (c * B) := mul_le_mul_of_nonneg_left hcb (hw i x hx).le
      _ = (c * w i x) * B := by ring
      _ ≤ g i x * B := mul_le_mul_of_nonneg_right (hlower i x hx) hBpos.le
  have hjets : ∀ k ≤ j, ‖iteratedFDeriv ℝ k (g i) x‖ ≤ w i x * B := by
    intro k hk
    exact (hb i x hx k (hk.trans hj)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK
        (pow_nonneg (zero_le_one.trans hG) _)) (hw i x hx).le).trans_eq (by dsimp [B]; ring))
  have h := WeightedQuotients.sqrt_jet_bound (V.isOpen i) (hg.smooth i)
    (hpos i) hx (hw i x hx) hB j hlo hjets
  have hjA : (j.factorial : ℝ) * WeightedQuotients.coeffBound (1 / 2) j ≤ A :=
    (WeightedQuotients.orderBound_le (1 / 2) hj).trans (by dsimp [A]; linarith)
  calc
    _ ≤ Real.sqrt (w i x) * ((j.factorial : ℝ) * WeightedQuotients.coeffBound (1 / 2) j) *
        B ^ (2 * j + 1) := h
    _ ≤ Real.sqrt (w i x) * A * B ^ (2 * m + 1) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hjA (Real.sqrt_nonneg _)
      · exact pow_le_pow_right₀ hB (by omega)
      · positivity
      · positivity
    _ = _ := by dsimp [B]; rw [mul_pow, ← pow_mul]; ring

end NativeJets

section Covariance

variable {V : JetDomain ι D} {w : ι → D → ℝ}
  {r : ι → ℝ} {H : ι → D → Mat2}
  {T : ι → D → Vec2}

/-- Cramer's formula on the varying native cells.  Only the
normalized matrix has a positive lower bound; the target keeps its weight. -/
private theorem covariance_weights_jets
    (hr : PolynomialJets V.toDomain (fun i _ ↦ r i)) (hrne : ∀ i, r i ≠ 0)
    (hH : ∀ k l, PolynomialJets V.toDomain (fun i x ↦ H i x k l))
    (hT : ∀ k, NativeJets V w (fun i x ↦ T i x k))
    {b M : ℝ} (hb : 0 < b) (hM : 1 ≤ M)
    (hdet : ∀ i x, x ∈ V.carrier i → b ≤ |(normalizedMatrix (r i) (H i x)).det|)
    (hentry : ∀ i x, x ∈ V.carrier i → ∀ k l, |r i * H i x k l| ≤ M)
    (j : Fin 2) : NativeJets V w (fun i x ↦ SmoothCovariance.weights (H i x) (T i x) j) := by
  have hN (k l : Fin 2) := hr.mul (hH k l)
  have hD : PolynomialJets V.toDomain (fun i x ↦ (normalizedMatrix (r i) (H i x)).det) := by
    simpa only [Matrix.det_fin_two, normalizedMatrix] using
      ((hN 0 0).mul (hN 1 1)).sub ((hN 0 1).mul (hN 1 0))
  have hDupper : ∀ i x, x ∈ V.carrier i → |(normalizedMatrix (r i) (H i x)).det| ≤ 2 * M ^ 2 := by
    intro i x hx
    simp only [Matrix.det_fin_two, normalizedMatrix]
    apply (abs_sub _ _).trans
    have h1 := mul_le_mul (hentry i x hx 0 0) (hentry i x hx 1 1)
      (abs_nonneg _) (zero_le_one.trans hM)
    have h2 := mul_le_mul (hentry i x hx 0 1) (hentry i x hx 1 0)
      (abs_nonneg _) (zero_le_one.trans hM)
    simp only [abs_mul] at h1 h2 ⊢
    nlinarith
  have hi := hD.inv hb hdet hDupper
  have hscale := (hr.pow 2).mul hi
  have hP (k l j : Fin 2) : NativeJets V w (fun i x ↦ T i x j * H i x k l) := by
    simpa only [mul_comm] using (hT j).polynomial_mul (hH k l)
  have hnum : NativeJets V w (fun i x ↦ SmoothCovariance.cramerNumerator (H i x) (T i x) j) := by
    fin_cases j
    · have he := (hP 1 1 0).sub (hP 0 1 1)
      simp only [SmoothCovariance.cramerNumerator, mul_comm] at he ⊢
      exact he
    · have he := (hP 0 0 1).sub (hP 1 0 0)
      simp only [SmoothCovariance.cramerNumerator, mul_comm] at he ⊢
      exact he
  apply (hnum.polynomial_mul hscale).congr
  intro i x hx
  apply (weights_eq_normalized (r i) (H i x) (T i x) (hrne i) _ j).symm
  intro he
  have h := hdet i x hx
  rw [normalizedMatrix_det, he, mul_zero, abs_zero] at h
  linarith

end Covariance

section ConstructedPulse

variable {V : JetDomain ι D} {U : Domain ι PhaseCalculus.Slow}

/-- The primary covariance matrix of the two pulses, evaluated at the slow point. -/
noncomputable def pulseMatrix (F : Fin 2 → PhaseConstruction U)
    (pref : Fin 2 → ι → ℝ) (χ : ι → D → PhaseCalculus.Slow × ℝ) :
    ι → D → Mat2 := fun i x ↦
  primaryCovariance pref (fun j ↦ (F j).frame) (fun j ↦ (F j).lam)
    (fun j ↦ (F j).u) (fun j ↦ (F j).L) i (χ i x).1

/-- The normalized pulse of sign `j` at the chart point. -/
noncomputable def pulseVector (F : Fin 2 → PhaseConstruction U)
    (χ : ι → D → PhaseCalculus.Slow × ℝ) (j : Fin 2) : ι → D → ℝ^3 :=
  fun i x ↦ normalizedPulse ((F j).frame i) ((F j).lam i) ((F j).u i) ((F j).L i) (χ i x)

/-- The reference envelope of the pulse of sign `j` at native time `L τ`. -/
noncomputable def pulseEnvelope (F : Fin 2 → PhaseConstruction U)
    (χ : ι → D → PhaseCalculus.Slow × ℝ) (j : Fin 2) : ι → D → ℝ := fun i x ↦
  referenceP ((F j).lam i) ((F j).u i) ((F j).L i) ((F j).L i * (χ i x).2)

/-- The covariance amplitude of sign `j` times the pulse vector. -/
noncomputable def primaryVelocity (F : Fin 2 → PhaseConstruction U)
    (pref : Fin 2 → ι → ℝ) (χ : ι → D → PhaseCalculus.Slow × ℝ) (ε : ι → ℝ)
    (T : ι → D → Vec2) (mask : ι → D → ℝ) (j : Fin 2) :
    ι → D → ℝ^3 := fun i x ↦
  PartitionedCovariance.amplitude (ε i) (mask i x) (pulseMatrix F pref χ i x) (T i x) j •
    pulseVector F χ j i x

/-- The native primary is the homogeneous Volterra pulse, scaled
by the Cramer square root and physical square-root epsilon factor. -/
theorem primaryVelocity_jets (F : Fin 2 → PhaseConstruction U)
    (pref : Fin 2 → ι → ℝ) (χ : ι → D → PhaseCalculus.Slow × ℝ) (ε : ι → ℝ)
    (T : ι → D → Vec2) (mask : ι → D → ℝ) (ζ : ι → D → ℝ)
    (hscale : ∀ i, U.scale i = V.scale i)
    (hχ : PolynomialJets V.toDomain χ)
    (hmap : ∀ i x, x ∈ V.carrier i → χ i x ∈ U.carrier i ×ˢ Ioo (0 : ℝ) 1)
    (hpref : ∀ j, PolynomialJets U (fun i _ ↦ pref j i))
    (hT : ∀ k, NativeJets V ζ (fun i x ↦ T i x k))
    (hm : PolynomialJets V.toDomain mask)
    (hζ : ∀ i x, x ∈ V.carrier i → 0 < ζ i x)
    {b M c : ℝ} (hb : 0 < b) (hM : 1 ≤ M) (hc : 0 < c)
    (hzero : ∀ i x, x ∈ V.carrier i →
      PrimaryCovarianceBounds.ZeroOrderBounds (Real.sqrt (V.scale i)) b M c (ζ i x)
        (pulseMatrix F pref χ i x) (T i x)) (j : Fin 2) :
    NativeJets V (fun i x ↦ Real.sqrt (ε i) * (Real.sqrt (ζ i x) * pulseEnvelope F χ j i x))
      (primaryVelocity F pref χ ε T mask j) := by
  have hr : PolynomialJets V.toDomain (fun i _ ↦ Real.sqrt (V.scale i)) := by
    apply PolynomialJets.const (C := 1) (m := 1) _ le_rfl
    intro i
    have h := V.one_le_scale i
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), one_mul, pow_one]
    nlinarith [Real.sqrt_nonneg (V.scale i), Real.sq_sqrt (zero_le_one.trans h)]
  have hrne (i : ι) : Real.sqrt (V.scale i) ≠ 0 :=
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le (V.one_le_scale i))).ne'
  have hH (k l : Fin 2) : PolynomialJets V.toDomain (fun i x ↦ pulseMatrix F pref χ i x k l) :=
    ((EnvelopeJets.of_polynomial (primaryCovariance_entry_polynomial U pref
      (fun j ↦ (F j).frame) (fun j ↦ (F j).lam) (fun j ↦ (F j).u) (fun j ↦ (F j).L)
      hpref (fun j ↦ (F j).pulse_jets) (fun j ↦ (F j).lam_pos)
      (fun j ↦ (F j).L_pos) k l)).comp
        (hχ.clm (ContinuousLinearMap.fst ℝ PhaseCalculus.Slow ℝ)) hscale
        (fun i x hx ↦ (hmap i x hx).1)).to_polynomial (fun _ _ _ ↦ le_rfl)
  have hw : NativeJets V (fun i x ↦ Real.sqrt (ζ i x))
      (fun i x ↦ SmoothCovariance.amplitudes (pulseMatrix F pref χ i x) (T i x) j) :=
    (covariance_weights_jets hr hrne hH hT hb hM
    (fun i x hx ↦ (hzero i x hx).determinant) (fun i x hx ↦ (hzero i x hx).entries) j).sqrt
    hζ hc (fun i x hx ↦ (hzero i x hx).weight_lower
      (Real.one_le_sqrt.mpr (V.one_le_scale i)) hc.le (hζ i x hx).le j)
  have hu :=
      (hw.smul (NativeJets.of_envelope ((F j).pulse_jets.comp hχ hscale hmap))).polynomial_smul hm
  apply (hu.band_smul (fun i ↦ Real.sqrt (ε i)) (fun i ↦ Real.sqrt_nonneg _)).congr
  intro i x _
  simp only [primaryVelocity, PartitionedCovariance.amplitude, smul_smul]
  congr 1
  ring

end ConstructedPulse

section PressureGain

variable {V : JetDomain ι D} {w : ι → D → ℝ}

/-- The projected pressure gains the inverse-carrier half power when the normal stays between
`b` and `M`. The source is homogeneous, so its pressure source term is zero. -/
private theorem projectedPressure_jets
    {N Ndot u : ι → D → ℝ^3}
    {A : ι → D → ℝ^3 →L[ℝ] ℝ^3}
    (hN : PolynomialJets V.toDomain N) (hNdot : PolynomialJets V.toDomain Ndot)
    (hA : PolynomialJets V.toDomain A) (hu : NativeJets V w u)
    {b M : ℝ} (hb : 0 < b)
    (hlo : ∀ i x, x ∈ V.carrier i → b ≤ ‖N i x‖)
    (hhi : ∀ i x, x ∈ V.carrier i → ‖N i x‖ ≤ M)
    (ε frequency : ι → ℝ) (hε : ∀ i, 0 < ε i)
    {C : ℝ} (hC : 1 ≤ C) (p : ℕ)
    (hfrequency : ∀ i, |1 / frequency i| ≤ C * V.scale i ^ p * Real.sqrt (ε i)) :
    NativeJets V (fun i x ↦ Real.sqrt (ε i) * w i x)
      (fun i ↦ ParticularWaveBounds.projectedPressure (frequency i) (N i) (Ndot i)
        (u i) (fun x ↦ A i x (u i x)) (fun _ ↦ 0)) := by
  have hInv := (hN.inner hN).inv (b := b ^ 2) (M := M ^ 2) (sq_pos_of_pos hb)
    (fun i x hx ↦ by
      rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ hb.le (hlo i x hx) 2)
    (fun i x hx ↦ by
      rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hhi i x hx) 2)
  have hAu : NativeJets V w (fun i x ↦ A i x (u i x)) := by
    have he := (NativeJets.of_polynomial hA).bilinear hu
      (ContinuousLinearMap.apply ℝ ℝ^3).flip
    simp only [one_mul] at he
    exact he
  have hnum : NativeJets V w (fun i x ↦ ⟪N i x, A i x (u i x)⟫_ℝ - ⟪Ndot i x, u i x⟫_ℝ) := by
    have he := ((NativeJets.of_polynomial hN).bilinear hAu (innerSL ℝ)).sub
      ((NativeJets.of_polynomial hNdot).bilinear hu (innerSL ℝ))
    simp only [one_mul] at he
    exact he
  have hpc : NativeJets V w (fun i x ↦ TangentProjection.pressureCoefficient
      (N i x) (Ndot i x) (u i x) (A i x (u i x)) 0) := by
    simpa only [TangentProjection.pressureCoefficient, inner_zero_right, add_zero,
      real_inner_self_eq_norm_sq, div_eq_mul_inv, mul_comm] using hnum.polynomial_mul hInv
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp Complex.ofRealCLM
  have hfreq : NativeJets V (fun i _ ↦ Real.sqrt (ε i)) (fun i _ ↦ 1 / frequency i) := by
    refine ⟨fun i _ _ ↦ (Real.sqrt_pos.mpr (hε i)).le, fun _ ↦ contDiffOn_const,
      fun _ ↦ ⟨C, hC, p, fun i x hx j _ ↦ ?_⟩⟩
    have := V.one_le_scale i
    have := V.scale_le_growth i x hx
    have := (Real.sqrt_pos.mpr (hε i)).le
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (hfrequency i).trans (by gcongr)
    | succ j =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      have := V.one_le_growth i hx
      positivity
  apply (hfreq.smul (hpc.map L)).congr
  intro i x _
  simp [ParticularWaveBounds.projectedPressure, L, Complex.real_smul, div_eq_mul_inv, mul_comm]

end PressureGain

section NativePressure

variable {V : JetDomain ι D} {U : Domain ι PhaseCalculus.Slow}

/-- The phase is evaluated at the physical native time `L*tau`. -/
noncomputable def phasePoint (p : PhaseConstruction U)
    (χ : ι → D → PhaseCalculus.Slow × ℝ) : ι → D → PhaseCalculus.Slow × ℝ :=
  fun i x ↦ ((χ i x).1, p.L i * (χ i x).2)

/-- The projected pressure of a velocity field at the phase point. -/
noncomputable def phasePressure (p : PhaseConstruction U)
    (χ : ι → D → PhaseCalculus.Slow × ℝ) (frequency : ι → ℝ)
    (u : ι → D → ℝ^3) : ι → D → ℂ := fun i ↦
  ParticularWaveBounds.projectedPressure (frequency i)
    (fun x ↦ p.phase.normal i (phasePoint p χ i x))
    (fun x ↦ p.phase.velocity i (phasePoint p χ i x))
    (u i)
    (fun x ↦ PrimaryCopyBridge.baseOperator (p.phase.F i (χ i x).1)
      (p.phase.shear i (phasePoint p χ i x)) (u i x))
    (fun _ ↦ 0)

/-- The projected pressure at the phase point gains the half power `√ε` of the rounded
carrier. The normal, normal motion and shear estimates come from the same base and phase
construction as the homogeneous pulse. -/
theorem phasePressure_carrier_jets (p : PhaseConstruction U)
    (χ : ι → D → PhaseCalculus.Slow × ℝ)
    (hscale : ∀ i, U.scale i = V.scale i) (hχ : PolynomialJets V.toDomain χ)
    (hmap : ∀ i x, x ∈ V.carrier i → χ i x ∈ U.carrier i ×ˢ Ioo (0 : ℝ) 1)
    {w : ι → D → ℝ} {u : ι → D → ℝ^3}
    (hu : NativeJets V w u) (h : ℝ) (hh : 0 ≤ h) (band : ι → ℕ) :
    NativeJets V (fun i x ↦ Real.sqrt (ChartScales.epsilon h (band i)) * w i x)
      (phasePressure p χ (fun i ↦ (ChartScales.carrier h (band i) : ℝ)) u) := by
  have hL : PolynomialJets V.toDomain (fun i _ ↦ p.L i) := by
    apply PolynomialJets.const (C := p.M) (m := 1) _ p.one_le_M
    intro i
    simpa only [Real.norm_eq_abs, pow_one, ← hscale] using
      p.slot i (p.L i) (p.interval i ⟨p.L_pos i |>.le, le_rfl⟩)
  have hp : PolynomialJets V.toDomain (phasePoint p χ) :=
    (hχ.clm (ContinuousLinearMap.fst ℝ PhaseCalculus.Slow ℝ)).pair
      (hL.mul (hχ.clm (ContinuousLinearMap.snd ℝ PhaseCalculus.Slow ℝ)))
  have hm (i : ι) (x : D) (hx : x ∈ V.carrier i) :
      phasePoint p χ i x ∈ (U.slot p.V p.openV).carrier i := by
    have ht := (hmap i x hx).2
    exact ⟨(hmap i x hx).1, p.interval i ⟨mul_nonneg (p.L_pos i).le ht.1.le,
      (mul_le_mul_of_nonneg_left ht.2.le (p.L_pos i).le).trans_eq (mul_one _)⟩⟩
  have hbase := p.phase.polynomial_jets U p.V p.openV p.baseF p.baseG
    p.r_pos p.one_le_M p.constants p.epsilon_ne p.radius p.slot
  have hN := ((EnvelopeJets.of_polynomial hbase.1).comp hp hscale hm).to_polynomial
    (fun _ _ _ ↦ le_rfl)
  have hNd := ((EnvelopeJets.of_polynomial hbase.2.1).comp hp hscale hm).to_polynomial
    (fun _ _ _ ↦ le_rfl)
  have hs := ((EnvelopeJets.of_polynomial hbase.2.2).comp hp hscale hm).to_polynomial
    (fun _ _ _ ↦ le_rfl)
  have hF := ((EnvelopeJets.of_polynomial p.baseF).comp
    (hχ.clm (ContinuousLinearMap.fst ℝ PhaseCalculus.Slow ℝ)) hscale
    (fun i x hx ↦ (hmap i x hx).1)).to_polynomial (fun _ _ _ ↦ le_rfl)
  refine projectedPressure_jets hN hNd ((hF.pair hs).clm PrimaryCopyBridge.baseOperatorFamily)
    hu p.b_pos (fun i x hx ↦ p.normal_range.1 i _ (hm i x hx))
    (fun i x hx ↦ p.normal_range.2 i _ (hm i x hx)) (fun i ↦ ChartScales.epsilon h (band i)) _
    (fun i ↦ ChartScales.epsilon_pos h (band i)) (C := 1) le_rfl 0 (fun i ↦ ?_)
  rw [pow_zero, mul_one, one_mul, abs_of_nonneg (by positivity)]
  exact (ChartScales.carrier_inv_bounds h hh (band i)).2

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The phase pressure is linear in scalar multiples. -/
theorem phasePressure_smul (p : PhaseConstruction U)
    (χ : ι → D → PhaseCalculus.Slow × ℝ) (frequency : ι → ℝ)
    (a : ι → D → ℝ) (u : ι → D → ℝ^3) (i : ι) (x : D) :
    phasePressure p χ frequency (fun i x ↦ a i x • u i x) i x =
      a i x • phasePressure p χ frequency u i x := by
  simp only [phasePressure, ParticularWaveBounds.projectedPressure,
    TangentProjection.pressureCoefficient, map_smul, real_inner_smul_right,
    inner_zero_right, add_zero, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.real_smul]
  ring

end NativePressure

/-! ### The outer slot cutoff -/

/-- The bump centered at `1/2` equal to one within `3/8` and supported within `5/12`. -/
noncomputable def outerBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 3 / 8
  rOut := 5 / 12
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The outer cutoff as a function on the line. -/
noncomputable def pulseCutoff : ℝ → ℝ := outerBump

/-- The outer cutoff is smooth. -/
theorem pulseCutoff_smooth : ContDiff ℝ ∞ pulseCutoff := outerBump.contDiff

/-- The outer cutoff is supported in `[1/12, 11/12]`. -/
theorem pulseCutoff_support : tsupport pulseCutoff ⊆ Icc (1 / 12 : ℝ) (11 / 12) := by
  rw [show tsupport pulseCutoff = Metric.closedBall (1 / 2 : ℝ) (5 / 12) from outerBump.tsupport_eq]
  intro t ht
  have h : |t - 1 / 2| ≤ 5 / 12 := by simpa only [Metric.mem_closedBall, Real.dist_eq] using ht
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- The outer cutoff equals one within `1/3` of `1/2`. -/
theorem pulseCutoff_one {t : ℝ} (ht : |t - 1 / 2| ≤ 1 / 3) : pulseCutoff t = 1 := by
  apply outerBump.one_of_mem_closedBall
  change dist t (1 / 2) ≤ 3 / 8
  rw [Real.dist_eq]
  linarith

/-- The Gaussian tail profile is unchanged by the outer cutoff. -/
theorem profile_mul_pulseCutoff (t : ℝ) :
    GaussianTailFlat.profile t * pulseCutoff t = GaussianTailFlat.profile t := by
  by_cases h : |t - 1 / 2| ≤ 1 / 3
  · rw [pulseCutoff_one h, mul_one]
  · rw [GaussianTailFlat.profile_zero (le_of_not_ge h), zero_mul]

/-- A smooth profile with bounded derivatives, composed with an affine map of polynomial size, has
polynomial jets. -/
theorem affine_profile_jets (U : Domain ι D) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hjets : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ m f t‖ ≤ C)
    (L : ι → D →L[ℝ] ℝ) (c : ι → ℝ) {K : ℝ} (hK : 1 ≤ K) (q : ℕ)
    (hL : ∀ i, ‖L i‖ ≤ K * U.scale i ^ q) :
    PolynomialJets U (fun i x ↦ f (L i x + c i)) := by
  refine ⟨fun i ↦ (hf.comp ((L i).contDiff.add contDiff_const)).contDiffOn, ?_⟩
  intro m
  obtain ⟨C, hC, hb⟩ := GaussianTailFlat.finite_jet_bounds hjets m
  refine ⟨(C + 1) * K ^ m, one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hK), q * m, ?_⟩
  intro i j hj x _
  have hSK : 1 ≤ K * U.scale i ^ q :=
    one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (U.one_le_scale i))
  calc
    _ ≤ ‖iteratedFDeriv ℝ j f (L i x + c i)‖ * ‖L i‖ ^ j :=
      norm_jet_comp_affine isOpen_univ hf.contDiffOn (L i) (c i) (mem_univ _) j
    _ ≤ (C + 1) * (K * U.scale i ^ q) ^ m :=
      mul_le_mul ((hb j hj _).trans (by linarith))
        ((pow_le_pow_left₀ (norm_nonneg _) (hL i) j).trans (pow_le_pow_right₀ hSK hj))
        (by positivity) (by linarith)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

/-- The Gaussian tail profile composed with an affine map of polynomial size has polynomial jets. -/
theorem gaussianCutoff_affine_jets (U : Domain ι D) (L : ι → D →L[ℝ] ℝ)
    (c : ι → ℝ) {K : ℝ} (hK : 1 ≤ K) (q : ℕ)
    (hL : ∀ i, ‖L i‖ ≤ K * U.scale i ^ q) :
    PolynomialJets U (fun i x ↦ GaussianTailFlat.profile (L i x + c i)) :=
  affine_profile_jets U GaussianTailFlat.profile GaussianTailFlat.profile_contDiff
    GaussianTailFlat.profile_jet_bounded L c hK q hL

/-! ### Transfer to the copy coordinates -/

section Copies

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Λ I : Type*} {V : JetDomain ι D} {w : ι → D → ℝ} {f : ι → D → E}

/-- Transfer of a family to copy coordinates through an affine map. -/
noncomputable def affineCopy (f : ι → D → E) (index : Λ → ℕ → ι)
    (L : Λ → ℕ → I → X →L[ℝ] D) (c : Λ → ℕ → I → D) : Λ → ℕ → I → X → E :=
  fun l n i x ↦ f (index l n) (L l n i x + c l n i)

/-- The copy translation is arbitrary.  Only the linear part's uniform
polynomial size matters, so the constants precede the lattice index. -/
theorem NativeJets.copy_localJets (hf : NativeJets V w f)
    (s : StripData X) (W : Λ → ℕ → X → ℝ) (α : ℝ)
    (index : Λ → ℕ → ι) (L : Λ → ℕ → I → X →L[ℝ] D) (c : Λ → ℕ → I → D)
    (K : Λ → ℕ → I → Set X)
    (hmap : ∀ l n i x, x ∈ s.domain → x ∈ K l n i →
      L l n i x + c l n i ∈ V.carrier (index l n))
    {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (a b : ℕ)
    (hgrowth : ∀ l n i x, x ∈ s.domain → x ∈ K l n i →
      V.growth (index l n) (L l n i x + c l n i) ≤ A * s.growth n x ^ a)
    (hlinear : ∀ l n i, ‖L l n i‖ ≤ B * s.slow n ^ b)
    (hweight : ∀ l n i x, x ∈ s.domain → x ∈ K l n i →
      w (index l n) (L l n i x + c l n i) ≤ s.epsilon n ^ α * W l n x) :
    PeriodizedWaveBounds.UniformLocalJets s W α K (affineCopy f index L c) := by
  refine ⟨?_, ?_⟩
  · intro l n i x hx hk
    exact ((hf.smooth (index l n)).contDiffAt
      ((V.isOpen (index l n)).mem_nhds (hmap l n i x hx hk))).comp x
        (((L l n i).contDiff.add contDiff_const).contDiffAt)
  · intro m
    obtain ⟨C, hC, p, hb⟩ := hf.bound m
    refine ⟨C * A ^ p * B ^ m, by positivity, a * p + b * m, ?_⟩
    intro l n i x hx hk j hj
    have hG := s.one_le_growth n x
    have ht := hmap l n i x hx hk
    have hGN := V.one_le_growth (index l n) ht
    have hBs : 1 ≤ B * s.slow n ^ b :=
      one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (s.one_le_slow n))
    have hL : ‖L l n i‖ ^ j ≤ B ^ m * s.growth n x ^ (b * m) := by
      calc
        _ ≤ (B * s.slow n ^ b) ^ m :=
          (pow_le_pow_left₀ (norm_nonneg _) (hlinear l n i) j).trans (pow_le_pow_right₀ hBs hj)
        _ ≤ (B * s.growth n x ^ b) ^ m := by
          apply pow_le_pow_left₀ (zero_le_one.trans hBs)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (zero_le_one.trans (s.one_le_slow n)) (s.slow_le_growth n x) b)
            (zero_le_one.trans hB)
        _ = _ := by rw [mul_pow, ← pow_mul]
    have hu := norm_jet_comp_affine (V.isOpen (index l n)) (hf.smooth (index l n))
      (L l n i) (c l n i) ht j
    change ‖iteratedFDeriv ℝ j (fun x ↦ f (index l n) (L l n i x + c l n i)) x‖ ≤ _
    calc
      _ ≤ ‖iteratedFDeriv ℝ j (f (index l n)) (L l n i x + c l n i)‖ * ‖L l n i‖ ^ j := hu
      _ ≤ (C * V.growth (index l n) (L l n i x + c l n i) ^ p *
          w (index l n) (L l n i x + c l n i)) * (B ^ m * s.growth n x ^ (b * m)) :=
        mul_le_mul (hb _ _ ht j hj) hL (by positivity)
          (mul_nonneg (mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans hGN) _))
            (hf.nonneg _ _ ht))
      _ ≤ (C * (A * s.growth n x ^ a) ^ p * (s.epsilon n ^ α * W l n x)) *
          (B ^ m * s.growth n x ^ (b * m)) := by
        gcongr
        · exact hf.nonneg _ _ ht
        · exact hgrowth l n i x hx hk
        · exact hweight l n i x hx hk
      _ = majorant s (W l) α (C * A ^ p * B ^ m) (a * p + b * m) n x := by
        rw [majorant, mul_pow, ← pow_mul, pow_add]
        ring

end Copies

namespace NativeJets

variable {V : JetDomain ι D} {w : ι → D → ℝ} {f : ι → D → E}

/-- Order-by-order bounds give one bound for each finite jet, with the
constant still preceding the native label. -/
private theorem of_order (hw : ∀ i x, x ∈ V.carrier i → 0 ≤ w i x)
    (hs : ∀ i, ContDiffOn ℝ ∞ (f i) (V.carrier i))
    (hb : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ i x, x ∈ V.carrier i →
      ‖iteratedFDeriv ℝ m (f i) x‖ ≤ C * V.growth i x ^ p * w i x) :
    NativeJets V w f := by
  refine ⟨hw, hs, fun m ↦ ?_⟩
  induction m with
  | zero =>
    obtain ⟨C, hC, p, hp⟩ := hb 0
    refine ⟨C + 1, by linarith, p, fun i x hx j hj ↦ ?_⟩
    obtain rfl := Nat.le_zero.mp hj
    have := V.one_le_growth i hx
    have := hw i x hx
    exact (hp i x hx).trans (by gcongr; linarith)
  | succ m ih =>
    obtain ⟨A, hA, p, ha⟩ := ih
    obtain ⟨B, hB, q, hq⟩ := hb (m + 1)
    refine ⟨A + B, by linarith, p + q, fun i x hx j hj ↦ ?_⟩
    have := V.one_le_growth i hx
    have := hw i x hx
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact (ha i x hx j (Nat.le_of_lt_succ hj)).trans (by gcongr <;> linarith)
    · exact (hq i x hx).trans (by gcongr <;> linarith)

end NativeJets

/-! ### The same-profile prepared construction -/

section Prepared

variable {F₀ : OutgoingProfile.Profile} {W₀ : NominalProfile.Witness F₀}
  (H₀ : NominalConeAssembly.Certificate W₀) {ld : ModulatedProfileAssembly.LoopData W₀}
  (v₀ : ModulatedProfileAssembly.Witness ld)

/-- The full open active annulus, retaining the inverse edge distance. -/
noncomputable def leadingDomain (W : NominalProfile.Witness F₀) (ι : Type*) :
    JetDomain ι SlowBorelBase.Inner where
  carrier := fun _ ↦ Ioo (NominalConeAssembly.activeLeft W)
    (NominalConeAssembly.activeRight W) ×ˢ Ioo (-1 : ℝ) 1
  isOpen := fun _ ↦ isOpen_Ioo.prod isOpen_Ioo
  scale := fun _ ↦ 1
  one_le_scale := fun _ ↦ le_rfl
  growth := fun _ x ↦ max 1 (AnnularSlowBase.edgeDistance W x)⁻¹
  scale_le_growth := fun _ _ _ ↦ le_max_left _ _

private theorem leadingDomain_mem_annulus (i : ι) {x : SlowBorelBase.Inner}
    (hx : x ∈ (leadingDomain W₀ ι).carrier i) : x ∈ AnnularSlowBase.annulus W₀ :=
  ⟨hx.1, hx.2.1.le, hx.2.2.le⟩

/-- Normalized leading stress on a native slow domain, from only
pointwise chart geometry and the inverse-edge growth comparison. -/
theorem leadingTarget_jets (hcone : LeadingStressWeights.FullTrueCone v₀)
    (V : JetDomain ι PhaseCalculus.Slow) {r M qlo qhi : ℝ}
    (hr : 0 < r) (hqlo : 0 < qlo)
    (hgeom : BaseChartJets.GeometryBounds V.toDomain F₀.data.h r M qlo qhi
      (NominalConeAssembly.activeLeft W₀) (NominalConeAssembly.activeRight W₀))
    (hedge : ∀ i p, p ∈ V.carrier i →
      (AnnularSlowBase.edgeDistance W₀ (BaseChartJets.normalizedCoordinates F₀.data.h p).2)⁻¹ ≤
        V.growth i p) :
    NativeJets V (fun _ ↦ PrimaryTargetBounds.movingWeight W₀)
      (fun _ ↦ PrimaryTargetBounds.leadingTarget v₀) := by
  have hcoord := BaseChartJets.polynomial_of_unit
    (BaseChartJets.normalizedCoordinates_polynomial F₀.data.h_pos F₀.data.h_lt_half hqlo hgeom)
  have hinner := hcoord.clm (ContinuousLinearMap.snd ℝ ℝ SlowBorelBase.Inner)
  have hmap (i : ι) : MapsTo (fun p ↦ (BaseChartJets.normalizedCoordinates F₀.data.h p).2)
      (V.carrier i) ((leadingDomain W₀ ι).carrier i) := by
    intro p hp
    exact ⟨hgeom.x_range i p hp, abs_lt.mp (BaseChartJets.normalizedCoordinates_eta
      F₀.data.h_pos F₀.data.h_lt_half (hgeom.time i p hp))⟩
  have hstress : NativeJets (leadingDomain W₀ ι) (fun _ ↦ AnnularSlowBase.weight W₀)
      (fun _ ↦ AnnularSlowBase.leadingStress v₀) := by
    have hweight (i : ι) (x : SlowBorelBase.Inner)
        (hx : x ∈ (leadingDomain W₀ ι).carrier i) : 0 ≤ AnnularSlowBase.weight W₀ x := by
      apply (ActiveAnnulusWeight.radialWeight_pos ?_).le
      have hm := leadingDomain_mem_annulus i hx
      rw [AnnularSlowBase.annulus_eq] at hm
      exact hm.1
    apply NativeJets.of_order hweight
    · intro i x hx
      exact (AnnularSlowBase.leadingStress_smoothAt v₀
        ((NominalConeAssembly.activeLeft_pos W₀).trans hx.1.1)
        ⟨hx.2.1.le, hx.2.2.le⟩).contDiffWithinAt
    · intro m
      obtain ⟨C, hC, p, hb⟩ := AnnularSlowBase.leading_radial_jets v₀ hcone m
      refine ⟨C, hC.le, p, ?_⟩
      intro i x hx
      have he := BaseResidual.activeDelta_bounds
        (show x ∈ BaseResidual.activeWindow (LeadingStressWeights.leftEdge W₀)
          (LeadingStressWeights.rightEdge W₀) from by
          rw [← AnnularSlowBase.annulus_eq]
          exact leadingDomain_mem_annulus i hx)
      calc
        _ ≤ C * AnnularSlowBase.weight W₀ x * (AnnularSlowBase.edgeDistance W₀ x)⁻¹ ^ p :=
          hb x (leadingDomain_mem_annulus i hx)
        _ = C * (AnnularSlowBase.edgeDistance W₀ x)⁻¹ ^ p * AnnularSlowBase.weight W₀ x := by ring
        _ ≤ C * (leadingDomain W₀ ι).growth i x ^ p * AnnularSlowBase.weight W₀ x := by
          have := hweight i x hx
          have : 0 ≤ AnnularSlowBase.edgeDistance W₀ x := he.1.le
          gcongr
          exact le_max_right _ _
  have hlead := hstress.comp hinner hmap
    (fun i p hp ↦ max_le (V.one_le_growth i hp) (hedge i p hp))
  have hplane := hlead.map MovingFrameODE.pairCLM
  have hq := hcoord.clm (ContinuousLinearMap.fst ℝ ℝ SlowBorelBase.Inner)
  have hpower : PolynomialJets V.toDomain (fun _ p ↦
      (BaseChartJets.normalizedCoordinates F₀.data.h p).1 ^
          (-CoordinateAlgebra.A F₀.data.h - 1/2)) := by
    apply hq.compact_comp isOpen_Ioi
      (show ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ (-CoordinateAlgebra.A F₀.data.h - 1/2))
        (Ioi 0) from fun x hx ↦ (contDiffAt_id.rpow_const_of_ne hx.ne').contDiffWithinAt)
      isCompact_Icc (fun x hx ↦ hqlo.trans_le hx.1)
    · intro i p hp
      exact ⟨(hgeom.q_range i p hp).1.le, (hgeom.q_range i p hp).2.le⟩
  have hjets : NativeJets V
      (fun _ p ↦ AnnularSlowBase.weight W₀ (BaseChartJets.normalizedCoordinates F₀.data.h p).2)
      (fun _ ↦ PrimaryTargetBounds.leadingTarget v₀) :=
    (hplane.polynomial_smul hpower).congr fun _ _ _ ↦ rfl
  refine ⟨fun i p _ ↦ PrimaryTargetBounds.movingWeight_nonneg W₀ p, hjets.smooth, ?_⟩
  intro m
  obtain ⟨C, hC, q, hb⟩ := hjets.bound m
  refine ⟨C, hC, q, ?_⟩
  intro i p hp j hj
  rw [PrimaryTargetBounds.movingWeight_eq W₀ (hgeom.time i p hp)
      (hr.trans_le (hgeom.radius i p hp))]
  exact hb i p hp j hj

/-- The prepared prefactor: native prefactor times the time coefficient times the slot length
of the band. -/
noncomputable def preparedPrefactor (r0 : ℝ) (vr vt : Plane) {N : ℕ}
    (_j : Fin 2) (L : PrimaryGeometryAssembly.Index W₀ N) : ℝ :=
  PartitionedCovariance.nativePrefactor vr vt r0 *
    ChartScales.timeCoefficient F₀.data.h (BaseChartJets.cellBand L) *
      ChartScales.slotLength r0 F₀.data.h (BaseChartJets.cellBand L)

/-- The prepared prefactor has polynomial jets, since it equals the constant
`nativePrefactor vr vt r0 * (2 * r0)`. -/
theorem preparedPrefactor_jets (r0 : ℝ) (vr vt : Plane) (N : ℕ) (j : Fin 2) :
    PolynomialJets (PrimaryGeometryAssembly.domain W₀ N)
      (fun L _ ↦ preparedPrefactor r0 vr vt j L) := by
  have h (L : PrimaryGeometryAssembly.Index W₀ N) :
      preparedPrefactor r0 vr vt j L =
          PartitionedCovariance.nativePrefactor vr vt r0 * (2 * r0) := by
    unfold preparedPrefactor ChartScales.slotLength
    field_simp [(ChartScales.timeCoefficient_pos F₀.data.h (BaseChartJets.cellBand L)).ne']
  simpa only [h] using
    (PolynomialJets.const_fixed (D := PrimaryGeometryAssembly.domain W₀ N)
      (PartitionedCovariance.nativePrefactor vr vt r0 * (2 * r0)))

end Prepared

/-! ### Slow-mask jets and zero germs -/

/-- The position map of slow points, as a continuous linear map. -/
private noncomputable def positionCLM : PhaseCalculus.Slow →L[ℝ] SlotColoring.Position :=
  LinearMap.toContinuousLinearMap {
    toFun := PrimaryRepresentatives.position
    map_add' := by intro x y; ext j; fin_cases j <;> rfl
    map_smul' := by intro c x; ext j; fin_cases j <;> rfl }

/-- All derivatives of the squared-partition mask have uniform
polynomial bounds, including every grid node. -/
theorem nativeMask_jets (U : Domain ι PhaseCalculus.Slow)
    (band : ι → ℕ) (grid : ι → SlotColoring.Grid)
    (hband : ∀ i, 1 ≤ band i) (hscale : ∀ i, U.scale i = ChartScales.S (band i)) :
    PolynomialJets U (fun i ↦ PrimaryRepresentatives.nativeMask (band i) (grid i)) := by
  let V := JetDomain.ofDomain U
  have hP : ‖positionCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j ↦ ?_
    fin_cases j
    · exact norm_fst_le x
    · exact (norm_fst_le x.2).trans (norm_snd_le x)
    · exact (norm_snd_le x.2).trans (norm_snd_le x)
  have hb : NativeJets V (fun _ _ ↦ 1)
      (fun i ↦ PrimaryRepresentatives.nativeMask (band i) (grid i)) := by
    apply NativeJets.of_order (fun _ _ _ ↦ zero_le_one)
      (fun i ↦ (PrimaryRepresentatives.nativeMask_smooth (band i) (grid i)).contDiffOn)
    intro m
    obtain ⟨C, hC, hjet⟩ := SquaredPartition.slowMask_all_jet_bounds m
    refine ⟨C, hC.le, 3 * m, ?_⟩
    intro i x _
    calc
      _ ≤ ‖iteratedFDeriv ℝ m (SquaredPartition.slowMask (band i) (grid i))
          (positionCLM x)‖ * ‖positionCLM‖ ^ m :=
        JetBounds.norm_jet_comp_linear isOpen_univ (SquaredPartition.slowMask_smooth _ _).contDiffOn
          positionCLM (mem_univ _) m
      _ ≤ (C * ChartScales.S (band i) ^ (3 * m)) * 1 :=
        mul_le_mul (hjet (band i) (hband i) (grid i) (positionCLM x))
          (pow_le_one₀ (norm_nonneg _) hP) (by positivity)
          (mul_nonneg hC.le (pow_nonneg (ChartScales.S_pos (hband i)).le _))
      _ = C * V.growth i x ^ (3 * m) * 1 := by simp only [V, JetDomain.ofDomain, hscale]
  refine ⟨hb.smooth, ?_⟩
  intro m
  obtain ⟨C, hC, p, hp⟩ := hb.bound m
  exact ⟨C, hC, p, fun i j hj x hx ↦ (hp i x hx j hj).trans_eq (mul_one _)⟩

/-- The native mask composed with a family of polynomial jets has polynomial jets. -/
theorem nativeMask_comp_jets (U : Domain ι D)
    (χ : ι → D → PhaseCalculus.Slow) (hχ : PolynomialJets U χ)
    (band : ι → ℕ) (grid : ι → SlotColoring.Grid)
    (hband : ∀ i, 1 ≤ band i) (hscale : ∀ i, U.scale i = ChartScales.S (band i)) :
    PolynomialJets U (fun i x ↦ PrimaryRepresentatives.nativeMask (band i) (grid i) (χ i x)) := by
  let S : Domain ι PhaseCalculus.Slow := {
    carrier := fun _ ↦ univ
    isOpen := fun _ ↦ isOpen_univ
    scale := U.scale
    one_le_scale := U.one_le_scale }
  exact ((EnvelopeJets.of_polynomial (nativeMask_jets S band grid hband hscale)).comp
    hχ (fun _ ↦ rfl) (fun _ _ _ ↦ mem_univ _)).to_polynomial (fun _ _ _ ↦ le_rfl)

/-- Off the label's enlarged slow cell, its mask has a zero germ.
This is the extension fact needed before applying whole-torus copy bounds. -/
theorem preparedMask_zero_germ {F₀ : OutgoingProfile.Profile} {W₀ : NominalProfile.Witness F₀}
    {N : ℕ} (L : PrimaryGeometryAssembly.Index W₀ N) {p : PhaseCalculus.Slow}
    (hT : 0 < p.2.2) (hout : p ∉ (PrimaryGeometryAssembly.domain W₀ N).carrier L) :
    PrimaryRepresentatives.nativeMask (PrimaryGeometryAssembly.label W₀ L).1
      (PrimaryGeometryAssembly.label W₀ L).2 =ᶠ[𝓝 p] fun _ ↦ 0 := by
  apply notMem_tsupport_iff_eventuallyEq.mp
  intro hs
  apply hout
  exact PrimaryGeometryAssembly.native_support_in_carrier W₀ L ⟨hs, hT⟩

/-! ### The two orientations share one family of constants -/

/-- The jet domain indexed by a sign and a label, ignoring the sign. -/
noncomputable def signDomain (V : JetDomain ι D) : JetDomain (Fin 2 × ι) D where
  carrier i := V.carrier i.2
  isOpen i := V.isOpen i.2
  scale i := V.scale i.2
  one_le_scale i := V.one_le_scale i.2
  growth i := V.growth i.2
  scale_le_growth i := V.scale_le_growth i.2

/-- Native jets for each sign give native jets on the sign domain. -/
theorem NativeJets.both_signs {V : JetDomain ι D}
    {w : Fin 2 → ι → D → ℝ} {f : Fin 2 → ι → D → E}
    (hf : ∀ j, NativeJets V (w j) (f j)) :
    NativeJets (signDomain V) (fun i ↦ w i.1 i.2) (fun i ↦ f i.1 i.2) := by
  refine ⟨fun i ↦ (hf i.1).nonneg i.2, fun i ↦ (hf i.1).smooth i.2, ?_⟩
  intro m
  obtain ⟨A, hA, p, ha⟩ := (hf 0).bound m
  obtain ⟨B, hB, q, hb⟩ := (hf 1).bound m
  refine ⟨A + B, by linarith, p + q, ?_⟩
  intro i x hx k hk
  have hG := V.one_le_growth i.2 hx
  rcases i with ⟨j, i⟩
  fin_cases j
  · exact (ha i x hx k hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (pow_le_pow_right₀ hG (Nat.le_add_right p q))
        (pow_nonneg (zero_le_one.trans hG) p) (by linarith)) ((hf 0).nonneg i x hx))
  · exact (hb i x hx k hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (pow_le_pow_right₀ hG (Nat.le_add_left q p))
        (pow_nonneg (zero_le_one.trans hG) q) (by linarith)) ((hf 1).nonneg i x hx))

end NavierStokes.PrimaryCopyBounds
