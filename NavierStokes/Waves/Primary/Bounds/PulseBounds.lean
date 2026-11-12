/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Pulse.Covariance
import NavierStokes.Waves
import NavierStokes.Waves.Primary.Bounds.PulseCalculus
import CAS.CEGA

/-!
# Weighted bounds for the primary pulses

The primary pulses solve the homogeneous pulse equation of Section 7.2 along
the phase frame of Lemma 7.1. The ODE is reparametrized onto a fixed unit
interval, with its current endpoint as an extra parameter, so the weighted
ODE jet estimate of `NavierStokes.Waves.Primary.Bounds.PulseCalculus` controls
joint derivatives in the parameters and the slot. The fundamental solution
is built from the Gaussian reference envelope and restricted to the phase
domains. It gives the class bounds for the pulse fields, their covariance
integrals and the inverse of the covariance matrix used in Section 7.3. The
last sections treat the cutoff pulse, the canonical pulse and the
factorization of the cutoff equation.

## Main definitions

* `referenceP`, `fundamental`: the reference envelope and fundamental solution.
* `normalizedPulse`, `cutoffPulse`: the pulse on the unit slot and its cutoff.
* `primaryCovariance`: the covariance matrix of the two pulses.
* `PhaseConstruction`: the input data for one sign of the phase construction.
* `canonicalPrimaryPulse`: the pulse made from the primary solution.

## Main results

* `fundamental_eq_primary`: the fundamental solution is the primary solve.
* `PhaseConstruction.pulse_jets`: the pulses have envelope jets.
* `primaryCovariance_eq_canonicalPairMatrix`: the covariance is the pair
  matrix of the canonical pulses.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.4 and Section 7.3: the envelope (7.12), the homogeneous pulses with their bounds,
  and the columns (7.27) of the covariance matrix.
-/

open NavierStokes.PhaseCalculus (Slow)

noncomputable section

namespace NavierStokes.PrimaryPulseBounds

open Set Function
open scoped ContDiff Topology InnerProductSpace BigOperators

/-- The two-dimensional pulse state. -/
abbrev State := ℝ^2

/-- The initial direction `(1, 0)` of the growing pulse. -/
noncomputable def positiveSeed : State := !₂[1, 0]

/-- The seed is a unit vector. -/
private theorem norm_positiveSeed : ‖positiveSeed‖ = 1 := by
  simp [positiveSeed, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The Gaussian reference envelope centered at `L / 2`, with the reference rate. -/
noncomputable def referenceP (lam u L t : ℝ) : ℝ :=
  GaussianEnvelope.envelope (GaussianEnvelope.referenceRate lam u L) (L / 2) t

/-- The reference envelope is positive. -/
theorem referenceP_pos (lam u L t : ℝ) : 0 < referenceP lam u L t :=
  GaussianEnvelope.envelope_pos _ _ _

/-- The reference envelope solves `P' = r P`, with `r` the reference rate. -/
theorem referenceP_hasDerivAt (lam u L t : ℝ) :
    HasDerivAt (referenceP lam u L)
      (GaussianEnvelope.referenceRate lam u L t * referenceP lam u L t) t :=
  ViscousPropagator.hasDerivAt_envelope (ViscousPropagator.continuous_referenceRate lam u L) _ _

/-- On the slot `[0, L]`, the reference envelope is at most one. -/
theorem referenceP_le_one {lam u L t : ℝ} (hlam : 0 < lam)
    (hL : 0 < L) (ht : t ∈ Icc 0 L) : referenceP lam u L t ≤ 1 := by
  apply (GaussianEnvelope.reference_gaussian_bounds hlam hL ht).2.trans
  apply Real.exp_le_one_iff.mpr
  have hc : 0 ≤ u * GaussianEnvelope.referenceMinSlope lam u := by
    unfold GaussianEnvelope.referenceMinSlope
    convert! div_nonneg (mul_nonneg hlam.le (sq_nonneg u))
      (PulseGrowth.dampingDenominator_pos u).le using 1
    ring
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _))
    (by positivity)

section Fundamental

variable {ι : Type*} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The homogeneous pulse started from the seed scaled by the reference envelope at `0`. -/
noncomputable def fundamental (d : PrimaryODE.FrameData Q) (lam u L : ℝ) : Q × ℝ → State :=
  JointODE.reparamSolution 0 (d.coefficient 1)
    (fun _ ↦ referenceP lam u L 0 • positiveSeed) (fun _ ↦ 0)

omit [NormedSpace ℝ Q] in
/-- On the slot, the fundamental solution is the primary solve with the reference envelope. -/
theorem fundamental_eq_primary {d : PrimaryODE.FrameData Q} {lam u L : ℝ} (hL : 0 < L)
    (U : Set Q) (hA : ContinuousOn (d.coefficient 1) (U ×ˢ Icc 0 L))
    {p : Q} (hp : p ∈ U) {t : ℝ} (ht : t ∈ Icc 0 L) :
    fundamental d lam u L (p, t) =
      PrimaryODE.primary hL.le d (fun z ↦ referenceP lam u L z.2) p t := by
  have he := JointODE.reparamSolution_eq_volterraSolution hL.le
    (d.coefficient 1) (fun _ : Q ↦ referenceP lam u L 0 • positiveSeed) (fun _ ↦ 0)
    hA continuousOn_const (z := (p, t)) ⟨hp, ht⟩
  convert! he using 1
  simp only [PrimaryODE.primary, PrimaryODE.solution,
    JointODE.volterraSolution, PrimaryODE.FrameData.forcing_zero_function]
  congr 2
  ext k
  fin_cases k <;> simp [PrimaryODE.primarySeed, positiveSeed]

end Fundamental

section NormalizeSlot

variable {ι : Type*} {Q H : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Changing v to Lθ costs polynomial factors only and preserves the exact
Gaussian weight at v=Lθ. -/
private theorem EnvelopeJets.normalize_slot
    (D : PhaseJetBounds.Domain ι Q) (L : ι → ℝ) (hL : ∀ i, 0 < L i)
    {w : ι → Q × ℝ → ℝ} {f : ι → Q × ℝ → H}
    (hf : EnvelopeJets (productDomain D (fun i ↦ Ioo 0 (L i)) (fun _ ↦ isOpen_Ioo)) w f)
    {M : ℝ} (hM : 1 ≤ M) (hslot : ∀ i, L i ≤ M * D.scale i) :
    EnvelopeJets (productDomain D (fun _ ↦ Ioo (0 : ℝ) 1) (fun _ ↦ isOpen_Ioo))
      (fun i z ↦ w i (z.1, L i * z.2)) (fun i z ↦ f i (z.1, L i * z.2)) := by
  refine hf.precomp_linear
    (D := productDomain D (fun _ ↦ Ioo (0 : ℝ) 1) (fun _ ↦ isOpen_Ioo))
    (fun i ↦ timeLinear (L i)) (fun _ ↦ rfl) ?_
    (show 1 ≤ M + 1 by linarith) (k := 1) ?_
  · intro i z hz
    refine ⟨hz.1, ?_, ?_⟩
    · exact mul_pos (hL i) hz.2.1
    · change L i * z.2 < L i
      nlinarith [hL i, hz.2.2]
  · intro i
    apply (norm_timeLinear_le_max (L i)).trans
    rw [abs_of_pos (hL i), pow_one]
    change max 1 (L i) ≤ (M + 1) * D.scale i
    apply max_le
    · nlinarith [D.one_le_scale i]
    · nlinarith [hslot i, D.one_le_scale i]

end NormalizeSlot

section GeometrySynthesis

variable {ι : Type*} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Column `j` of the synthesis map from pulse states to ambient vectors: the packed frame
combination with the eigenvector sign of `j`. -/
noncomputable def synthesisColumn (d : PrimaryODE.FrameData Q) (j : Fin 2) (z : Q × ℝ) : ℝ^3 :=
  MovingFrameODE.pack 1 ((-d.rho z) • d.frame z 0 +
    (if j = 0 then d.eigenvector z else -d.eigenvector z) • d.frame z 1)

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- The ambient lift is the combination of the two synthesis columns. -/
theorem ambient_eq_synthesis (d : PrimaryODE.FrameData Q) (z : Q × ℝ) (w : State) :
    d.ambient z w = w 0 • synthesisColumn d 0 z + w 1 • synthesisColumn d 1 z := by
  ext i
  fin_cases i <;>
    simp [PrimaryODE.FrameData.ambient, MovingFrameODE.tangent, MovingFrameODE.pack,
        synthesisColumn] <;> ring

/-- The synthesis columns have polynomial jets when the frame does. -/
theorem synthesisColumn_polynomial {D : PhaseJetBounds.Domain ι (Q × ℝ)}
    {d : ι → PrimaryODE.FrameData Q} (hd : PhaseJetBounds.FrameJets D d) (j : Fin 2) :
    PhaseJetBounds.PolynomialJets D (fun i ↦ synthesisColumn (d i) j) := by
  have hk := hd.rho.neg.smul hd.K
  have hn := hd.eigenvector.smul hd.N
  fin_cases j
  · exact ((PhaseJetBounds.PolynomialJets.const_fixed (D := D) (1 : ℝ)).pair (hk.add hn)).clm
      MovingFrameODE.packCLM
  · apply (((PhaseJetBounds.PolynomialJets.const_fixed (D := D) (1 : ℝ)).pair
      (hk.sub hn)).clm MovingFrameODE.packCLM).congr
    intro i x _
    change MovingFrameODE.pack 1 ((-(d i).rho x) • (d i).frame x 0 -
      (d i).eigenvector x • (d i).frame x 1) = synthesisColumn (d i) 1 x
    simp [synthesisColumn, sub_eq_add_neg, neg_smul]

end GeometrySynthesis

section DomainRestriction

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Envelope jets restrict to smaller carriers with the same scales. -/
theorem EnvelopeJets.restrict {D D' : PhaseJetBounds.Domain ι E} {w : ι → E → ℝ}
    {f : ι → E → F} (hf : EnvelopeJets D w f)
    (hscale : ∀ i, D.scale i = D'.scale i) (hsub : ∀ i, D'.carrier i ⊆ D.carrier i) :
    EnvelopeJets D' w f := by
  refine ⟨fun i x hx ↦ hf.nonneg i x (hsub i hx), fun i ↦ (hf.smooth i).mono (hsub i), ?_⟩
  intro N
  obtain ⟨C, hC, m, hm⟩ := hf.bound N
  refine ⟨C, hC, m, ?_⟩
  intro i x hx j hj
  simpa only [hscale i] using hm i x (hsub i hx) j hj

end DomainRestriction

section CovarianceIntegrals

variable {ι : Type*} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The two normalized-slot integrals making up each covariance
column. The prefactor includes the native Haar factor and ci times L. -/
noncomputable def covarianceMatrix (a b : ℝ) (pref : Fin 2 → ι → ℝ)
    (ψ : Fin 2 → ι → Q × ℝ → ℝ) (v : Fin 2 → ι → Q × ℝ → ℝ^3)
    (n : ι) (p : Q) : Mat2 :=
  fun r c ↦ pref c n * ∫ t in a..b, (ψ c n (p, t)) ^ 2 *
    (v c n (p, t) 0 * v c n (p, t) r.succ)

end CovarianceIntegrals

section CovarianceInverse

open WeightedClasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : StripData E}

/-- The matrix `H` scaled entrywise by `r`. -/
noncomputable def normalizedMatrix (r : ℝ) (H : Mat2) :
    Mat2 := fun i j ↦ r * H i j

/-- Scaling a `2 × 2` matrix entrywise by `r` multiplies its determinant by `r ^ 2`. -/
theorem normalizedMatrix_det (r : ℝ) (H : Mat2) :
    (normalizedMatrix r H).det = r ^ 2 * H.det := by
  simp only [Matrix.det_fin_two, normalizedMatrix]
  ring

/-- Cramer weights of `H` written through the determinant of the scaled matrix. -/
theorem weights_eq_normalized (r : ℝ) (H : Mat2)
    (T : Vec2) (hr : r ≠ 0) (hH : H.det ≠ 0) (j : Fin 2) :
    SmoothCovariance.weights H T j =
      (r ^ 2 * (normalizedMatrix r H).det⁻¹) * SmoothCovariance.cramerNumerator H T j := by
  rw [SmoothCovariance.weights, normalizedMatrix_det]
  field_simp

/-- The paper's normalization r=√S is a frozen polynomial family. -/
theorem sqrt_slow_polynomial (s : StripData E) :
    PhaseJetBounds.PolynomialJets (CurlClassBounds.phaseDomain s)
      (fun n _ ↦ Real.sqrt (s.slow n)) := by
  apply PhaseJetBounds.PolynomialJets.const _ (C := 1) (m := 1) le_rfl
  intro n
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), one_mul, pow_one,
    CurlClassBounds.phaseDomain]
  have hs := s.one_le_slow n
  have hsq := Real.sq_sqrt (zero_le_one.trans hs)
  nlinarith [Real.sqrt_nonneg (s.slow n)]

end CovarianceInverse

section EnvelopeAlgebra

variable {ι : Type*} {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {D : PhaseJetBounds.Domain ι E} {w : ι → E → ℝ}

/-- Envelope jets transfer along equality on the carriers. -/
theorem EnvelopeJets.congr {f g : ι → E → F} (hf : EnvelopeJets D w f)
    (hfg : ∀ i, EqOn (f i) (g i) (D.carrier i)) : EnvelopeJets D w g :=
  iff_nativeJets.mpr ((iff_nativeJets.mp hf).congr hfg)

/-- Envelope jets are preserved by a continuous linear map. -/
theorem EnvelopeJets.map {f : ι → E → F} (hf : EnvelopeJets D w f)
    (L : F →L[ℝ] G) : EnvelopeJets D w (fun i x ↦ L (f i x)) :=
  iff_nativeJets.mpr ((iff_nativeJets.mp hf).map L)

/-- Envelope jets are closed under addition. -/
theorem EnvelopeJets.add {f g : ι → E → F}
    (hf : EnvelopeJets D w f) (hg : EnvelopeJets D w g) :
    EnvelopeJets D w (fun i x ↦ f i x + g i x) :=
  iff_nativeJets.mpr ((iff_nativeJets.mp hf).add (iff_nativeJets.mp hg))

/-- Multiplying by a polynomial-jet geometric factor preserves the
full envelope, including weights which can become arbitrarily small. -/
theorem EnvelopeJets.smul_polynomial {a : ι → E → ℝ} {f : ι → E → F}
    (ha : EnvelopeJets D w a) (hf : PhaseJetBounds.PolynomialJets D f) :
    EnvelopeJets D w (fun i x ↦ a i x • f i x) := by
  refine ⟨ha.nonneg, fun i ↦ (ha.smooth i).smul (hf.smooth i), ?_⟩
  intro N
  obtain ⟨A, hA, m, hm⟩ := ha.bound N
  obtain ⟨B, hB, k, hk⟩ := hf.bound N
  refine ⟨(2 : ℝ) ^ N * A * B, ?_, m + k, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA) hB
  intro i x hx j hj
  calc
    _ ≤ (2 : ℝ) ^ N * (A * D.scale i ^ m * w i x) * (B * D.scale i ^ k) :=
      Core.norm_iteratedFDeriv_smul_le_of_bounds
        ((ha.smooth i).contDiffAt ((D.isOpen i).mem_nhds hx))
        ((hf.smooth i).contDiffAt ((D.isOpen i).mem_nhds hx)) (Core.natCast_le_infty j) hj
        (hm i x hx) (fun l hl ↦ hk i l hl x hx)
    _ = _ := by rw [pow_add]; ring

end EnvelopeAlgebra

section Ambient

variable {ι : Type*} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The ambient pulse on the unit slot, with time rescaled by `L`. -/
noncomputable def normalizedPulse (d : PrimaryODE.FrameData Q) (lam u L : ℝ)
    (z : Q × ℝ) : ℝ^3 :=
  d.ambient (z.1, L * z.2) (fundamental d lam u L (z.1, L * z.2))

end Ambient

section Covariance

open MeasureTheory

variable {ι : Type*} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The covariance matrix is made from the two constructed ambient pulses,
with the fixed smooth middle cutoff. -/
noncomputable def primaryCovariance (pref : Fin 2 → ι → ℝ)
    (d : Fin 2 → ι → PrimaryODE.FrameData Q) (lam u L : Fin 2 → ι → ℝ) :
    ι → Q → Mat2 :=
  covarianceMatrix (1 / 10) (9 / 10) pref
    (fun _ _ z ↦ GaussianTailFlat.profile z.2)
    (fun c n ↦ normalizedPulse (d c n) (lam c n) (u c n) (L c n))

/-- The entries of the primary covariance have polynomial jets. -/
theorem primaryCovariance_entry_polynomial
    (D : PhaseJetBounds.Domain ι Q)
    (pref : Fin 2 → ι → ℝ) (d : Fin 2 → ι → PrimaryODE.FrameData Q)
    (lam u L : Fin 2 → ι → ℝ)
    (hpref : ∀ c, PhaseJetBounds.PolynomialJets D (fun n _ ↦ pref c n))
    (hpulse : ∀ c, EnvelopeJets
      (productDomain D (fun _ ↦ Ioo (0 : ℝ) 1) (fun _ ↦ isOpen_Ioo))
      (fun i z ↦ referenceP (lam c i) (u c i) (L c i) (L c i * z.2))
      (fun i ↦ normalizedPulse (d c i) (lam c i) (u c i) (L c i)))
    (hlam : ∀ c i, 0 < lam c i) (hL : ∀ c i, 0 < L c i)
    (r c : Fin 2) :
    PhaseJetBounds.PolynomialJets D (fun n p ↦ primaryCovariance pref d lam u L n p r c) := by
  let P := productDomain D (fun _ ↦ Ioo (0 : ℝ) 1) (fun _ ↦ isOpen_Ioo)
  have ht : PhaseJetBounds.PolynomialJets P (fun _ z ↦ z.2) := by
    simpa only [ContinuousLinearMap.coe_snd', add_zero] using
      (PhaseJetBounds.PolynomialJets.affine (D := P)
        (ContinuousLinearMap.snd ℝ Q ℝ) (fun _ ↦ 0) (C := 1) (m := 0) le_rfl
        (fun _ z hz ↦ by cas))
  have hψ := ht.compact_comp isOpen_univ GaussianTailFlat.profile_contDiff.contDiffOn
    isCompact_Icc (subset_univ _) (fun _ _ hz ↦ ⟨hz.2.1.le, hz.2.2.le⟩)
  have hv : PhaseJetBounds.PolynomialJets P
      (fun i ↦ normalizedPulse (d c i) (lam c i) (u c i) (L c i)) :=
    (hpulse c).to_polynomial fun i z hz ↦ referenceP_le_one (hlam c i) (hL c i)
      ⟨mul_nonneg (hL c i).le hz.2.1.le, by nlinarith [hL c i, hz.2.2]⟩
  exact (hpref c).mul (intervalIntegral_polynomial D (fun _ ↦ Ioo (0 : ℝ) 1)
    (fun _ ↦ isOpen_Ioo) (by norm_num) (fun _ t ht ↦ by constructor <;> linarith [ht.1, ht.2])
    ((hψ.pow 2).mul ((hv.clm (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0)).mul
      (hv.clm (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) r.succ)))))

/-- The flat Gaussian-tail profile is supported in `(1/10, 9/10]`. -/
private theorem profile_support_covariance_interval :
    support GaussianTailFlat.profile ⊆ Ioc (1 / 10 : ℝ) (9 / 10) := by
  intro t ht
  have hd : |t - 1 / 2| < 1 / 3 := by
    by_contra hn
    exact ht (GaussianTailFlat.profile_zero (le_of_not_gt hn))
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hd
  constructor <;> linarith

/-- Exact change of variables from the physical slot to the fixed middle
interval. The integrand identity is needed only where the cutoff is
nonzero. -/
private theorem pulseColumn_normalization
    {a b L : ℝ} (hL : 0 < L) (ci : ℝ) (ψ x : ℝ → ℝ)
    (t : ℝ → Vec2) (χ : ℝ → ℝ) (v : ℝ → ℝ^3)
    (hχ : support χ ⊆ Ioc a b) (r : Fin 2)
    (hmatch : ∀ s, ψ s ^ 2 * x s * t s r =
      χ (s / L) ^ 2 * (v (s / L) 0 * v (s / L) r.succ)) :
    PulseCovariance.pulseColumn ci ψ x t r =
      ci * L * ∫ s in a..b, χ s ^ 2 * (v s 0 * v s r.succ) := by
  let g := fun s ↦ χ s ^ 2 * (v s 0 * v s r.succ)
  have hsupp : support g ⊆ Ioc a b := by
    intro s hs
    apply hχ
    intro hz
    apply hs
    simp [g, hz]
  unfold PulseCovariance.pulseColumn
  calc
    _ = ci * ∫ s : ℝ, g (s / L) := by grind
    _ = ci * (L * ∫ s : ℝ, g s) := by
      rw [Measure.integral_comp_div, abs_of_pos hL, smul_eq_mul]
    _ = _ := by
      rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
      dsimp [g]
      ring

end Covariance

section Localization

open Filter

variable {ι : Type*} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multiplying by a factor with polynomial jets preserves envelope jets. -/
theorem EnvelopeJets.polynomial_smul {D : PhaseJetBounds.Domain ι E}
    {w : ι → E → ℝ} {a : ι → E → ℝ} {f : ι → E → F}
    (hf : EnvelopeJets D w f) (ha : PhaseJetBounds.PolynomialJets D a) :
    EnvelopeJets D w (fun i x ↦ a i x • f i x) := by
  refine ⟨hf.nonneg, fun i ↦ (ha.smooth i).smul (hf.smooth i), ?_⟩
  intro N
  obtain ⟨A, hA, m, hm⟩ := ha.bound N
  obtain ⟨B, hB, k, hk⟩ := hf.bound N
  refine ⟨(2 : ℝ) ^ N * A * B, ?_, m + k, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA) hB
  intro i x hx j hj
  calc
    _ ≤ (2 : ℝ) ^ N * (A * D.scale i ^ m) * (B * D.scale i ^ k * w i x) :=
      Core.norm_iteratedFDeriv_smul_le_of_bounds
        ((ha.smooth i).contDiffAt ((D.isOpen i).mem_nhds hx))
        ((hf.smooth i).contDiffAt ((D.isOpen i).mem_nhds hx)) (Core.natCast_le_infty j) hj
        (fun l hl ↦ hm i l hl x hx) (hk i x hx)
    _ = _ := by rw [pow_add]; ring

end Localization

section CutoffPulse

variable {ι : Type*} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The normalized pulse multiplied by the flat slot profile. -/
noncomputable def cutoffPulse (d : PrimaryODE.FrameData Q) (lam u L : ℝ)
    (z : Q × ℝ) : ℝ^3 :=
  GaussianTailFlat.profile z.2 • normalizedPulse d lam u L z

end CutoffPulse

section ChartAssembly

open WeightedClasses

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The primary covariance evaluated through the chart `χ`. -/
noncomputable def chartCovariance
    (pref : Fin 2 → ℕ → ℝ) (d : Fin 2 → ℕ → PrimaryODE.FrameData Q)
    (lam u L : Fin 2 → ℕ → ℝ) (χ : ℕ → E → Q × ℝ) :
    ℕ → E → Mat2 := fun n x ↦ primaryCovariance pref d lam u L n (χ n x).1

end ChartAssembly

section PhaseConstruction

open PhaseJetBounds WeightedClasses

variable {ι : Type*}

/-- Input data for one sign of the phase construction: the phase, the label
parameters and the order-zero moving-frame error estimates. -/
structure PhaseConstruction (D : Domain ι Slow) where
  /-- The phase family of the labels. -/
  phase : PhaseFamily ι
  /-- The open set of slot times of each label. -/
  V : ι → Set ℝ
  /-- Each pulse parameter domain is open. -/
  openV : ∀ i, IsOpen (V i)
  /-- The growth rate `λ` of each label. -/
  lam : ι → ℝ
  /-- The amplitude `c₀` of the reference profile of each label. -/
  c0 : ι → ℝ
  /-- The schedule magnitude `u` of each label. -/
  u : ι → ℝ
  /-- The slot length `L` of each label. -/
  L : ι → ℝ
  /-- The viscous damping scale of each label. -/
  viscosity : ι → ℝ
  /-- The magnitude `B` of the approximate normal `pack (B * slope) (B • K)`. -/
  B : ι → ℝ
  /-- The unit angular-axial direction of the approximate normal. -/
  K : ι → ℝ^2
  /-- The radial slope of the approximate normal. -/
  slope : ι → Slow × ℝ → ℝ
  /-- The pointwise error between the normal and its approximation. -/
  error : ι → Slow × ℝ → ℝ
  /-- A positive lower bound for the radius on every carrier. -/
  r : ℝ
  /-- A positive lower bound for `|c₀|` and for `B / 2`. -/
  b : ℝ
  /-- The common upper bound for the parameters. -/
  M : ℝ
  /-- The constant in the modal error bounds `C / scale`. -/
  C : ℝ
  /-- The constant in the damping error bound `E / scale`. -/
  E : ℝ
  /-- The radial lower bound is positive. -/
  r_pos : 0 < r
  /-- The modal nondegeneracy constant is positive. -/
  b_pos : 0 < b
  /-- The common coefficient bound is at least one. -/
  one_le_M : 1 ≤ M
  /-- The modal error constant is nonnegative. -/
  C_nonneg : 0 ≤ C
  /-- The damping error constant is nonnegative. -/
  E_nonneg : 0 ≤ E
  /-- The first base phase has polynomial jet bounds on the indexed domains. -/
  baseF : PolynomialJets D phase.F
  /-- The second base phase has polynomial jet bounds on the indexed domains. -/
  baseG : PolynomialJets D phase.G
  /-- All four phase constants are bounded in absolute value by `M`. -/
  constants : ∀ i, |phase.epsilon i| ≤ M ∧ |phase.p i| ≤ M ∧
    |phase.pz i| ≤ M ∧ |phase.x0 i| ≤ M
  /-- Every phase epsilon parameter is nonzero. -/
  epsilon_ne : ∀ i, phase.epsilon i ≠ 0
  /-- The absolute radial coordinate lies between the positive floor and `M`. -/
  radius : ∀ i, ∀ q ∈ D.carrier i, r ≤ |q.1| ∧ |q.1| ≤ M
  /-- Each pulse parameter is bounded by `M` times its domain scale. -/
  slot : ∀ i, ∀ v ∈ V i, |v| ≤ M * D.scale i
  /-- Every growth-rate parameter has absolute value at most `M`. -/
  lam_bound : ∀ i, |lam i| ≤ M
  /-- Each modal coefficient has absolute value between `b` and `M`. -/
  c0_bound : ∀ i, b ≤ |c0 i| ∧ |c0 i| ≤ M
  /-- Each propagation-speed parameter has absolute value at most `M`. -/
  u_bound : ∀ i, |u i| ≤ M
  /-- The scaled propagation speed divided by pulse length is at most `M`. -/
  rate_bound : ∀ i, |u i / L i| * D.scale i ≤ M
  /-- Each viscosity parameter has absolute value at most `M`. -/
  viscosity_bound : ∀ i, |viscosity i| ≤ M
  /-- Every normal amplitude lies between `2b` and `M`. -/
  B_bound : ∀ i, 2 * b ≤ B i ∧ B i ≤ M
  /-- Every reference direction has norm one. -/
  K_unit : ∀ i, ‖K i‖ = 1
  /-- The reference slope has absolute value at most `M` on each pulse slot. -/
  slope_bound : ∀ i, ∀ z ∈ (D.slot V openV).carrier i, |slope i z| ≤ M
  /-- The normal error is at most half the reference normal amplitude. -/
  error_small : ∀ i, ∀ z ∈ (D.slot V openV).carrier i, error i z ≤ B i / 2
  /-- The phase normal lies within the stated error of its moving-frame model. -/
  normal_close : ∀ i, ∀ z ∈ (D.slot V openV).carrier i,
    ‖phase.normal i z - MovingFrameODE.pack (B i * slope i z) (B i • K i)‖ ≤ error i z
  /-- Every growth-rate parameter is positive. -/
  lam_pos : ∀ i, 0 < lam i
  /-- Every propagation-speed parameter is positive. -/
  u_pos : ∀ i, 0 < u i
  /-- Every pulse length is positive. -/
  L_pos : ∀ i, 0 < L i
  /-- Each pulse parameter domain contains `[0, L i]`. -/
  interval : ∀ i, Icc 0 (L i) ⊆ V i
  /-- Every viscosity parameter is nonnegative. -/
  viscosity_nonneg : ∀ i, 0 ≤ viscosity i
  /-- The frame viscosity is at least the reference viscosity minus the scaled error. -/
  damping_error : ∀ i p, p ∈ D.carrier i → ∀ v ∈ Icc 0 (L i),
    ViscousPropagator.referenceViscosity (lam i) (u i) (L i) v - E / D.scale i ≤
      (phase.frameData lam c0 u L viscosity i).viscosity (p, v)
  /-- Each of the four modal errors is bounded by `C` divided by the domain scale. -/
  modal_errors : ∀ i p, p ∈ D.carrier i → ∀ v ∈ Icc 0 (L i),
    |(phase.frameData lam c0 u L viscosity i).error11 (p, v)| ≤ C / D.scale i ∧
    |(phase.frameData lam c0 u L viscosity i).error12 (p, v)| ≤ C / D.scale i ∧
    |(phase.frameData lam c0 u L viscosity i).error21 (p, v)| ≤ C / D.scale i ∧
    |(phase.frameData lam c0 u L viscosity i).error22 (p, v)| ≤ C / D.scale i

/-- The frame data of each label of a phase construction. -/
noncomputable def PhaseConstruction.frame {D : Domain ι Slow} (p : PhaseConstruction D) :
    ι → PrimaryODE.FrameData Slow := p.phase.frameData p.lam p.c0 p.u p.L p.viscosity

/-- The normalized pulses of a phase construction have envelope jets. -/
theorem PhaseConstruction.pulse_jets {D : Domain ι Slow} (p : PhaseConstruction D) :
    EnvelopeJets (productDomain D (fun _ ↦ Ioo (0 : ℝ) 1) (fun _ ↦ isOpen_Ioo))
      (fun i z ↦ referenceP (p.lam i) (p.u i) (p.L i) (p.L i * z.2))
      (fun i ↦ normalizedPulse (p.frame i) (p.lam i) (p.u i) (p.L i)) := by
  obtain ⟨a, V, hV, lam, c0, u, L, ν, B, K, s, δ, r, b, M, C, E, hr, hb, hM, hC, hE, hF, hG,
    hconstant, heps, hR, hslot, hlam, hc, hu, hrate, hν, hB, hK, hs, hδ, hclose, hlampos, -, hL,
    hI, hνpos, hvisc, herr⟩ := p
  have hd := a.frameData_jets_of_phase_comparison D V hV lam c0 u L ν B K s δ hF hG
    hr hb hM hconstant heps hR hslot hlam hc hu hrate hν hB hK hs hδ hclose
  have hlen (i) : L i ≤ M * D.scale i := by grind
  have hνnonneg : ∀ i p, p ∈ D.carrier i → ∀ v ∈ Icc 0 (L i),
      0 ≤ (a.frameData lam c0 u L ν i).viscosity (p, v) := by
    intro i p _ v _
    change 0 ≤ ν i * ‖a.normal i (p, v)‖ ^ 2
    exact mul_nonneg (hνpos i) (sq_nonneg _)
  have hf : EnvelopeJets (productDomain D (fun i ↦ Ioo 0 (L i)) (fun _ ↦ isOpen_Ioo))
      (fun i z ↦ referenceP (lam i) (u i) (L i) z.2)
      (fun i ↦ fundamental (a.frameData lam c0 u L ν i) (lam i) (u i) (L i)) := by
    let μ := fun i ↦ (E + 4 * C) / D.scale i
    let K := M + Real.exp ((E + 4 * C) * M) + 1
    have hK : 1 ≤ K := by dsimp [K]; linarith [Real.exp_pos ((E + 4 * C) * M)]
    have hμ (i) : 0 ≤ μ i := div_nonneg (by positivity) (zero_le_one.trans (D.one_le_scale i))
    apply homogeneous_family_envelope_jets D V hV L μ hI
      (fun i ↦ (a.frameData lam c0 u L ν i).coefficient 1) (hd.coefficient 1)
          (fun i ↦ referenceP (lam i) (u i) (L i))
      (fun i ↦ GaussianEnvelope.referenceRate (lam i) (u i) (L i))
      (fun i ↦ referenceP_pos _ _ _) (fun i ↦ referenceP_hasDerivAt _ _ _)
      positiveSeed norm_positiveSeed.le hK hμ
    · intro i
      apply (hlen i).trans
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (D.one_le_scale i))
      dsimp [K]
      linarith [Real.exp_pos ((E + 4 * C) * M)]
    · intro i
      have hS : 0 < D.scale i := zero_lt_one.trans_le (D.one_le_scale i)
      have hμL : μ i * L i ≤ (E + 4 * C) * M := by
        calc
          _ ≤ μ i * (M * D.scale i) := mul_le_mul_of_nonneg_left (hlen i) (hμ i)
          _ = _ := by dsimp [μ]; field_simp
      apply (Real.exp_le_exp.mpr hμL).trans
      dsimp [K]
      linarith
    · intro i p hp v hv x
      exact (a.frameData lam c0 u L ν i).energy_bound (p, v) (by norm_num : (1 : ℤ) ≠ 0)
        (ViscousPropagator.referenceEigenvalue_nonneg (hlampos i).le _ _ _)
        (hνnonneg i p hp v hv) (hvisc i p hp v hv) (herr i p hp v hv) x
  have hc (j : Fin 2) : PolynomialJets
      (productDomain D (fun i ↦ Ioo 0 (L i)) (fun _ ↦ isOpen_Ioo))
      (fun i ↦ synthesisColumn (a.frameData lam c0 u L ν i) j) :=
    ((EnvelopeJets.of_polynomial (synthesisColumn_polynomial hd j)).restrict
      (D' := productDomain D (fun i ↦ Ioo 0 (L i)) (fun _ ↦ isOpen_Ioo))
      (fun _ ↦ rfl) (fun i z hz ↦ ⟨hz.1, hI i ⟨hz.2.1.le, hz.2.2.le⟩⟩)).to_polynomial
      (fun _ _ _ ↦ le_rfl)
  have h0 := (hf.map (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0)).smul_polynomial (hc 0)
  have h1 := (hf.map (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1)).smul_polynomial (hc 1)
  exact ((h0.add h1).congr fun i x _ ↦ (ambient_eq_synthesis _ _ _).symm).normalize_slot
    D L hL hM hlen

/-- On the slot, the phase normal has norm between `b` and `M^2 + 3M`. -/
theorem PhaseConstruction.normal_range {D : Domain ι Slow} (p : PhaseConstruction D) :
    (∀ i, ∀ z ∈ (D.slot p.V p.openV).carrier i, p.b ≤ ‖p.phase.normal i z‖) ∧
    (∀ i, ∀ z ∈ (D.slot p.V p.openV).carrier i, ‖p.phase.normal i z‖ ≤ p.M ^ 2 + 3 * p.M) := by
  have h := normal_range_of_reference_close p.B p.K p.slope p.error p.b_pos p.one_le_M
    p.B_bound p.K_unit p.slope_bound p.error_small p.normal_close
  exact ⟨fun i z hz ↦ (h.1 i z hz).trans (PhaseEstimates.tail_norm_le _), h.2⟩

end PhaseConstruction

section CanonicalPulse

variable {Q : Type} [NormedAddCommGroup Q]

/-- The slot cutoff vanishes outside `[0, L]`. -/
theorem slotCutoff_eq_zero_of_notMem_Icc {L t : ℝ} (hL : 0 < L) (ht : t ∉ Icc 0 L) :
    GaussianTailFlat.slotCutoff L t = 0 := by
  apply GaussianTailFlat.profile_zero
  have hout : t < 0 ∨ L < t := by simpa only [mem_Icc, not_and_or, not_le] using ht
  rcases hout with ht | ht
  · have hq : t / L < 0 := div_neg_of_neg_of_pos ht hL
    rw [abs_of_nonpos (by linarith : t / L - 1 / 2 ≤ 0)]
    linarith
  · have hq : 1 < t / L := (lt_div_iff₀ hL).mpr (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ t / L - 1 / 2)]
    linarith

/-- The continuous path is obtained from the ambient ODE, including
both endpoints. -/
noncomputable def canonicalPrimaryPath
    (d : PrimaryODE.FrameData Q) (lam u : ℝ) {L : ℝ} (hL : 0 < L)
    (U : Set Q) (hA : ContinuousOn (d.coefficient 1) (U ×ˢ Icc 0 L))
    (p : Q) (hp : p ∈ U) (hk : d.Kinematics p (Icc 0 L)) : C(Icc (0 : ℝ) L, ℝ^3) where
  toFun t := d.ambient (p, t) (PrimaryODE.primary hL.le d (fun z ↦ referenceP lam u L z.2) p t)
  continuous_toFun := by
    have hf : ContinuousOn (d.forcing (fun _ ↦ 0)) (U ×ˢ Icc 0 L) := by
      simpa only [PrimaryODE.FrameData.forcing_zero_function] using
        (continuousOn_const : ContinuousOn (fun _ : Q × ℝ ↦ (0 : State)) (U ×ˢ Icc 0 L))
    have hc : ContinuousOn (fun t ↦ d.ambient (p, t)
        (PrimaryODE.primary hL.le d (fun z ↦ referenceP lam u L z.2) p t)) (Icc 0 L) := by
      intro t ht
      exact (PrimaryODE.ambientSolution_hasDerivAt hL.le d 1
        (PrimaryODE.primarySeed 0 (fun z ↦ referenceP lam u L z.2)) (fun _ ↦ 0)
        hA hf hp hk ht).continuousAt.continuousWithinAt
    exact hc.domRestrict

/-- A `PartitionedCovariance.Pulse` made from this same primary
solution. Only its uncut components are continuously clamped; the cutoff
has compact support strictly inside the interval. -/
noncomputable def canonicalPrimaryPulse
    (d : PrimaryODE.FrameData Q) (lam u : ℝ) {L : ℝ} (hL : 0 < L)
    (U : Set Q) (hA : ContinuousOn (d.coefficient 1) (U ×ˢ Icc 0 L))
    (p : Q) (hp : p ∈ U) (hk : d.Kinematics p (Icc 0 L)) : PartitionedCovariance.Pulse where
  ψ := GaussianTailFlat.slotCutoff L
  x t := ParametricODE.extend hL.le (canonicalPrimaryPath d lam u hL U hA p hp hk) t 0
  t t i := ParametricODE.extend hL.le (canonicalPrimaryPath d lam u hL U hA p hp hk) t i.succ
  ψ_continuous := (GaussianTailFlat.slotCutoff_contDiff L).continuous
  x_continuous := (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0 : ℝ^3 →L[ℝ] ℝ).continuous.comp
    (ParametricODE.continuous_extend hL.le (canonicalPrimaryPath d lam u hL U hA p hp hk))
  t_continuous := continuous_pi (fun i : Fin 2 ↦
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i.succ : ℝ^3 →L[ℝ] ℝ).continuous.comp
      (ParametricODE.continuous_extend hL.le (canonicalPrimaryPath d lam u hL U hA p hp hk)))
  ψ_compact := .intro isCompact_Icc fun _ ↦ slotCutoff_eq_zero_of_notMem_Icc hL

/-- The radial component of the canonical pulse on the slot. -/
theorem canonicalPrimaryPulse_x
    (d : PrimaryODE.FrameData Q) (lam u : ℝ) {L : ℝ} (hL : 0 < L)
    (U : Set Q) (hA : ContinuousOn (d.coefficient 1) (U ×ˢ Icc 0 L))
    (p : Q) (hp : p ∈ U) (hk : d.Kinematics p (Icc 0 L)) {t : ℝ} (ht : t ∈ Icc 0 L) :
    (canonicalPrimaryPulse d lam u hL U hA p hp hk).x t =
      (d.ambient (p, t) (PrimaryODE.primary hL.le d (fun z ↦ referenceP lam u L z.2) p t)) 0 :=
  congrArg (fun v : ℝ^3 ↦ v 0) (ParametricODE.extend_coe hL.le
    (canonicalPrimaryPath d lam u hL U hA p hp hk) ⟨t, ht⟩)

/-- The tangential components of the canonical pulse on the slot. -/
theorem canonicalPrimaryPulse_t
    (d : PrimaryODE.FrameData Q) (lam u : ℝ) {L : ℝ} (hL : 0 < L)
    (U : Set Q) (hA : ContinuousOn (d.coefficient 1) (U ×ˢ Icc 0 L))
    (p : Q) (hp : p ∈ U) (hk : d.Kinematics p (Icc 0 L)) {t : ℝ} (ht : t ∈ Icc 0 L) (i : Fin 2) :
    (canonicalPrimaryPulse d lam u hL U hA p hp hk).t t i =
      (d.ambient (p, t) (PrimaryODE.primary hL.le d (fun z ↦ referenceP lam u L z.2) p t))
          i.succ :=
  congrArg (fun v : ℝ^3 ↦ v i.succ) (ParametricODE.extend_coe hL.le
    (canonicalPrimaryPath d lam u hL U hA p hp hk) ⟨t, ht⟩)

/-- The local primary profile: the radial cutoff times the cutoff pulse at the
rescaled slot time. -/
noncomputable def localPrimaryProfile (d : PrimaryODE.FrameData Q) (lam u L radius : ℝ)
    (p : Q) (z : Plane) : ℝ^3 :=
  PartitionedCovariance.cutoff radius z.1 • cutoffPulse d lam u L (p, z.2 / L)

/-- Each component of the local primary profile is the transverse cutoff times the slot cutoff
times the extended primary path, on and off the slot. -/
theorem localPrimaryProfile_apply
    (d : PrimaryODE.FrameData Q) (lam u radius : ℝ) {L : ℝ} (hL : 0 < L)
    (U : Set Q) (hA : ContinuousOn (d.coefficient 1) (U ×ˢ Icc 0 L))
    (p : Q) (hp : p ∈ U) (hk : d.Kinematics p (Icc 0 L)) (z : Plane) (i : Fin 3) :
    localPrimaryProfile d lam u L radius p z i =
      PartitionedCovariance.cutoff radius z.1 * GaussianTailFlat.slotCutoff L z.2 *
        ParametricODE.extend hL.le (canonicalPrimaryPath d lam u hL U hA p hp hk) z.2 i := by
  by_cases hz : z.2 ∈ Icc 0 L
  · have hLt : L * (z.2 / L) = z.2 := by field_simp
    have he : ParametricODE.extend hL.le (canonicalPrimaryPath d lam u hL U hA p hp hk) z.2 =
        d.ambient (p, z.2)
          (PrimaryODE.primary hL.le d (fun w ↦ referenceP lam u L w.2) p z.2) :=
      ParametricODE.extend_coe hL.le _ ⟨z.2, hz⟩
    rw [he, localPrimaryProfile, cutoffPulse, normalizedPulse]
    dsimp only
    rw [hLt, fundamental_eq_primary hL U hA hp hz]
    simp only [PiLp.smul_apply, smul_eq_mul,
      show GaussianTailFlat.slotCutoff L z.2 = GaussianTailFlat.profile (z.2 / L) from rfl]
    ring
  · have hzero := slotCutoff_eq_zero_of_notMem_Icc hL hz
    have hpz : GaussianTailFlat.profile (z.2 / L) = 0 := hzero
    simp only [localPrimaryProfile, cutoffPulse, hzero, hpz, mul_zero, zero_mul, zero_smul,
      smul_zero, PiLp.zero_apply]

/-- The primary covariance is the partitioned pair matrix of the canonical pulses. -/
theorem primaryCovariance_eq_canonicalPairMatrix
    {ι : Type*} (pref : Fin 2 → ι → ℝ) (d : Fin 2 → ι → PrimaryODE.FrameData Q)
    (lam u L : Fin 2 → ι → ℝ) (n : ι)
    (U : Set Q) (p : Q) (hp : p ∈ U)
    (hL : ∀ c, 0 < L c n)
    (hA : ∀ c, ContinuousOn ((d c n).coefficient 1) (U ×ˢ Icc 0 (L c n)))
    (hk : ∀ c, (d c n).Kinematics p (Icc 0 (L c n)))
    (vr vt : Plane) (radius : ℝ) (ci : Vec2)
    (hpref : ∀ c, pref c n = PartitionedCovariance.nativePrefactor vr vt radius * ci c * L c n) :
    primaryCovariance pref d lam u L n p = PartitionedCovariance.pairMatrix vr vt radius ci
      (fun c ↦ canonicalPrimaryPulse (d c n) (lam c n) (u c n) (hL c) U (hA c) p hp (hk c)) := by
  ext r c
  let P := canonicalPrimaryPulse (d c n) (lam c n) (u c n) (hL c) U (hA c) p hp (hk c)
  have hmatch (t : ℝ) : P.ψ t ^ 2 * P.x t * P.t t r =
      GaussianTailFlat.profile (t / L c n) ^ 2 *
        (normalizedPulse (d c n) (lam c n) (u c n) (L c n) (p, t / L c n) 0 *
          normalizedPulse (d c n) (lam c n) (u c n) (L c n) (p, t / L c n) r.succ) := by
    by_cases ht : t ∈ Icc 0 (L c n)
    · have hLt : L c n * (t / L c n) = t := by field_simp [(hL c).ne']
      have hv : normalizedPulse (d c n) (lam c n) (u c n) (L c n) (p, t / L c n) =
          (d c n).ambient (p, t) (PrimaryODE.primary (hL c).le (d c n)
            (fun z ↦ referenceP (lam c n) (u c n) (L c n) z.2) p t) := by
        simp only [normalizedPulse, hLt]
        rw [fundamental_eq_primary (hL c) U (hA c) hp ht]
      rw [canonicalPrimaryPulse_x _ _ _ (hL c) U (hA c) p hp (hk c) ht,
        canonicalPrimaryPulse_t _ _ _ (hL c) U (hA c) p hp (hk c) ht r, hv]
      change GaussianTailFlat.profile (t / L c n) ^ 2 * _ * _ = _
      ring
    · have hz := slotCutoff_eq_zero_of_notMem_Icc (hL c) ht
      have hpz : GaussianTailFlat.profile (t / L c n) = 0 := hz
      simp only [P, canonicalPrimaryPulse, hz, hpz, zero_pow (by omega : 2 ≠ 0), zero_mul]
  rw [PartitionedCovariance.pairMatrix, PartitionedCovariance.Pulse.column,
    pulseColumn_normalization (hL c) (ci c) P.ψ P.x P.t GaussianTailFlat.profile
      (fun s ↦ normalizedPulse (d c n) (lam c n) (u c n) (L c n) (p, s))
      profile_support_covariance_interval r hmatch]
  simp only [primaryCovariance, covarianceMatrix, hpref]
  ring

end CanonicalPulse

section UncutEquation

variable {Q : Type} [NormedAddCommGroup Q]

/-- The uncut normalized pulse satisfies the projected equation.
This is the unit fundamental used before the separate Gaussian cutoff. -/
theorem normalizedPulse_hasDerivAt
    (d : PrimaryODE.FrameData Q) (lam u : ℝ) {L : ℝ} (hL : 0 < L)
    (U : Set Q) (hA : ContinuousOn (d.coefficient 1) (U ×ˢ Icc 0 L))
    {p : Q} (hp : p ∈ U) (hk : d.Kinematics p (Icc 0 L))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ normalizedPulse d lam u L (p, t))
      (L • TangentProjection.projectedRhs (d.normal (p, L * θ)) (d.normalMotion (p, L * θ))
        (normalizedPulse d lam u L (p, θ))
        (MovingFrameODE.baseAction (d.F (p, L * θ)) (d.shear (p, L * θ))
          (normalizedPulse d lam u L (p, θ))) 0 (d.viscosity (p, L * θ))) θ := by
  let f := fun t ↦ d.ambient (p, t)
    (PrimaryODE.primary hL.le d (fun z ↦ referenceP lam u L z.2) p t)
  have hslot {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : L * t ∈ Icc 0 L := by
    constructor
    · exact mul_nonneg hL.le ht.1.le
    · nlinarith [ht.2]
  have heq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : normalizedPulse d lam u L (p, t) = f (L * t) := by
    unfold normalizedPulse f
    rw [fundamental_eq_primary hL U hA hp (hslot ht)]
  have he : (fun t ↦ normalizedPulse d lam u L (p, t)) =ᶠ[nhds θ] (fun t ↦ f (L * t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    exact heq t ht
  have hf : ContinuousOn (d.forcing (fun _ ↦ 0)) (U ×ˢ Icc 0 L) := by
    simpa only [PrimaryODE.FrameData.forcing_zero_function] using
      (continuousOn_const : ContinuousOn (fun _ : Q × ℝ ↦ (0 : State)) (U ×ˢ Icc 0 L))
  have hd := PrimaryODE.ambientSolution_hasDerivAt hL.le d 1
    (PrimaryODE.primarySeed 0 (fun z ↦ referenceP lam u L z.2)) (fun _ ↦ 0)
    hA hf hp hk (hslot hθ)
  have hc := hd.scomp θ ((hasDerivAt_id θ).const_mul L)
  change HasDerivAt (fun t ↦ f (L * t)) ((L * 1) • _) θ at hc
  rw [mul_one, PrimaryODE.FrameData.damping_one] at hc
  have hout := hc.congr_of_eventuallyEq he
  have hv : PrimaryODE.ambientSolution hL.le d 1
      (PrimaryODE.primarySeed 0 (fun z ↦ referenceP lam u L z.2)) (fun _ ↦ 0) p (L * θ) =
      normalizedPulse d lam u L (p, θ) := (heq θ hθ).symm
  simpa only [hv] using hout

end UncutEquation

end NavierStokes.PrimaryPulseBounds
