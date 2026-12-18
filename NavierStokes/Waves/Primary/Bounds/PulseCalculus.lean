/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Analysis.Calculus.ODE.WeightedJets
import NavierStokes.Waves.Curl.ClassBounds
import NavierStokes.Waves.Signed.Mean.Covariance
import NavierStokes.Waves.Gaussian.TailFlat

/-!
# Calculus tools for the primary pulse bounds

General estimates behind the pulse bounds of Section 7.2: rescaling the
pulse ODE in time onto a fixed unit interval (so the current endpoint
becomes a parameter), the joint weighted jet estimate for parametric linear
ODEs, the calculus of Gaussian envelopes on phase jet domains and their
linear pullbacks, and jets of integrals over a compact parameter interval.
The pulse-specific definitions and bounds are in
`NavierStokes.Waves.Primary.Bounds.PulseBounds`.

## Main definitions

* `EnvelopeJets`: polynomial jets with a pointwise envelope.
* `JetDomain`, `NativeJets`: jet domains with a growth function and jets on them.

## Main results

* `joint_jet_bound`: joint jets of the solution with initial value and forcing.
* `homogeneous_family_envelope_jets`: band-uniform envelope jets.
* `intervalIntegral_polynomial`: integrals of polynomial-jet families.
-/

noncomputable section

namespace NavierStokes.PrimaryPulseBounds

open Set Function
open scoped ContDiff Topology InnerProductSpace BigOperators

section TimeRescaling

variable {Q E F : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The linear map `(q, t) ↦ (q, σ t)` that rescales the time coordinate by `σ`. -/
noncomputable def timeLinear (σ : ℝ) : (Q × ℝ) →L[ℝ] (Q × ℝ) :=
  (ContinuousLinearMap.fst ℝ Q ℝ).prod (σ • ContinuousLinearMap.snd ℝ Q ℝ)

/-- Time rescaling fixes the spatial coordinate and multiplies time by `σ`. -/
@[simp]
private theorem timeLinear_apply (σ : ℝ) (z : Q × ℝ) : timeLinear σ z = (z.1, σ * z.2) := rfl

/-- The norm of the time-linear map is at most `max 1 |t|`. -/
theorem norm_timeLinear_le_max (t : ℝ) : ‖timeLinear (Q := Q) t‖ ≤ max 1 |t| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (le_max_left _ _))
  intro z
  rw [timeLinear_apply, Prod.norm_def]
  apply max_le
  · exact (norm_fst_le z).trans (le_mul_of_one_le_left (norm_nonneg z) (le_max_left _ _))
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (le_max_right _ _) (norm_snd_le z) (abs_nonneg z.2)
      (zero_le_one.trans (le_max_left _ _))

/-- Every jet of the time coordinate `(q, t) ↦ t` is bounded by `max 1 |t|`. -/
private theorem norm_jet_slot_coordinate (z : Q × ℝ) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y : Q × ℝ ↦ y.2) z‖ ≤ max 1 |z.2| := by
  have hfd : fderiv ℝ (fun y : Q × ℝ ↦ y.2) =
      fun _ ↦ ContinuousLinearMap.snd ℝ Q ℝ := by
    funext y
    exact (ContinuousLinearMap.snd ℝ Q ℝ).hasFDerivAt.fderiv
  cases j with
  | zero => simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using le_max_right 1 |z.2|
  | succ j =>
      rw [← norm_iteratedFDeriv_fderiv, hfd]
      cases j with
      | zero =>
          rw [norm_iteratedFDeriv_zero]
          exact (ContinuousLinearMap.norm_snd_le ℝ Q ℝ).trans (le_max_left _ _)
      | succ j =>
          rw [iteratedFDeriv_succ_const]
          simp only [Pi.zero_apply, norm_zero]
          exact zero_le_one.trans (le_max_left _ _)

/-- All derivatives of the rescaled coefficient, including derivatives of
its endpoint prefactor, follow from the original joint coefficient jets. -/
private theorem rescale_jet_bound {A : Q × ℝ → E} {U : Set (Q × ℝ)}
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    {z : Q × ℝ} {σ C T : ℝ} (hσ : |σ| ≤ 1) (hz : timeLinear σ z ∈ U)
    (hC : 0 ≤ C) (hT : 1 ≤ T) (ht : |z.2| ≤ T) {N j : ℕ} (hj : j ≤ N)
    (hjet : ∀ i ≤ N, ‖iteratedFDeriv ℝ i A (timeLinear σ z)‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (fun y : Q × ℝ ↦ y.2 • A (y.1, σ * y.2)) z‖ ≤
      (2 : ℝ) ^ N * T * C := by
  let V := (timeLinear (Q := Q) σ) ⁻¹' U
  have hV : IsOpen V := hU.preimage (timeLinear σ).continuous
  have hg : ContDiffOn ℝ ∞ (fun y : Q × ℝ ↦ A (timeLinear σ y)) V :=
    hA.comp_continuousLinearMap _
  have hzV : V ∈ 𝓝 z := hV.mem_nhds hz
  apply Core.norm_iteratedFDeriv_smul_le_of_bounds (contDiffOn_snd.contDiffAt hzV)
    (hg.contDiffAt hzV) (Core.natCast_le_infty j) hj
  · intro i _
    exact (norm_jet_slot_coordinate z i).trans (max_le hT ht)
  · intro i hi
    have hh := JetBounds.norm_jet_comp_linear hU hA (timeLinear σ) hz i
    apply hh.trans
    have hn : ‖timeLinear (Q := Q) σ‖ ^ i ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg (timeLinear (Q := Q) σ))
        ((norm_timeLinear_le_max (Q := Q) σ).trans (max_le le_rfl hσ)) i
    exact (mul_le_mul (hjet i hi) hn (pow_nonneg (norm_nonneg _) i) hC).trans_eq (mul_one C)

end TimeRescaling

/-- The constant `2ᴺ K² + K + 1` that absorbs a jet constant `K` after rescaling time in the
first `N` derivatives. -/
noncomputable def rescaleConstant (N : ℕ) (K : ℝ) : ℝ := 2 ^ N * K ^ 2 + K + 1

/-- The rescaled constant dominates `K`. -/
theorem le_rescaleConstant (N : ℕ) (K : ℝ) : K ≤ rescaleConstant N K := by
  unfold rescaleConstant
  nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N) (sq_nonneg K)]

section JointEstimate

variable {Q H : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Joint derivatives of the Volterra solution with initial value `P 0 • e` and forcing `f`
retain the envelope `w P`. The solution is the one constructed in `JointODE`, not an assumed
smooth family, and the factor `w` is frozen at the parameter being estimated. -/
theorem joint_jet_bound
    {L S K μ w : ℝ} (hS : 1 ≤ S) (hK : 1 ≤ K) (hμ : 0 ≤ μ)
    (hw : 0 ≤ w) (hslot : L ≤ K * S) (hExp : Real.exp (μ * L) ≤ K)
    (U : Set Q) (V : Set ℝ) (hU : IsOpen U) (hV : IsOpen V) (hI : Icc 0 L ⊆ V)
    (A : Q × ℝ → H →L[ℝ] H) (hA : ContDiffOn ℝ ∞ A (U ×ˢ V))
    (P rate : ℝ → ℝ) (hP : ∀ t, 0 < P t)
    (hdP : ∀ t, HasDerivAt P (rate t * P t) t) (e : H) (he : ‖e‖ ≤ w)
    (f : Q × ℝ → H) (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) {p : Q} (hp : p ∈ U) {t : ℝ} (ht : t ∈ Icc 0 L)
    (henergy : ∀ v ∈ Icc 0 L, ∀ x : H,
      ⟪x, A (p, v) x⟫_ℝ ≤ (rate v + μ) * ‖x‖ ^ 2)
    (m N : ℕ)
    (hjets : ∀ j ≤ N, ∀ v ∈ Icc 0 L,
      ‖iteratedFDeriv ℝ j A (p, v)‖ ≤ K * S ^ m)
    (hfjets : ∀ j ≤ N, ∀ v ∈ Icc 0 L,
      ‖iteratedFDeriv ℝ j f (p, v)‖ ≤ w * K * S ^ m * P v)
    (j : ℕ) (hj : j ≤ N) :
    ‖iteratedFDeriv ℝ j
      (JointODE.reparamSolution 0 A (fun _ ↦ P 0 • e) f) (p, t)‖ ≤
      w * ((2 : ℝ) ^ (N + 1) * rescaleConstant N K ^ 3) ^ (j + 1) *
        S ^ ((m + 2) * (j + 1)) * P t := by
  let K' := rescaleConstant N K
  have hKK' : K ≤ K' := le_rescaleConstant N K
  have hK' : 1 ≤ K' := hK.trans hKK'
  have hKS : 1 ≤ K * S := one_le_mul_of_one_le_of_one_le hK hS
  let Ω := (JointODE.timeMap (P := Q) 0) ⁻¹' (U ×ˢ V)
  have hΩ : IsOpen Ω := (hU.prod hV).preimage (JointODE.contDiff_timeMap 0).continuous
  have hsubset : ({(p, t)} : Set (Q × ℝ)) ×ˢ Icc (0 : ℝ) 1 ⊆ Ω := by
    rintro ⟨z, σ⟩ ⟨hz', hσ⟩
    have heq : z = (p, t) := mem_singleton_iff.mp hz'
    subst z
    exact ⟨hp, hI (JointODE.affineTime_mem ht hσ)⟩
  obtain ⟨O, T, hO, hT, hzO, hIT, hOT⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hΩ hsubset
  have hpoint : (p, t) ∈ O := hzO (mem_singleton _)
  have hmap : MapsTo (JointODE.timeMap (P := Q) 0) (O ×ˢ T) (U ×ˢ V) := hOT
  have hAr : ContDiffOn ℝ ∞ (JointODE.rescale 0 A) (O ×ˢ T) :=
    JointODE.rescale_contDiffOn A hA hmap
  have hfr : ContDiffOn ℝ ∞ (JointODE.rescale 0 f) (O ×ˢ T) :=
    JointODE.rescale_contDiffOn f hf hmap
  have hinside (σ : Icc (0 : ℝ) 1) : σ.val * t ∈ Icc 0 L := by
    simpa only [JointODE.affineTime, sub_zero, zero_add] using JointODE.affineTime_mem ht σ.property
  have hweight : ∀ σ, HasDerivAt (fun r ↦ P (r * t))
      ((t * rate (σ * t)) * P (σ * t)) σ := by
    intro σ
    convert! (hdP (σ * t)).comp σ ((hasDerivAt_id σ).mul_const t) using 1
    ring
  have henergy' : ∀ σ : Icc (0 : ℝ) 1, ∀ x : H,
      ⟪x, JointODE.rescale 0 A ((p, t), σ) x⟫_ℝ ≤
        ((t * rate (σ * t)) + t * μ) * ‖x‖ ^ 2 := by
    intro σ x
    have hh := mul_le_mul_of_nonneg_left (henergy _ (hinside σ) x) ht.1
    convert! hh using 1
    · simp only [JointODE.rescale, JointODE.timeMap, JointODE.affineTime, sub_zero, zero_add,
        _root_.smul_apply, real_inner_smul_right]
    · ring
  have hconst : (2 : ℝ) ^ N * K ^ 2 ≤ K' := by
    dsimp [K', rescaleConstant]
    linarith
  have hjet {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : Q × ℝ → G}
      (hg : ContDiffOn ℝ ∞ g (U ×ˢ V)) (c : ℝ → ℝ) (hc : ∀ v, 0 ≤ c v)
      (hgj : ∀ i ≤ N, ∀ v ∈ Icc 0 L, ‖iteratedFDeriv ℝ i g (p, v)‖ ≤ c v * K * S ^ m)
      (k : ℕ) (hk : k ≤ N) (σ : Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ k (fun q ↦ JointODE.rescale 0 g (q, σ)) (p, t)‖ ≤
        c (σ * t) * K' * S ^ (m + 1) := by
    have hσ : |(σ : ℝ)| ≤ 1 := by rw [abs_of_nonneg σ.property.1]; exact σ.property.2
    have hc0 := hc (σ * t)
    have hh := rescale_jet_bound (hU.prod hV) hg hσ
      (show timeLinear (σ : ℝ) (p, t) ∈ U ×ˢ V from ⟨hp, hI (hinside σ)⟩)
      (show 0 ≤ c (σ * t) * K * S ^ m by positivity) hKS
      (show |t| ≤ K * S by rw [abs_of_nonneg ht.1]; exact ht.2.trans hslot) hk
      (fun i hi ↦ hgj i hi _ (hinside σ))
    calc
      _ ≤ (2 : ℝ) ^ N * (K * S) * (c (σ * t) * K * S ^ m) := by
        simpa only [JointODE.rescale, JointODE.timeMap, JointODE.affineTime, sub_zero, zero_add]
            using hh
      _ = c (σ * t) * ((2 : ℝ) ^ N * K ^ 2) * S ^ (m + 1) := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr
  have hAjet (k : ℕ) (hk : k ≤ N) (σ : Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ k (fun q ↦ JointODE.rescale 0 A (q, σ)) (p, t)‖ ≤ K' * S ^ (m + 1) := by
    simpa only [one_mul] using hjet hA (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (by simpa only [one_mul] using hjets) k hk σ
  have hxjet : ∀ k ≤ N,
      ‖iteratedFDeriv ℝ k (fun _ : Q × ℝ ↦ P 0 • e) (p, t)‖ ≤
        w * K' * S ^ (m + 1) * P ((0 : ℝ) * t) := by
    intro k _
    have hp0 := hP 0
    cases k with
    | zero =>
        rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hp0, zero_mul]
        have hcoef : 1 ≤ K' * S ^ (m + 1) := one_le_mul_of_one_le_of_one_le hK' (one_le_pow₀ hS)
        calc
          P 0 * ‖e‖ ≤ w * 1 * P 0 := by nlinarith
          _ ≤ w * (K' * S ^ (m + 1)) * P 0 := by gcongr
          _ = _ := by ring
    | succ k =>
        rw [iteratedFDeriv_succ_const]
        simp only [Pi.zero_apply, norm_zero, zero_mul]
        positivity
  have hfjet (k : ℕ) (hk : k ≤ N) (σ : Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ k (fun q ↦ JointODE.rescale 0 f (q, σ)) (p, t)‖ ≤
        w * K' * S ^ (m + 1) * P ((σ : ℝ) * t) :=
    (hjet hf (fun v ↦ w * P v) (fun v ↦ mul_nonneg hw (hP v).le)
      (fun i hi v hv ↦ (hfjets i hi v hv).trans_eq (by ring)) k hk σ).trans_eq (by ring)
  have hExp' : Real.exp ((t * μ) * ((1 : ℝ) - 0)) ≤ K' := by
    apply (Real.exp_le_exp.mpr (show (t * μ) * (1 - 0) ≤ μ * L by nlinarith [ht.2])).trans
    exact hExp.trans hKK'
  have hh := WeightedODEJets.norm_iteratedFDeriv_odeFamily_le_polynomial
    (a := 0) (b := 1) zero_le_one O T hO hT hIT
    (JointODE.rescale 0 A) (fun _ : Q × ℝ ↦ P 0 • e)
    (JointODE.rescale 0 f)
    hAr contDiffOn_const hfr hpoint (fun σ ↦ t * rate (σ * t)) (fun σ ↦ P (σ * t))
    (mul_nonneg ht.1 hμ) (fun σ ↦ hP _) hweight henergy' hExp' hS hK' hw
    (show (1 : ℝ) - 0 ≤ K' * S by nlinarith) (m + 1) N hAjet hxjet hfjet j hj
    ⟨1, zero_le_one, le_rfl⟩
  simp only [one_mul, Nat.add_assoc] at hh ⊢
  exact hh

end JointEstimate

/-- Polynomial jets with a retained pointwise envelope `w`: every jet of order `j ≤ N` is
bounded by `C · scaleᵐ · w`. -/
structure EnvelopeJets {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : PhaseJetBounds.Domain ι E) (w : ι → E → ℝ) (f : ι → E → F) : Prop where
  /-- The envelope weight is nonnegative on every carrier. -/
  nonneg : ∀ i x, x ∈ D.carrier i → 0 ≤ w i x
  /-- Each family member is smooth on its carrier. -/
  smooth : ∀ i, ContDiffOn ℝ ∞ (f i) (D.carrier i)
  /-- Finite derivative jets have a common polynomial scale bound times the envelope weight. -/
  bound : ∀ N : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∃ m : ℕ, ∀ i x, x ∈ D.carrier i →
    ∀ j ≤ N, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C * D.scale i ^ m * w i x

/-- The product of a jet domain with open time intervals, keeping the original scales. -/
noncomputable def productDomain {ι E : Type*} [NormedAddCommGroup E]
    (D : PhaseJetBounds.Domain ι E) (V : ι → Set ℝ) (hV : ∀ i, IsOpen (V i)) :
    PhaseJetBounds.Domain ι (E × ℝ) where
  scale := D.scale
  carrier i := D.carrier i ×ˢ V i
  isOpen i := (D.isOpen i).prod (hV i)
  one_le_scale := D.one_le_scale


section LinearPullback

variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {D : PhaseJetBounds.Domain ι E} {D' : PhaseJetBounds.Domain ι F}

/-- Polynomial jets are envelope jets with the constant envelope `1`. -/
theorem EnvelopeJets.of_polynomial {f : ι → E → G} (hf : PhaseJetBounds.PolynomialJets D f) :
    EnvelopeJets D (fun _ _ ↦ 1) f := by
  refine ⟨fun _ _ _ ↦ zero_le_one, hf.smooth, ?_⟩
  intro N
  obtain ⟨C, hC, m, hm⟩ := hf.bound N
  exact ⟨C, hC, m, fun i x hx j hj ↦ by simpa only [mul_one] using hm i j hj x hx⟩

/-- Envelope jets with envelope at most `1` are polynomial jets. -/
theorem EnvelopeJets.to_polynomial {w : ι → E → ℝ} {f : ι → E → G}
    (hf : EnvelopeJets D w f) (hw : ∀ i x, x ∈ D.carrier i → w i x ≤ 1) :
    PhaseJetBounds.PolynomialJets D f := by
  refine ⟨hf.smooth, ?_⟩
  intro N
  obtain ⟨C, hC, m, hm⟩ := hf.bound N
  refine ⟨C, hC, m, ?_⟩
  intro i j hj x hx
  exact (hm i x hx j hj).trans (by
    have h0 : 0 ≤ C * D.scale i ^ m :=
      mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans (D.one_le_scale i)) _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw i x hx) h0)

/-- Envelope jets are stable under precomposition with linear maps whose norms grow at most
polynomially in the scale. -/
theorem EnvelopeJets.precomp_linear {f : ι → F → G} {w : ι → F → ℝ}
    (hf : EnvelopeJets D' w f) (L : ι → E →L[ℝ] F)
    (hscale : ∀ i, D'.scale i = D.scale i)
    (hmap : ∀ i, MapsTo (L i) (D.carrier i) (D'.carrier i))
    {C : ℝ} {k : ℕ} (hC : 1 ≤ C) (hL : ∀ i, ‖L i‖ ≤ C * D.scale i ^ k) :
    EnvelopeJets D (fun i x ↦ w i (L i x)) (fun i x ↦ f i (L i x)) := by
  refine ⟨fun i x hx ↦ hf.nonneg i _ (hmap i hx),
    fun i ↦ (hf.smooth i).comp (L i).contDiff.contDiffOn (hmap i), ?_⟩
  intro N
  obtain ⟨A, hA, m, hm⟩ := hf.bound N
  refine ⟨A * C ^ N, one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hC), m + k * N, ?_⟩
  intro i x hx j hj
  have hc : 1 ≤ C * D.scale i ^ k :=
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (D.one_le_scale i))
  have hpow : ‖L i‖ ^ j ≤ (C * D.scale i ^ k) ^ N :=
    (pow_le_pow_left₀ (norm_nonneg _) (hL i) j).trans (pow_le_pow_right₀ hc hj)
  have hw := hf.nonneg i (L i x) (hmap i hx)
  have hb : 0 ≤ A * D'.scale i ^ m * w i (L i x) :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hA)
      (pow_nonneg (zero_le_one.trans (D'.one_le_scale i)) _)) hw
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (f i) (L i x)‖ * ‖L i‖ ^ j :=
      JetBounds.norm_jet_comp_linear (D'.isOpen i) (hf.smooth i) (L i) (hmap i hx) j
    _ ≤ (A * D'.scale i ^ m * w i (L i x)) * (C * D.scale i ^ k) ^ N :=
      mul_le_mul (hm i _ (hmap i hx) j hj) hpow (pow_nonneg (norm_nonneg _) _) hb
    _ = _ := by rw [hscale, mul_pow, pow_add, pow_mul]; ring

end LinearPullback

end NavierStokes.PrimaryPulseBounds

/-! ### Jets on native cells with a pointwise growth -/

namespace NavierStokes.PrimaryCopyBounds

open Set PhaseJetBounds
open scoped ContDiff

variable {ι D E F : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A jet domain with a pointwise growth function at least the scale, such as the inverse
distance to the edge of a slow cell. -/
structure JetDomain (ι D : Type*) [NormedAddCommGroup D] extends Domain ι D where
  /-- The pointwise growth function, at least the scale on each carrier. -/
  growth : ι → D → ℝ
  /-- The pointwise growth weight dominates the domain scale on every carrier. -/
  scale_le_growth : ∀ i x, x ∈ carrier i → scale i ≤ growth i x

omit [NormedSpace ℝ D] in
/-- On each carrier, the growth function is at least one. -/
theorem JetDomain.one_le_growth (V : JetDomain ι D) (i : ι) {x : D}
    (hx : x ∈ V.carrier i) : 1 ≤ V.growth i x :=
  (V.one_le_scale i).trans (V.scale_le_growth i x hx)

/-- A jet domain whose growth is its scale. -/
def JetDomain.ofDomain (U : Domain ι D) : JetDomain ι D where
  toDomain := U
  growth i _ := U.scale i
  scale_le_growth _ _ _ := le_rfl

/-- Full jets on varying native cells, retaining their full weight. -/
structure NativeJets (V : JetDomain ι D) (w : ι → D → ℝ) (f : ι → D → E) : Prop where
  /-- The jet weight is nonnegative on every native carrier. -/
  nonneg : ∀ i x, x ∈ V.carrier i → 0 ≤ w i x
  /-- Each family member is smooth on its native carrier. -/
  smooth : ∀ i, ContDiffOn ℝ ∞ (f i) (V.carrier i)
  /-- Finite derivative jets have a polynomial growth bound times the prescribed jet weight. -/
  bound : ∀ m : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ, ∀ i x, x ∈ V.carrier i → ∀ j ≤ m,
    ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C * V.growth i x ^ p * w i x

namespace NativeJets

variable {V : JetDomain ι D} {w : ι → D → ℝ} {f g : ι → D → E}

/-- Native jets depend only on the values on each carrier. -/
theorem congr (hf : NativeJets V w f) (he : ∀ i, EqOn (f i) (g i) (V.carrier i)) :
    NativeJets V w g := by
  refine ⟨hf.nonneg, fun i ↦ (hf.smooth i).congr (fun _ hx ↦ (he i hx).symm), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bound m
  refine ⟨C, hC, p, fun i x hx j hj ↦ ?_⟩
  have hjet := iteratedFDerivWithin_congr (𝕜 := ℝ) (he i) hx j
  rw [iteratedFDerivWithin_of_isOpen j (V.isOpen i) hx,
    iteratedFDerivWithin_of_isOpen j (V.isOpen i) hx] at hjet
  exact hjet ▸ hb i x hx j hj

/-- Native jets are preserved by a fixed bounded linear map. -/
theorem map (hf : NativeJets V w f) (L : E →L[ℝ] F) :
    NativeJets V w (fun i x ↦ L (f i x)) := by
  refine ⟨hf.nonneg, fun i ↦ L.contDiff.comp_contDiffOn (hf.smooth i), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bound m
  refine ⟨(‖L‖ + 1) * C, one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg L]) hC, p, ?_⟩
  intro i x hx j hj
  change ‖iteratedFDeriv ℝ j (L ∘ f i) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left ((hf.smooth i).contDiffAt ((V.isOpen i).mem_nhds hx))
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)]
  calc
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (f i) x‖ := L.norm_compContinuousMultilinearMap_le _
    _ ≤ (‖L‖ + 1) * (C * V.growth i x ^ p * w i x) :=
      mul_le_mul (by linarith) (hb i x hx j hj) (norm_nonneg _) (by linarith [norm_nonneg L])
    _ = _ := by ring

/-- Native jets with the same weight are closed under sums. -/
theorem add (hf : NativeJets V w f) (hg : NativeJets V w g) :
    NativeJets V w (fun i x ↦ f i x + g i x) := by
  refine ⟨hf.nonneg, fun i ↦ (hf.smooth i).add (hg.smooth i), ?_⟩
  intro m
  obtain ⟨A, hA, p, ha⟩ := hf.bound m
  obtain ⟨B, hB, q, hb⟩ := hg.bound m
  refine ⟨A + B, by linarith, p + q, fun i x hx j hj ↦ ?_⟩
  have hG := V.one_le_growth i hx
  have hw := hf.nonneg i x hx
  rw [fun_iteratedFDeriv_add_apply
    (((hf.smooth i).contDiffAt ((V.isOpen i).mem_nhds hx)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))
    (((hg.smooth i).contDiffAt ((V.isOpen i).mem_nhds hx)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))]
  calc
    _ ≤ A * V.growth i x ^ p * w i x + B * V.growth i x ^ q * w i x :=
      (norm_add_le _ _).trans (add_le_add (ha i x hx j hj) (hb i x hx j hj))
    _ ≤ A * V.growth i x ^ (p + q) * w i x + B * V.growth i x ^ (p + q) * w i x := by
      gcongr <;> omega
    _ = _ := by ring

/-- Native jets are closed under negation. -/
theorem neg (hf : NativeJets V w f) : NativeJets V w (fun i x ↦ -f i x) :=
  hf.map (-ContinuousLinearMap.id ℝ E)

/-- Native jets with the same weight are closed under differences. -/
theorem sub (hf : NativeJets V w f) (hg : NativeJets V w g) :
    NativeJets V w (fun i x ↦ f i x - g i x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Chain-rule estimates with point-dependent edge growth. -/
theorem comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : JetDomain ι X} {v : ι → X → ℝ} {g : ι → X → E}
    (hg : NativeJets U v g) {χ : ι → D → X}
    (hχ : PolynomialJets V.toDomain χ)
    (hmap : ∀ i, MapsTo (χ i) (V.carrier i) (U.carrier i))
    (hG : ∀ i x, x ∈ V.carrier i → U.growth i (χ i x) ≤ V.growth i x) :
    NativeJets V (fun i x ↦ v i (χ i x)) (fun i x ↦ g i (χ i x)) := by
  refine ⟨fun i x hx ↦ hg.nonneg i _ (hmap i hx),
    fun i ↦ (hg.smooth i).comp (hχ.smooth i) (hmap i), ?_⟩
  intro m
  obtain ⟨A, hA, p, ha⟩ := hg.bound m
  obtain ⟨B, hB, q, hb⟩ := hχ.bound m
  have hfac : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  refine ⟨(m.factorial : ℝ) * A * B ^ m, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hfac hA) (one_le_pow₀ hB), p + q * m, ?_⟩
  intro i x hx j hj
  have hgrowth := V.one_le_growth i hx
  have hCG : 1 ≤ B * V.growth i x ^ q :=
    one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hgrowth)
  have hw := hg.nonneg i (χ i x) (hmap i hx)
  have h := norm_iteratedFDerivWithin_comp_le (hg.smooth i) (hχ.smooth i)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl j) (U.isOpen i).uniqueDiffOn
    (V.isOpen i).uniqueDiffOn (hmap i) hx
    (C := A * V.growth i x ^ p * v i (χ i x)) (D := B * V.growth i x ^ q)
    (fun a haj ↦ ?_) (fun a ha1 haj ↦ ?_)
  · rw [iteratedFDerivWithin_of_isOpen j (V.isOpen i) hx] at h
    change ‖iteratedFDeriv ℝ j (g i ∘ χ i) x‖ ≤ _
    calc
      _ ≤ (j.factorial : ℝ) * (A * V.growth i x ^ p * v i (χ i x)) *
          (B * V.growth i x ^ q) ^ j := h
      _ ≤ (m.factorial : ℝ) * (A * V.growth i x ^ p * v i (χ i x)) *
          (B * V.growth i x ^ q) ^ m := by
        gcongr
      _ = _ := by rw [mul_pow, pow_add, pow_mul]; ring
  · rw [iteratedFDerivWithin_of_isOpen a (U.isOpen i) (hmap i hx)]
    refine (ha i _ (hmap i hx) a (haj.trans hj)).trans ?_
    have := U.one_le_growth i (hmap i hx)
    gcongr
    exact hG i x hx
  · rw [iteratedFDerivWithin_of_isOpen a (V.isOpen i) hx]
    refine (hb i a (haj.trans hj) x hx).trans ((?_ : B * V.scale i ^ q ≤ B * V.growth i x ^ q).trans
      (by simpa using pow_le_pow_right₀ hCG ha1))
    have := V.one_le_scale i
    gcongr
    exact V.scale_le_growth i x hx

end NativeJets

end NavierStokes.PrimaryCopyBounds

namespace NavierStokes.PrimaryPulseBounds

open Set Function PrimaryCopyBounds
open scoped ContDiff Topology InnerProductSpace BigOperators

section EnvelopeCalculus

variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {D : PhaseJetBounds.Domain ι E} {D' : PhaseJetBounds.Domain ι F}
  {w : ι → E → ℝ} {f : ι → E → G}

/-- Envelope jets are native jets on the domain whose growth is its scale. -/
theorem EnvelopeJets.iff_nativeJets :
    EnvelopeJets D w f ↔ NativeJets (JetDomain.ofDomain D) w f :=
  ⟨fun h ↦ ⟨h.nonneg, h.smooth, h.bound⟩, fun h ↦ ⟨h.nonneg, h.smooth, h.bound⟩⟩

/-- Envelope jets are stable under composition with polynomial-jet maps on matching scales. -/
theorem EnvelopeJets.comp {f : ι → F → G} {w : ι → F → ℝ}
    (hf : EnvelopeJets D' w f) {g : ι → E → F} (hg : PhaseJetBounds.PolynomialJets D g)
    (hscale : ∀ i, D'.scale i = D.scale i)
    (hmap : ∀ i, MapsTo (g i) (D.carrier i) (D'.carrier i)) :
    EnvelopeJets D (fun i x ↦ w i (g i x)) (fun i x ↦ f i (g i x)) :=
  iff_nativeJets.mpr ((iff_nativeJets.mp hf).comp (V := JetDomain.ofDomain D) hg hmap
    (fun i _ _ ↦ (hscale i).le))

end EnvelopeCalculus


section FamilyODE

variable {ι : Type*} {Q H : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every fixed joint jet of the homogeneous family has a single
band-uniform polynomial bound times the original reference envelope. -/
theorem homogeneous_family_envelope_jets
    (D : PhaseJetBounds.Domain ι Q) (V : ι → Set ℝ) (hV : ∀ i, IsOpen (V i))
    (L μ : ι → ℝ) (hI : ∀ i, Icc 0 (L i) ⊆ V i)
    (A : ι → Q × ℝ → H →L[ℝ] H)
    (hA : PhaseJetBounds.PolynomialJets (productDomain D V hV) A)
    (P rate : ι → ℝ → ℝ) (hP : ∀ i t, 0 < P i t)
    (hdP : ∀ i t, HasDerivAt (P i) (rate i t * P i t) t)
    (e : H) (he : ‖e‖ ≤ 1) {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    (hμ : ∀ i, 0 ≤ μ i) (hslot : ∀ i, L i ≤ K₀ * D.scale i)
    (hExp : ∀ i, Real.exp (μ i * L i) ≤ K₀)
    (henergy : ∀ i p, p ∈ D.carrier i → ∀ v ∈ Icc 0 (L i), ∀ x : H,
      ⟪x, A i (p, v) x⟫_ℝ ≤ (rate i v + μ i) * ‖x‖ ^ 2) :
    EnvelopeJets (productDomain D (fun i ↦ Ioo 0 (L i)) (fun _ ↦ isOpen_Ioo))
      (fun i z ↦ P i z.2)
      (fun i ↦ JointODE.reparamSolution 0 (A i) (fun _ ↦ P i 0 • e) (fun _ ↦ 0)) := by
  refine ⟨fun i x _ ↦ (hP i x.2).le, ?_, ?_⟩
  · intro i z hz
    exact (JointODE.reparamSolution_contDiffAt (D.carrier i) (V i) (D.isOpen i) (hV i) (hI i)
      (A i) (fun _ ↦ P i 0 • e) (fun _ ↦ 0) (hA.smooth i) contDiffOn_const contDiffOn_const
      (show z ∈ D.carrier i ×ˢ Icc 0 (L i) from ⟨hz.1, hz.2.1.le, hz.2.2.le⟩)).contDiffWithinAt
  intro N
  obtain ⟨C, hC, m, hm⟩ := hA.bound N
  let K := C + K₀ + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hCK : C ≤ K := by dsimp [K]; linarith
  have hK₀K : K₀ ≤ K := by dsimp [K]; linarith
  let B := (2 : ℝ) ^ (N + 1) * rescaleConstant N K ^ 3
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (hK.trans (le_rescaleConstant N K)))
  refine ⟨B ^ (N + 1), one_le_pow₀ hB, (m + 2) * (N + 1), ?_⟩
  intro i z hz j hj
  have hAj : ∀ k ≤ N, ∀ v ∈ Icc 0 (L i),
      ‖iteratedFDeriv ℝ k (A i) (z.1, v)‖ ≤ K * D.scale i ^ m := by
    intro k hk v hv
    exact (hm i k hk (z.1, v) ⟨hz.1, hI i hv⟩).trans
      (mul_le_mul_of_nonneg_right hCK (pow_nonneg (zero_le_one.trans (D.one_le_scale i)) _))
  have hh := joint_jet_bound (D.one_le_scale i) hK (hμ i) zero_le_one
    ((hslot i).trans (mul_le_mul_of_nonneg_right hK₀K (zero_le_one.trans (D.one_le_scale i))))
    ((hExp i).trans hK₀K) (D.carrier i) (V i) (D.isOpen i) (hV i) (hI i)
    (A i) (hA.smooth i) (P i) (rate i) (hP i) (hdP i) e he (fun _ ↦ 0) contDiffOn_const hz.1
    ⟨hz.2.1.le, hz.2.2.le⟩ (henergy i z.1 hz.1) m N hAj
    (fun k _ v _ ↦ by
      rw [iteratedFDeriv_fun_zero]
      simp only [norm_zero]
      exact mul_nonneg (mul_nonneg (by linarith)
        (pow_nonneg (zero_le_one.trans (D.one_le_scale i)) _)) (hP i v).le) j hj
  rw [one_mul] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (hP i z.2).le
  exact mul_le_mul (pow_le_pow_right₀ hB (Nat.add_le_add_right hj 1))
    (pow_le_pow_right₀ (D.one_le_scale i) (Nat.mul_le_mul_left (m + 2) (Nat.add_le_add_right hj 1)))
    (pow_nonneg (zero_le_one.trans (D.one_le_scale i)) _) (pow_nonneg (zero_le_one.trans hB) _)

end FamilyODE

section IntegratedJets

variable {ι : Type*} {Q H : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Joint coefficient jets control the continuous-path jets in the
supremum norm, uniformly on a fixed compact integration interval. -/
private theorem pathFamily_polynomial (D : PhaseJetBounds.Domain ι Q)
    (V : ι → Set ℝ) (hV : ∀ i, IsOpen (V i)) {a b : ℝ}
    (hI : ∀ i, Icc a b ⊆ V i) {F : ι → Q × ℝ → H}
    (hF : PhaseJetBounds.PolynomialJets (productDomain D V hV) F) :
    PhaseJetBounds.PolynomialJets D (fun i ↦ CompactSmoothFamily.family (Icc a b) (F i)) := by
  refine ⟨fun i ↦ CompactSmoothFamily.contDiffOn_family_of_joint (Icc a b)
    (D.carrier i) (V i) (D.isOpen i) (hV i) (hI i) (F i) (hF.smooth i), ?_⟩
  intro N
  obtain ⟨C, hC, m, hm⟩ := hF.parameter_bound N
  refine ⟨C, hC, m, ?_⟩
  intro i k hk p hp
  have hC0 : 0 ≤ C * D.scale i ^ m :=
    mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans (D.one_le_scale i)) _)
  apply WeightedODEJets.multilinear_norm_le_of_unit _ hC0
  intro v hv
  apply (ContinuousMap.norm_le _ hC0).mpr
  intro t
  rw [CompactSmoothFamily.iteratedFDeriv_family_apply (Icc a b) (D.carrier i) (V i)
    (D.isOpen i) (hV i) (hI i) (F i) (hF.smooth i) hp]
  have hprod : (∏ j, ‖v j‖) ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
    (fun j _ ↦ hv j)
  exact ((iteratedFDeriv ℝ k (fun q ↦ F i (q, t)) p).le_opNorm v).trans
    ((mul_le_mul (hm i p t ⟨hp, hI i t.property⟩ k hk) hprod
      (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)) hC0).trans_eq (mul_one _))

/-- The parameter-dependent integral of a family with polynomial jets again has
polynomial jets. -/
theorem intervalIntegral_polynomial (D : PhaseJetBounds.Domain ι Q)
    (V : ι → Set ℝ) (hV : ∀ i, IsOpen (V i)) {a b : ℝ} (hab : a ≤ b)
    (hI : ∀ i, Icc a b ⊆ V i) {F : ι → Q × ℝ → H}
    (hF : PhaseJetBounds.PolynomialJets (productDomain D V hV) F) :
    PhaseJetBounds.PolynomialJets D (fun i p ↦ ∫ t in a..b, F i (p, t)) := by
  apply ((pathFamily_polynomial D V hV hI hF).clm
    (Core.IntervalPath.integralOperator (E := H) hab a b)).congr
  intro i p hp
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
  exact (IccExtend_val hab _ ⟨t, ht'⟩).trans
    (CompactSmoothFamily.family_apply_of_joint (Icc a b) (hI i) (F i)
      (hF.smooth i).continuousOn hp ⟨t, ht'⟩)

end IntegratedJets

end NavierStokes.PrimaryPulseBounds
