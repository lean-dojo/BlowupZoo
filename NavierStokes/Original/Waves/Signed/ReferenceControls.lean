/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Waves.Primary.Copy.Bounds
import NavierStokes.Waves.Signed.CopyBounds
import NavierStokes.Original.Waves.Physical.Signed
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Reference controls from the prepared primary family

The reference matrix, target, unit pulse, normal motion and action of the signed construction
are all computed from one prepared primary family. `ReferenceBounds` records the jet estimates
and the three scalar Cramer margins that the signed pulses of Lemma 7.4 need, and
`PreparedChart.referenceBounds` produces this record from the prepared phase, the leading target
and the grid mask. `rescale_margins` transports the margins through a change of band
normalization. The last section shows that the measured current-state request has uniform local
jets, which is the request estimate used in Proposition 7.6. All constants are fixed before the
labels, bands and copies are chosen.

## Main definitions

* `ReferenceBounds`: the jet estimates and Cramer margins of the reference controls.
* `PreparedChart`: the primitive local chart geometry of a selected prepared family.
* `PositiveScale`: band scalars with a uniform positive lower bound and an upper bound.

## Main results

* `PreparedChart.referenceBounds`: the reference bounds of a prepared chart.
* `rescale_margins`: the Cramer margins under a change of band normalization.
* `physical_fullRequest_localJets`: the measured current-state request has uniform local jets.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.5: `H` is invertible and `H⁻¹ T0,∗` has positive components; Proposition 7.6: the
  input `Σ ∈ Mα`.
-/

noncomputable section

namespace NavierStokes.SelectedSignedControl

open Set Function Filter PhaseJetBounds PrimaryPulseBounds PrimaryCopyBounds
open WeightedClasses PeriodizedWaveBounds
open scoped ContDiff Topology InnerProductSpace BigOperators

variable {ι Λ I D X E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit normal of the phase of `F`, evaluated at the phase point of the chart
coordinate `χ`. -/
noncomputable def phaseNormal {U : Domain ι PhaseCalculus.Slow}
    (F : PhaseConstruction U) (χ : ι → D → PhaseCalculus.Slow × ℝ) : ι → D → ℝ^3 :=
  fun i x ↦ F.phase.normal i (PrimaryCopyBounds.phasePoint F χ i x)

/-- A proved reference certificate: jet estimates for the chart coordinate, prefactors, target
and mask, together with the three scalar margins of the zeroth-order covariance bounds.
`PreparedChart.referenceBounds` derives every field from a prepared primary family. -/
structure ReferenceBounds (V : JetDomain ι D) (U : Domain ι PhaseCalculus.Slow)
    (F : Fin 2 → PhaseConstruction U) (pref : Fin 2 → ι → ℝ)
    (χ : ι → D → PhaseCalculus.Slow × ℝ) (T : ι → D → Vec2)
    (mask ζ : ι → D → ℝ) where
  /-- The slow domain and the native jet domain use the same scale. -/
  scale : ∀ i, U.scale i = V.scale i
  /-- The chart coordinate has polynomial jet bounds on the native domain. -/
  coordinate_jets : PolynomialJets V.toDomain χ
  /-- The chart coordinate lies in the slow carrier and the open fast-time interval. -/
  coordinate_mem : ∀ i x, x ∈ V.carrier i → χ i x ∈ U.carrier i ×ˢ Ioo (0 : ℝ) 1
  /-- Both pulse prefactors have polynomial jet bounds on the slow domain. -/
  prefactor_jets : ∀ j, PolynomialJets U (fun i _ ↦ pref j i)
  /-- Each target component has native jet bounds with the stated weight. -/
  target_jets : ∀ q, NativeJets V ζ (fun i x ↦ T i x q)
  /-- The pulse mask has polynomial jet bounds on the native domain. -/
  mask_jets : PolynomialJets V.toDomain mask
  /-- The native jet weight is positive on every carrier. -/
  weight_pos : ∀ i x, x ∈ V.carrier i → 0 < ζ i x
  /-- The lower bound for the determinant of the pulse matrix. -/
  determinantGap : ℝ
  /-- The upper bound for the entries of the pulse matrix. -/
  entryBound : ℝ
  /-- The lower bound for the primary entry of the pulse matrix. -/
  primaryLower : ℝ
  /-- The pulse-matrix determinant has a positive lower-bound parameter. -/
  gap_pos : 0 < determinantGap
  /-- The common pulse-matrix entry bound is at least one. -/
  entry_one : 1 ≤ entryBound
  /-- The primary pulse-matrix entry has a positive lower-bound parameter. -/
  lower_pos : 0 < primaryLower
  /-- The pulse matrix and target satisfy the weighted zero-order inversion bounds. -/
  zero_order : ∀ i x, x ∈ V.carrier i →
    PrimaryCovarianceBounds.ZeroOrderBounds (Real.sqrt (V.scale i))
      determinantGap entryBound primaryLower (ζ i x)
      (pulseMatrix F pref χ i x) (T i x)

/-! ## The reference certificate of a prepared chart -/

section Prepared

variable {F₀ : OutgoingProfile.Profile} {W₀ : NominalProfile.Witness F₀}
  (H₀ : NominalConeAssembly.Certificate W₀) {ld : ModulatedProfileAssembly.LoopData W₀}
  (v₀ : ModulatedProfileAssembly.Witness ld)
  {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}

/-- Primitive local chart geometry for a selected prepared family.
The target, matrix, mask and pulse jets are not fields of this record. -/
structure PreparedChart (a : PrimaryGeometryAssembly.Prepared H₀ v₀ upper B r0 N0)
    (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] where
  /-- The native jet domain of the chart. -/
  native : JetDomain (PrimaryGeometryAssembly.Index W₀ a.N) D
  /-- The slow jet domain that the chart coordinate maps into. -/
  slow : JetDomain (PrimaryGeometryAssembly.Index W₀ a.N) PhaseCalculus.Slow
  /-- The chart coordinate: a slow point and a fast time for each native point. -/
  coordinate : PrimaryGeometryAssembly.Index W₀ a.N → D → PhaseCalculus.Slow × ℝ
  /-- The primary slow domain and the native chart use the same scale at every label. -/
  scale : ∀ L, (PrimaryGeometryAssembly.domain W₀ a.N).scale L = native.scale L
  /-- The full chart coordinate has polynomial jet bounds on the native domain. -/
  coordinate_jets : PolynomialJets native.toDomain coordinate
  /-- Each native point maps into the primary slow domain and the open fast-time interval. -/
  maps : ∀ L x, x ∈ native.carrier L →
    coordinate L x ∈ (PrimaryGeometryAssembly.domain W₀ a.N).carrier L ×ˢ Ioo (0 : ℝ) 1
  /-- The slow chart coordinate lies in the positive part of the reference cone. -/
  positive : ∀ L x, x ∈ native.carrier L → (coordinate L x).1 ∈
    PositiveRepresentatives.positivePart (AlignedProfileSpectralCone.referenceSet W₀)
  /-- The slow chart coordinate lies in its designated slow carrier. -/
  slow_maps : ∀ L x, x ∈ native.carrier L → (coordinate L x).1 ∈ slow.carrier L
  /-- The slow growth weight at the image is bounded by the native growth weight. -/
  slow_growth : ∀ L x, x ∈ native.carrier L → slow.growth L (coordinate L x).1 ≤ native.growth L x
  /-- The lower bound for the radius on the slow carrier. -/
  radiusLower : ℝ
  /-- The upper bound for the norm on the slow carrier. -/
  normUpper : ℝ
  /-- The lower bound for the similarity variable `q` on the slow carrier. -/
  qLower : ℝ
  /-- The upper bound for the similarity variable `q` on the slow carrier. -/
  qUpper : ℝ
  /-- The slow carrier has a positive radius floor. -/
  radius_pos : 0 < radiusLower
  /-- The similarity variable has a positive lower bound. -/
  q_pos : 0 < qLower
  /-- The normalized slow coordinates satisfy the prescribed geometric bounds. -/
  geometry : BaseChartJets.GeometryBounds slow.toDomain F₀.data.h radiusLower normUpper qLower
    qUpper (NominalConeAssembly.activeLeft W₀) (NominalConeAssembly.activeRight W₀)
  /-- The reciprocal distance to the parameter edge is controlled by the slow growth weight. -/
  inverse_edge : ∀ L p, p ∈ slow.carrier L →
    (AnnularSlowBase.edgeDistance W₀ (BaseChartJets.normalizedCoordinates F₀.data.h p).2)⁻¹ ≤
      slow.growth L p

namespace PreparedChart

variable {H₀ v₀}
  {a : PrimaryGeometryAssembly.Prepared H₀ v₀ upper B r0 N0}
  (c : PreparedChart H₀ v₀ a D)

/-- The leading target of Section 7, read at the slow point of the chart coordinate. -/
noncomputable def target : PrimaryGeometryAssembly.Index W₀ a.N → D → Vec2 :=
  fun L x k ↦ PrimaryTargetBounds.leadingTarget v₀ (c.coordinate L x).1 k

/-- The moving weight at the slow point of the chart coordinate. -/
noncomputable def weight : PrimaryGeometryAssembly.Index W₀ a.N → D → ℝ :=
  fun L x ↦ PrimaryTargetBounds.movingWeight W₀ (c.coordinate L x).1

/-- The native grid mask of the primary label, read at the slow point of the chart coordinate. -/
noncomputable def mask : PrimaryGeometryAssembly.Index W₀ a.N → D → ℝ :=
  fun L x ↦ PrimaryRepresentatives.nativeMask (PrimaryGeometryAssembly.label W₀ L).1
    (PrimaryGeometryAssembly.label W₀ L).2 (c.coordinate L x).1

/-- Each component of the target has native jets with respect to the moving weight, on the full
cone. -/
theorem target_jets (hcone : LeadingStressWeights.FullTrueCone v₀) (k : Fin 2) :
    NativeJets c.native c.weight (fun L x ↦ c.target L x k) := by
  have ht := (PrimaryCopyBounds.leadingTarget_jets v₀ hcone c.slow
    c.radius_pos c.q_pos c.geometry c.inverse_edge).comp
    (c.coordinate_jets.clm (ContinuousLinearMap.fst ℝ PhaseCalculus.Slow ℝ)) c.slow_maps
    c.slow_growth
  exact ht.map (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) k)

/-- The grid mask has polynomial jets on the native domain. -/
theorem mask_jets : PolynomialJets c.native.toDomain c.mask := by
  apply nativeMask_comp_jets c.native.toDomain
    (fun L x ↦ (c.coordinate L x).1)
    (c.coordinate_jets.clm (ContinuousLinearMap.fst ℝ PhaseCalculus.Slow ℝ))
    (fun L ↦ (PrimaryGeometryAssembly.label W₀ L).1)
    (fun L ↦ (PrimaryGeometryAssembly.label W₀ L).2)
    (fun L ↦ L.val.property.1)
  intro L
  rw [← c.scale L]
  rfl

/-- The moving weight is positive on the native carrier. -/
theorem weight_pos (L : PrimaryGeometryAssembly.Index W₀ a.N) {x : D}
    (hx : x ∈ c.native.carrier L) : 0 < c.weight L x := by
  have hs := c.slow_maps L x hx
  rw [weight, PrimaryTargetBounds.movingWeight_eq W₀ (c.geometry.time L _ hs)
    (c.radius_pos.trans_le (c.geometry.radius L _ hs))]
  apply ActiveAnnulusWeight.radialWeight_pos
  simp only [LeadingStressWeights.leftEdge, LeadingStressWeights.rightEdge,
    Real.exp_log (NominalConeAssembly.activeLeft_pos W₀),
    Real.exp_log (LeadingStressWeights.activeRight_pos W₀)]
  exact c.geometry.x_range L _ hs

/-- The reference certificate of a prepared chart. Every jet field is derived from the prepared
phase, the leading target and the grid mask, and the zeroth-order margins come from `hz`. -/
noncomputable def referenceBounds (hcone : LeadingStressWeights.FullTrueCone v₀)
    (hr0 : 0 < r0) (vr vt : Plane)
    (dg eb il : ℝ) (hdg : 0 < dg) (heb : 1 ≤ eb) (hil : 0 < il)
    (hz : ∀ (L : PrimaryGeometryAssembly.Index W₀ a.N) (p : PhaseCalculus.Slow),
      p ∈ PositiveRepresentatives.positivePart (AlignedProfileSpectralCone.referenceSet W₀) →
      p ∈ (PrimaryGeometryAssembly.domain W₀ a.N).carrier L →
      PrimaryCovarianceBounds.ZeroOrderBounds (Real.sqrt (ChartScales.S (BaseChartJets.cellBand L)))
        dg eb il (PrimaryTargetBounds.movingWeight W₀ p)
        (PrimaryTargetBounds.preparedCovariance H₀ v₀ a vr vt L p)
        (fun k ↦ PrimaryTargetBounds.leadingTarget v₀ p k)) :
    ReferenceBounds c.native (PrimaryGeometryAssembly.domain W₀ a.N)
      (PrimaryGeometryAssembly.construction H₀ v₀ a hr0)
      (preparedPrefactor r0 vr vt) c.coordinate c.target c.mask c.weight where
  scale := c.scale
  coordinate_jets := c.coordinate_jets
  coordinate_mem := c.maps
  prefactor_jets := fun j ↦ preparedPrefactor_jets r0 vr vt a.N j
  target_jets := c.target_jets hcone
  mask_jets := c.mask_jets
  weight_pos := fun L _ hx ↦ c.weight_pos L hx
  determinantGap := dg
  entryBound := eb
  primaryLower := il
  gap_pos := hdg
  entry_one := heb
  lower_pos := hil
  zero_order := by
    intro L x hx
    have h := hz L (c.coordinate L x).1 (c.positive L x hx) (c.maps L x hx).1
    have hscale : c.native.scale L = ChartScales.S (BaseChartJets.cellBand L) := (c.scale L).symm
    simp only [hscale, pulseMatrix, weight] at h ⊢
    exact h

end PreparedChart

end Prepared

/-! ## Transport through affine views -/

/-- Band scalars with a uniform positive lower bound and an upper bound at least one. -/
structure PositiveScale (Λ : Type) where
  /-- The scalar attached to each label and band. -/
  value : Λ → ℕ → ℝ
  /-- The uniform lower bound. -/
  lower : ℝ
  /-- The uniform upper bound. -/
  upper : ℝ
  /-- The common lower bound for the label scales is positive. -/
  lower_pos : 0 < lower
  /-- The common upper bound for the label scales is at least one. -/
  upper_one : 1 ≤ upper
  /-- Every label scale lies between the common lower and upper bounds. -/
  bounds : ∀ l n, lower ≤ value l n ∧ value l n ≤ upper

namespace PositiveScale

variable (a b : PositiveScale Λ)

/-- The values of a positive scale are positive. -/
theorem value_pos (l : Λ) (n : ℕ) : 0 < a.value l n := a.lower_pos.trans_le (a.bounds l n).1

/-- The pointwise product of two positive scales, with product bounds. -/
noncomputable def mul : PositiveScale Λ where
  value l n := a.value l n * b.value l n
  lower := a.lower * b.lower
  upper := a.upper * b.upper
  lower_pos := mul_pos a.lower_pos b.lower_pos
  upper_one := one_le_mul_of_one_le_of_one_le a.upper_one b.upper_one
  bounds l n := ⟨mul_le_mul (a.bounds l n).1 (b.bounds l n).1 b.lower_pos.le
      (a.value_pos l n).le,
    mul_le_mul (a.bounds l n).2 (b.bounds l n).2 (b.value_pos l n).le
      (zero_le_one.trans a.upper_one)⟩

end PositiveScale

/-- Uniform local jets pass to any family that agrees with the given one near each point of the
localization sets. -/
theorem uniform_local_congr {s : StripData X} {K : Λ → ℕ → I → Set X}
    {w : Λ → ℕ → X → ℝ} {α : ℝ} {f g : Λ → ℕ → I → X → E}
    (hf : UniformLocalJets s w α K f)
    (he : ∀ l n i x, x ∈ s.domain → x ∈ K l n i → f l n i =ᶠ[𝓝 x] g l n i) :
    UniformLocalJets s w α K g := by
  refine ⟨fun l n i x hx hi ↦ (hf.smooth l n i x hx hi).congr_of_eventuallyEq
    (he l n i x hx hi).symm, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨C, hC, p, ?_⟩
  intro l n i x hx hi j hj
  rw [← ((he l n i x hx hi).iteratedFDeriv ℝ j).self_of_nhds]
  exact hb l n i x hx hi j hj

/-- Changing the band normalization from `r` to `R` and scaling the target by `c ^ 2` keeps the
Cramer margins, with the constants `rlo ^ 2 * dg`, `rhi * eb` and `clo ^ 2 * il`. -/
theorem rescale_margins {r R dg eb il ζ c clo rlo rhi : ℝ} {H : Mat2} {T : Vec2}
    (h : PrimaryCovarianceBounds.ZeroOrderBounds r dg eb il ζ H T)
    (hr : 1 ≤ r) (hdg : 0 ≤ dg) (hil : 0 ≤ il) (hζ : 0 ≤ ζ) (hclo : 0 < clo) (hc : clo ≤ c)
    (hrlo : 0 < rlo) (hlo : rlo ≤ R / r) (hhi : R / r ≤ rhi) :
    rlo ^ 2 * dg ≤ |(normalizedMatrix R H).det| ∧
    (∀ i j, |R * H i j| ≤ rhi * eb) ∧
    (∀ j, (clo ^ 2 * il) * ζ ≤ SmoothCovariance.weights H (c ^ 2 • T) j) := by
  have hratio : 0 < R / r := hrlo.trans_le hlo
  have hdet : |(normalizedMatrix R H).det| = (R / r) ^ 2 * |(normalizedMatrix r H).det| := by
    simp only [normalizedMatrix_det, abs_mul, abs_sq]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hdet]
    exact mul_le_mul (pow_le_pow_left₀ hrlo.le hlo 2) h.determinant hdg (sq_nonneg _)
  · intro i j
    have hentry : R * H i j = (R / r) * (r * H i j) := by field_simp
    rw [hentry, abs_mul, abs_of_pos hratio]
    exact mul_le_mul hhi (h.entries i j) (abs_nonneg _) (hratio.le.trans hhi)
  · intro j
    rw [PhysicalSignedWave.weights_smul_target, Pi.smul_apply, smul_eq_mul]
    simpa only [mul_assoc] using mul_le_mul (pow_le_pow_left₀ hclo.le hc 2)
      (h.weight_lower hr hil hζ j) (mul_nonneg hil hζ) (sq_nonneg c)

/-! ## The signed request is the measured current-state request -/

/-- A mean class with a single weight gives uniform local jets for any localization sets. -/
private theorem uniformLocalJets_of_memClass {s : StripData X} {w : ℕ → X → ℝ} {α : ℝ}
    {f : ℕ → X → E} (hf : MemClass s w α f) (K : Λ → ℕ → I → Set X) :
    UniformLocalJets s (fun _ ↦ w) α K (fun _ n _ ↦ f n) := by
  refine ⟨fun _ n _ x hx _ ↦ (hf.smooth n).contDiffAt (s.isOpen_domain.mem_nhds hx), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨C, hC, p, fun _ n _ x hx _ j hj ↦ hb n x hx j hj⟩

/-- The residual smoothness, moving support and incoming mean classes of the current state give the
copy-uniform estimate for the full request, one order lower. No request jet is assumed. -/
theorem physical_fullRequest_localJets {coord : ℝ} (U : LocalSignedRequest.SlowRegion coord)
    (P : SignedStressPrimitive.Patch) {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (ctx : CorrectionState.Context LocalSignedRequest.Point)
    (u : CorrectionState.State LocalSignedRequest.Point) (α : ℝ)
    (hθ : ∀ n, ContDiffOn ℝ ∞ (u.thetaResidual ctx n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hz : ∀ n, ContDiffOn ℝ ∞ (u.axialResidual ctx n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hsθ : ∀ n, LocalSignedRequest.MovingSupport P.a P.b coord U.carrier (u.thetaResidual ctx n))
    (hsz : ∀ n, LocalSignedRequest.MovingSupport P.a P.b coord U.carrier (u.axialResidual ctx n))
    (hcθ : MeanClass (LocalSignedRequest.movingStripData U P.a P.b cL cR P.a_pos hcL hcR
      ε L hε hεone hL) α (u.thetaResidual ctx))
    (hcz : MeanClass (LocalSignedRequest.movingStripData U P.a P.b cL cR P.a_pos hcL hcR
      ε L hε hεone hL) α (u.axialResidual ctx))
    (K : Λ → ℕ → I → Set (LocalSignedRequest.Point × ℝ)) :
    let s := LocalSignedRequest.movingStripData U P.a P.b cL cR P.a_pos hcL hcR ε L hε hεone hL
    ∀ q, UniformLocalJets (HarmonicWaveInteraction.productStrip s)
      (fun _ _ x ↦ s.zeta x.1) (α - 1) K
      (fun _ n _ x ↦ LocalSignedRequest.fullRequest s P coord ctx u n x q) := by
  exact fun q ↦ uniformLocalJets_of_memClass (LocalSignedRequest.fullRequest_class _ P coord ctx u
    (LocalSignedRequest.normalizedRequest_class U P hcL hcR ε L hε hεone hL ctx u α
      hθ hz hsθ hsz hcθ hcz) q) K

end NavierStokes.SelectedSignedControl
