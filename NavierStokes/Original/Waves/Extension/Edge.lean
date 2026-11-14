/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Waves.Primary.Copy.Bounds
import NavierStokes.Original.Waves.Physical.ClassBounds
import NavierStokes.Original.Mean.Gauge.Potential.VariableMean
import NavierStokes.Analysis.Flat.ZeroExtension

/-!
# Smooth zero extension across both moving radial edges

The wave amplitudes of Section 6.4 are defined only inside a moving annulus `a < ρ < b`, where
`ρ` is the normalized profile radius. The class bounds (6.29) control every derivative by the
square-root edge weight `√ζ` times a power of `δ⁻¹`, and `√ζ` absorbs every such power. These
bounds make the zero extension smooth, with all derivatives vanishing on both boundary
hypersurfaces. The raw coefficient is used only inside the annulus. The general statement is
for an arbitrary smooth defining function `ρ`; the last sections specialize it to the native
coordinates of the primary and signed constructions.

## Main definitions

* `window`, `extension`: the open window `a < ρ < b` and the zero extension outside it.
* `EdgeControl`, `BoundaryControls`: flat controls of the derivatives at the two edges.
* `nativeRadius`, `nativeExtension`: the native radius and the native zero extension.

## Main results

* `extension_contDiffOn`: under the boundary controls the zero extension is smooth.
* `iteratedFDeriv_extension_edge`: every derivative of the extension vanishes on both edges.
* `boundaryControls_of_majorants`: the weight `√ζ` supplies both boundary controls.
* `NativeJets.native_zero_extension`: smooth zero extension of a native coefficient.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Definition 6.5: the smooth zero extension across both shell edges under the bounds (6.29).
-/

noncomputable section

namespace NavierStokes.WaveEdgeExtension

open Set Filter Function PrimaryCopyBounds
open scoped Topology ContDiff

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open window `a < ρ < b`. -/
noncomputable def window (ρ : D → ℝ) (a b : ℝ) : Set D :=
  {x | a < ρ x ∧ ρ x < b}

/-- The part of `Ω` inside the window. -/
noncomputable def windowDomain (Ω : Set D) (ρ : D → ℝ) (a b : ℝ) : Set D :=
  Ω ∩ window ρ a b

/-- The zero extension of `f` outside the window. -/
noncomputable def extension (ρ : D → ℝ) (a b : ℝ) (f : D → E) (x : D) : E :=
  by classical exact if x ∈ window ρ a b then f x else 0

omit [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℝ E] in
/-- The zero extension agrees with `f` inside the window. -/
theorem extension_inside (ρ : D → ℝ) (a b : ℝ) (f : D → E) {x : D}
    (hx : x ∈ window ρ a b) : extension ρ a b f x = f x := by classical exact ite_eq_left hx

omit [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℝ E] in
/-- The zero extension vanishes outside the window. -/
theorem extension_outside (ρ : D → ℝ) (a b : ℝ) (f : D → E) {x : D}
    (hx : x ∉ window ρ a b) : extension ρ a b f x = 0 := by classical exact ite_eq_right hx

omit [NormedSpace ℝ D] in
/-- The window domain is open when `Ω` is open and `ρ` is continuous on it. -/
theorem windowDomain_open {Ω : Set D} (hΩ : IsOpen Ω) {ρ : D → ℝ}
    (hρ : ContinuousOn ρ Ω) (a b : ℝ) : IsOpen (windowDomain Ω ρ a b) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem (hΩ.mem_nhds hx.1)
    ((hρ x hx.1).continuousAt (hΩ.mem_nhds hx.1) (isOpen_Ioo.mem_nhds hx.2))

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
/-- Inside the window the zero extension has the germ of `f`. -/
theorem extension_germ_inside {ρ : D → ℝ} (a b : ℝ) (f : D → E) {x : D}
    (hρ : ContinuousAt ρ x) (hx : x ∈ window ρ a b) :
    extension ρ a b f =ᶠ[𝓝 x] f := by
  filter_upwards [hρ (isOpen_Ioo.mem_nhds hx)] with y hy
  exact extension_inside ρ a b f hy

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
/-- Below the left edge the zero extension has the zero germ. -/
theorem extension_germ_left {ρ : D → ℝ} (a b : ℝ) (f : D → E) {x : D}
    (hρ : ContinuousAt ρ x) (hx : ρ x < a) :
    extension ρ a b f =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [hρ (Iio_mem_nhds hx)] with y hy
  exact extension_outside ρ a b f (fun hw ↦ (not_lt_of_ge hy.le) hw.1)

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
/-- Beyond the right edge the zero extension has the zero germ. -/
theorem extension_germ_right {ρ : D → ℝ} (a b : ℝ) (f : D → E) {x : D}
    (hρ : ContinuousAt ρ x) (hx : b < ρ x) :
    extension ρ a b f =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [hρ (Ioi_mem_nhds hx)] with y hy
  exact extension_outside ρ a b f (fun hw ↦ (not_lt_of_ge hy.le) hw.2)

/-- A local bound on a tensor field from the interior side of an edge, flat in
the edge distance `d`. -/
def EdgeControl (ρ : D → ℝ) (a b : ℝ) (d : D → ℝ) (c : ℝ)
    (g : D → E) (x : D) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ᶠ y in 𝓝 x, y ∈ window ρ a b →
    0 < d y ∧ ‖g y‖ ≤ C * FlatCutoff.edge c (d y) / (d y) ^ N

/-- A smooth defining function may replace the straight edge coordinate.
Its derivative controls its distance by ambient distance. -/
private theorem hasFDerivAt_extension_boundary {ρ d : D → ℝ} {a b c : ℝ}
    {g : D → E} {x : D} (hc : 0 < c) (hx : x ∉ window ρ a b)
    (hd : DifferentiableAt ℝ d x) (hdx : d x = 0)
    (hB : EdgeControl ρ a b d c g x) :
    HasFDerivAt (extension ρ a b g) (0 : D →L[ℝ] E) x := by
  obtain ⟨C, _, N, hbound⟩ := hB
  obtain ⟨K, hK, hLip⟩ := hd.isBigO_sub.exists_pos
  have hdist : ∀ᶠ y in 𝓝 x, ‖d y‖ ≤ K * ‖y - x‖ := by
    simpa only [hdx, sub_zero] using hLip.bound
  rw [hasFDerivAt_iff_isLittleO]
  simp only [extension_outside ρ a b g hx, _root_.zero_apply, sub_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hlim : Tendsto (fun t : ℝ ↦ C * FlatCutoff.edge c t / t ^ (N + 1))
      (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using
      (FlatZeroExtension.edge_div_pow_tendsto_zero hc (N + 1)).const_mul C
  have hdc : Tendsto d (𝓝 x) (𝓝 0) := by simpa only [ContinuousAt, hdx] using hd.continuousAt
  have hsmall : ∀ᶠ y in 𝓝 x, C * FlatCutoff.edge c (d y) / (d y) ^ (N + 1) < ε / K :=
    (hlim.comp hdc).eventually (Iio_mem_nhds (div_pos hε hK))
  filter_upwards [hbound, hdist, hsmall] with y hy hdy hsy
  by_cases hi : y ∈ window ρ a b
  · rw [extension_inside ρ a b g hi]
    obtain ⟨hpos, hgb⟩ := hy hi
    have hs : C * FlatCutoff.edge c (d y) / (d y) ^ N ≤ (ε / K) * d y := by
      apply (div_le_iff₀ hpos).mp
      simpa only [div_div, pow_succ] using hsy.le
    have hdle : d y ≤ K * ‖y - x‖ := by
      simpa only [Real.norm_eq_abs, abs_of_pos hpos] using hdy
    calc
      _ ≤ C * FlatCutoff.edge c (d y) / (d y) ^ N := hgb
      _ ≤ (ε / K) * d y := hs
      _ ≤ (ε / K) * (K * ‖y - x‖) := mul_le_mul_of_nonneg_left hdle (div_pos hε hK).le
      _ = ε * ‖y - x‖ := by field_simp
  · rw [extension_outside ρ a b g hi, norm_zero]
    exact mul_nonneg hε.le (norm_nonneg _)

/-- The logarithmic edge coordinate `log (ρ / a)`. -/
noncomputable def logCoordinate (ρ : D → ℝ) (a : ℝ) (x : D) : ℝ :=
  WeightedRadialPrimitive.logPosition a (ρ x)

/-- The logarithmic coordinate is differentiable where `ρ` is differentiable and positive. -/
private theorem logCoordinate_differentiableAt {ρ : D → ℝ} {a : ℝ} (ha : 0 < a) {x : D}
    (hρ : DifferentiableAt ℝ ρ x) (hx : 0 < ρ x) :
    DifferentiableAt ℝ (logCoordinate ρ a) x := by
  change DifferentiableAt ℝ (fun y ↦ Real.log (ρ y / a)) x
  have hdiv : DifferentiableAt ℝ (fun y ↦ ρ y / a) x := by fun_prop
  exact hdiv.log (div_ne_zero hx.ne' ha.ne')

/-- Flat edge controls for every derivative of `f`, at the left edge in the
logarithmic coordinate and at the right edge in its distance to `log (b / a)`. -/
def BoundaryControls (Ω : Set D) (ρ : D → ℝ) (a b cL cR : ℝ) (f : D → E) : Prop :=
  (∀ n x, x ∈ Ω → ρ x = a →
    EdgeControl ρ a b (logCoordinate ρ a) cL (iteratedFDeriv ℝ n f) x) ∧
  (∀ n x, x ∈ Ω → ρ x = b →
    EdgeControl ρ a b (fun y ↦ WeightedRadialPrimitive.logLength a b - logCoordinate ρ a y)
      cR (iteratedFDeriv ℝ n f) x)

/-- The zero extensions of the derivative tensors of `f`. -/
noncomputable def extendedJets (ρ : D → ℝ) (a b : ℝ) (f : D → E) (x : D) :
    FormalMultilinearSeries ℝ D E := fun n ↦ extension ρ a b (iteratedFDeriv ℝ n f) x

/-- Each extended jet is differentiable on `Ω` with derivative the next extended jet. -/
theorem extendedJets_hasFDerivAt {Ω : Set D} (hΩ : IsOpen Ω) {ρ : D → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) {f : D → E}
    (hf : ContDiffOn ℝ ∞ f (windowDomain Ω ρ a b))
    (hB : BoundaryControls Ω ρ a b cL cR f)
    (n : ℕ) {x : D} (hx : x ∈ Ω) :
    HasFDerivAt (fun y ↦ extendedJets ρ a b f y n)
      (extendedJets ρ a b f x (n + 1)).curryLeft x := by
  have hρc := (hρ.contDiffAt (hΩ.mem_nhds hx)).continuousAt
  have hρd := (hρ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  change HasFDerivAt (extension ρ a b (iteratedFDeriv ℝ n f))
    (extension ρ a b (iteratedFDeriv ℝ (n + 1) f) x).curryLeft x
  have hcurry : (0 : D[×(n + 1)]→L[ℝ] E).curryLeft = 0 := by rfl
  rcases lt_trichotomy (ρ x) a with hleft | heq | hleft
  · have hn : x ∉ window ρ a b := fun h ↦ (not_lt_of_ge hleft.le) h.1
    rw [extension_outside ρ a b _ hn, hcurry]
    simpa using (hasFDerivAt_const (0 : D[×n]→L[ℝ] E) x).congr_of_eventuallyEq
      (extension_germ_left a b _ hρc hleft)
  · have hn : x ∉ window ρ a b := by
      simp only [window, Set.mem_ofPred_eq, heq, lt_self_iff_false, false_and, not_false_eq_true]
    rw [extension_outside ρ a b _ hn, hcurry]
    have hlog := logCoordinate_differentiableAt ha hρd (by simpa only [heq] using ha)
    have hzero : logCoordinate ρ a x = 0 := by
      simp only [logCoordinate, WeightedRadialPrimitive.logPosition, heq, div_self ha.ne',
          Real.log_one]
    simpa using hasFDerivAt_extension_boundary hcL hn hlog hzero (hB.1 n x hx heq)
  · rcases lt_trichotomy (ρ x) b with hright | heq | hright
    · have hin : x ∈ window ρ a b := ⟨hleft, hright⟩
      rw [extension_inside ρ a b _ hin]
      have hd := Core.hasFDerivAt_iteratedFDeriv
        (hf.contDiffAt ((windowDomain_open hΩ hρ.continuousOn a b).mem_nhds ⟨hx, hin⟩)) n
      exact hd.congr_of_eventuallyEq (extension_germ_inside a b _ hρc hin)
    · have hn : x ∉ window ρ a b := fun h ↦ by simpa only [heq, lt_self_iff_false] using h.2
      rw [extension_outside ρ a b _ hn, hcurry]
      have hlog := logCoordinate_differentiableAt ha hρd (by simpa only [heq] using ha.trans hab)
      have hzero : WeightedRadialPrimitive.logLength a b - logCoordinate ρ a x = 0 := by
        simp only [logCoordinate, heq, WeightedRadialPrimitive.logPosition,
          WeightedRadialPrimitive.logLength, sub_self]
      simpa using hasFDerivAt_extension_boundary hcR hn ((differentiableAt_const _).sub hlog)
        hzero (hB.2 n x hx heq)
    · have hn : x ∉ window ρ a b := fun h ↦ (not_lt_of_ge hright.le) h.2
      rw [extension_outside ρ a b _ hn, hcurry]
      simpa using (hasFDerivAt_const (0 : D[×n]→L[ℝ] E) x).congr_of_eventuallyEq
        (extension_germ_right a b _ hρc hright)

/-- The extended jets form a Taylor series of the zero extension on `Ω`. -/
theorem hasFTaylorSeriesUpToOn_extension {Ω : Set D} (hΩ : IsOpen Ω) {ρ : D → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) {f : D → E}
    (hf : ContDiffOn ℝ ∞ f (windowDomain Ω ρ a b))
    (hB : BoundaryControls Ω ρ a b cL cR f) :
    HasFTaylorSeriesUpToOn ∞ (extension ρ a b f) (extendedJets ρ a b f) Ω := by
  classical
  constructor
  · intro x _
    by_cases hi : x ∈ window ρ a b
    · simp only [extendedJets, extension, ite_eq_left hi]
      rfl
    · simp only [extendedJets, extension, ite_eq_right hi]
      rfl
  · intro n _ x hx
    exact (extendedJets_hasFDerivAt hΩ hρ ha hab hcL hcR hf hB n hx).hasFDerivWithinAt
  · intro n _ x hx
    exact (extendedJets_hasFDerivAt hΩ hρ ha hab hcL hcR hf hB n hx).continuousAt.continuousWithinAt

/-- Under the boundary controls the zero extension is smooth on `Ω`. -/
theorem extension_contDiffOn {Ω : Set D} (hΩ : IsOpen Ω) {ρ : D → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) {f : D → E}
    (hf : ContDiffOn ℝ ∞ f (windowDomain Ω ρ a b))
    (hB : BoundaryControls Ω ρ a b cL cR f) :
    ContDiffOn ℝ ∞ (extension ρ a b f) Ω :=
  (hasFTaylorSeriesUpToOn_extension hΩ hρ ha hab hcL hcR hf hB).contDiffOn

/-- The derivatives of the zero extension are the zero extensions of the derivatives. -/
theorem iteratedFDeriv_extension {Ω : Set D} (hΩ : IsOpen Ω) {ρ : D → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) {f : D → E}
    (hf : ContDiffOn ℝ ∞ f (windowDomain Ω ρ a b))
    (hB : BoundaryControls Ω ρ a b cL cR f) (n : ℕ) {x : D} (hx : x ∈ Ω) :
    iteratedFDeriv ℝ n (extension ρ a b f) x = extension ρ a b (iteratedFDeriv ℝ n f) x := by
  have h := hasFTaylorSeriesUpToOn_extension hΩ hρ ha hab hcL hcR hf hB
  have he := (h.eq_iteratedFDerivWithin_of_uniqueDiffOn
    (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n).le hΩ.uniqueDiffOn hx).symm
  rwa [iteratedFDerivWithin_of_isOpen n hΩ hx] at he

/-- Every derivative of the zero extension vanishes on both edges. -/
theorem iteratedFDeriv_extension_edge {Ω : Set D} (hΩ : IsOpen Ω) {ρ : D → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) {f : D → E}
    (hf : ContDiffOn ℝ ∞ f (windowDomain Ω ρ a b))
    (hB : BoundaryControls Ω ρ a b cL cR f) (n : ℕ) {x : D} (hx : x ∈ Ω)
    (hedge : ρ x = a ∨ ρ x = b) :
    iteratedFDeriv ℝ n (extension ρ a b f) x = 0 := by
  rw [iteratedFDeriv_extension hΩ hρ ha hab hcL hcR hf hB n hx]
  apply extension_outside
  rcases hedge with hl | hr
  · intro h; exact (not_lt_of_ge hl.le) h.1
  · intro h; exact (not_lt_of_ge hr.ge) h.2

/-! ## Explicit two-edge Gaussian bounds -/

/-- Inside the interval, `√ζ` with rates `cL, cR` is `ζ` with rates `cL/2, cR/2`. -/
theorem sqrt_zeta {L t : ℝ} (ht : t ∈ Ioo 0 L) (cL cR : ℝ) :
    Real.sqrt (WeightedRadialPrimitive.zeta cL cR L t) =
      WeightedRadialPrimitive.zeta (cL / 2) (cR / 2) L t := by
  rw [Real.sqrt_eq_rpow, PhysicalClassBounds.zeta_rpow ht]
  congr 1 <;> ring

/-- Near the left edge, a power of `δ⁻¹` times `√ζ` is bounded by a flat cutoff over a power of the
distance. -/
private theorem half_weight_left {cL cR L t : ℝ} (hcR : 0 ≤ cR) (ht : 0 < t)
    (ht1 : t ≤ 1) (htL : t ≤ L / 2) (m : ℕ) :
    (max 1 (WeightedRadialPrimitive.delta L t)⁻¹) ^ m *
        Real.sqrt (WeightedRadialPrimitive.zeta cL cR L t) ≤
      FlatCutoff.edge (cL / 2) t / t ^ m := by
  have hinside : t ∈ Ioo 0 L := ⟨ht, by linarith⟩
  have hδ : WeightedRadialPrimitive.delta L t = t := by
    rw [WeightedRadialPrimitive.delta_left_half htL, min_eq_right ht1]
  have hi : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
  rw [hδ, max_eq_right hi, sqrt_zeta hinside]
  have he : WeightedRadialPrimitive.zeta (cL / 2) (cR / 2) L t ≤ FlatCutoff.edge (cL / 2) t :=
    mul_le_of_le_one_right (FlatCutoff.edge_nonneg _ _)
      (FlatCutoff.edge_le_one (div_nonneg hcR (by norm_num)) _)
  calc
    _ ≤ (t⁻¹) ^ m * FlatCutoff.edge (cL / 2) t :=
      mul_le_mul_of_nonneg_left he (pow_nonneg (inv_nonneg.mpr ht.le) _)
    _ = _ := by simp only [inv_pow, div_eq_mul_inv, mul_comm]

/-- Near the right edge, a power of `δ⁻¹` times `√ζ` is bounded by a flat cutoff over a power of the
distance. -/
private theorem half_weight_right {cL cR L t : ℝ} (hcL : 0 ≤ cL) (ht : t < L)
    (ht1 : L - t ≤ 1) (htL : L / 2 ≤ t) (m : ℕ) :
    (max 1 (WeightedRadialPrimitive.delta L t)⁻¹) ^ m *
        Real.sqrt (WeightedRadialPrimitive.zeta cL cR L t) ≤
      FlatCutoff.edge (cR / 2) (L - t) / (L - t) ^ m := by
  have h := half_weight_left (cL := cR) (cR := cL) hcL (sub_pos.mpr ht) ht1
    (show L - t ≤ L / 2 by linarith) m
  simpa only [WeightedRadialPrimitive.delta, WeightedRadialPrimitive.zeta,
    sub_sub_cancel, min_comm (L - t) t, mul_comm] using h

/-- The two-edge weight `ζ` in the logarithmic edge coordinate. -/
noncomputable def flatWeight (ρ : D → ℝ) (a b cL cR : ℝ) (x : D) : ℝ :=
  WeightedRadialPrimitive.zeta cL cR (WeightedRadialPrimitive.logLength a b) (logCoordinate ρ a x)

/-- The growth factor `max 1 δ⁻¹` in the logarithmic edge coordinate. -/
noncomputable def edgeGrowth (ρ : D → ℝ) (a b : ℝ) (x : D) : ℝ :=
  max 1 (WeightedRadialPrimitive.delta (WeightedRadialPrimitive.logLength a b)
      (logCoordinate ρ a x))⁻¹

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The growth factor is at least one. -/
private theorem edgeGrowth_one_le (ρ : D → ℝ) (a b : ℝ) (x : D) : 1 ≤ edgeGrowth ρ a b x :=
  le_max_left _ _

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
/-- An edge control from a local factorization `H · P` with `P` locally bounded. -/
private theorem edgeControl_of_factor {ρ d H P : D → ℝ} {a b c C : ℝ}
    {g : D → E} {x : D} {N : ℕ} (hC : 0 ≤ C) (hP : ContinuousAt P x)
    (hH : ∀ y, 0 ≤ H y)
    (hb : ∀ᶠ y in 𝓝 x, y ∈ window ρ a b → ‖g y‖ ≤ C * H y * P y)
    (hh : ∀ᶠ y in 𝓝 x, y ∈ window ρ a b →
      0 < d y ∧ H y ≤ FlatCutoff.edge c (d y) / (d y) ^ N) :
    EdgeControl ρ a b d c g x := by
  let M := |P x| + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hPM : P x < M := by dsimp [M]; linarith [le_abs_self (P x)]
  have hp' : ∀ᶠ y in 𝓝 x, P y < M := hP.eventually (Iio_mem_nhds hPM)
  have hp : ∀ᶠ y in 𝓝 x, P y ≤ M := hp'.mono (fun _ hy ↦ hy.le)
  refine ⟨C * M, mul_nonneg hC hM, N, ?_⟩
  filter_upwards [hb, hh, hp] with y hby hhy hpy
  intro hi
  refine ⟨(hhy hi).1, ?_⟩
  calc
    _ ≤ C * H y * P y := hby hi
    _ ≤ C * H y * M := mul_le_mul_of_nonneg_left hpy (mul_nonneg hC (hH y))
    _ = (C * M) * H y := by ring
    _ ≤ (C * M) * (FlatCutoff.edge c (d y) / (d y) ^ N) :=
      mul_le_mul_of_nonneg_left (hhy hi).2 (mul_nonneg hC hM)
    _ = _ := by rw [mul_div_assoc]

/-- The square-root two-edge weight supplies both boundary controls.
The envelope only needs to be continuous near the boundary, where its local
bound is absorbed into the constant. -/
theorem boundaryControls_of_majorants {Ω : Set D} (hΩ : IsOpen Ω) {ρ P : D → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hP : ContinuousOn P Ω)
    {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    {f : D → E}
    (hb : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ y ∈ windowDomain Ω ρ a b,
      ‖iteratedFDeriv ℝ m f y‖ ≤ C * edgeGrowth ρ a b y ^ N *
        Real.sqrt (flatWeight ρ a b cL cR y) * P y) :
    BoundaryControls Ω ρ a b (cL / 2) (cR / 2) f := by
  have hL := WeightedRadialPrimitive.logLength_pos ha hab
  constructor
  · intro m x hx hxa
    obtain ⟨C, hC, N, hbound⟩ := hb m
    have hd := logCoordinate_differentiableAt ha
      ((hρ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)) (by simpa only [hxa] using ha)
    have hzero : logCoordinate ρ a x = 0 := by
      simp only [logCoordinate, WeightedRadialPrimitive.logPosition, hxa, div_self ha.ne',
          Real.log_one]
    apply edgeControl_of_factor (H := fun y ↦ edgeGrowth ρ a b y ^ N *
      Real.sqrt (flatWeight ρ a b cL cR y)) hC ((hP x hx).continuousAt (hΩ.mem_nhds hx))
    · intro y
      exact mul_nonneg (pow_nonneg (zero_le_one.trans (edgeGrowth_one_le ρ a b y)) _)
        (Real.sqrt_nonneg _)
    · filter_upwards [hΩ.mem_nhds hx] with y hy
      intro hi
      simpa only [mul_assoc] using hbound y ⟨hy, hi⟩
    · have hsmall : ∀ᶠ y in 𝓝 x, logCoordinate ρ a y < 1 ∧
          logCoordinate ρ a y < WeightedRadialPrimitive.logLength a b / 2 :=
        (hd.continuousAt.eventually (Iio_mem_nhds (by simpa only [hzero] using zero_lt_one))).and
          (hd.continuousAt.eventually (Iio_mem_nhds (by simpa only [hzero] using half_pos hL)))
      filter_upwards [hsmall] with y hy
      intro hi
      have ht := WeightedRadialPrimitive.logPosition_mem ha hi
      refine ⟨ht.1, ?_⟩
      exact half_weight_left hcR.le ht.1 hy.1.le hy.2.le N
  · intro m x hx hxb
    obtain ⟨C, hC, N, hbound⟩ := hb m
    have hd := logCoordinate_differentiableAt ha
      ((hρ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
          (by simpa only [hxb] using ha.trans hab)
    have hd' := (differentiableAt_const (WeightedRadialPrimitive.logLength a b)).fun_sub hd
    have hzero : WeightedRadialPrimitive.logLength a b - logCoordinate ρ a x = 0 := by
      simp only [logCoordinate, hxb, WeightedRadialPrimitive.logPosition,
        WeightedRadialPrimitive.logLength, sub_self]
    apply edgeControl_of_factor (H := fun y ↦ edgeGrowth ρ a b y ^ N *
      Real.sqrt (flatWeight ρ a b cL cR y)) hC ((hP x hx).continuousAt (hΩ.mem_nhds hx))
    · intro y
      exact mul_nonneg (pow_nonneg (zero_le_one.trans (edgeGrowth_one_le ρ a b y)) _)
        (Real.sqrt_nonneg _)
    · filter_upwards [hΩ.mem_nhds hx] with y hy
      intro hi
      simpa only [mul_assoc] using hbound y ⟨hy, hi⟩
    · have hsmall : ∀ᶠ y in 𝓝 x, WeightedRadialPrimitive.logLength a b - logCoordinate ρ a y < 1 ∧
          WeightedRadialPrimitive.logLength a b - logCoordinate ρ a y <
            WeightedRadialPrimitive.logLength a b / 2 :=
        (hd'.continuousAt.eventually (Iio_mem_nhds (by simpa only [hzero] using zero_lt_one))).and
          (hd'.continuousAt.eventually (Iio_mem_nhds (by simpa only [hzero] using half_pos hL)))
      filter_upwards [hsmall] with y hy
      intro hi
      have ht := WeightedRadialPrimitive.logPosition_mem ha hi
      refine ⟨sub_pos.mpr ht.2, ?_⟩
      exact half_weight_right hcL.le ht.2 hy.1.le (by
        change WeightedRadialPrimitive.logLength a b / 2 ≤ logCoordinate ρ a y
        linarith [hy.2]) N

section NativeBounds

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*}

/-- Reduce the native class estimate without differentiating the
weight or discarding any of its flat-edge factor. -/
private theorem native_jet_majorant {V : JetDomain ι X} {Ω : Set X} {ρ : X → ℝ}
    {a b cL cR : ℝ} {A S : ι → ℝ} {P : ι → X → ℝ} {f : ι → X → E}
    (hf : NativeJets V (fun i x ↦ A i * Real.sqrt (flatWeight ρ a b cL cR x) * P i x) f)
    (hA : ∀ i, 0 ≤ A i) (hS : ∀ i, 1 ≤ S i)
    (hP : ∀ i x, x ∈ Ω → 0 ≤ P i x)
    (hdom : ∀ i, windowDomain Ω ρ a b ⊆ V.carrier i)
    (q : ℕ) (hG : ∀ i x, x ∈ windowDomain Ω ρ a b →
      V.growth i x ≤ S i * edgeGrowth ρ a b x ^ q)
    (i : ι) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ x ∈ windowDomain Ω ρ a b,
      ‖iteratedFDeriv ℝ m (f i) x‖ ≤
        C * edgeGrowth ρ a b x ^ N * Real.sqrt (flatWeight ρ a b cL cR x) * P i x := by
  obtain ⟨C, hC, p, hb⟩ := hf.bound m
  refine ⟨C * S i ^ p * A i, by have := hA i; have := hS i; positivity, q * p, ?_⟩
  intro x hx
  have hw : 0 ≤ A i * Real.sqrt (flatWeight ρ a b cL cR x) * P i x :=
    mul_nonneg (mul_nonneg (hA i) (Real.sqrt_nonneg _)) (hP i x hx.1)
  calc
    _ ≤ C * V.growth i x ^ p * (A i * Real.sqrt (flatWeight ρ a b cL cR x) * P i x) :=
      hb i x (hdom i hx) m le_rfl
    _ ≤ C * (S i * edgeGrowth ρ a b x ^ q) ^ p *
        (A i * Real.sqrt (flatWeight ρ a b cL cR x) * P i x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (V.one_le_growth i (hdom i hx))) (hG i x hx) p)
        (zero_le_one.trans hC)) hw
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

end NativeBounds

/-! ## The moving radial profile in native coordinates -/

/-- Native points: slow coordinates together with the torus plane. -/
abbrev NativePoint := PhaseCalculus.Slow × Plane

/-- Native points with positive slow time. -/
noncomputable def nativeSlowDomain : Set NativePoint := {x | 0 < x.1.2.2}

/-- The normalized profile radius of a native point. -/
noncomputable def nativeRadius (h : ℝ) (x : NativePoint) : ℝ :=
  PrimaryTargetBounds.profileRadius h x.1

/-- The native slow domain is open. -/
theorem nativeSlowDomain_open : IsOpen nativeSlowDomain :=
  isOpen_lt continuous_const continuous_fst.snd.snd

/-- The native radius is `R` divided by the `q`-length. -/
theorem nativeRadius_eq_qLength (h : ℝ) (x : NativePoint) :
    nativeRadius h x = x.1.1 / VariableGaugeMean.qLength (2 * h) (x.1.2.2, x.1.2.1) := by
  unfold nativeRadius PrimaryTargetBounds.profileRadius
  rw [BaseChartJets.normalizedCoordinates_eq]
  rfl

/-- The native radius is smooth on the native slow domain. -/
theorem nativeRadius_smooth {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) :
    ContDiffOn ℝ ∞ (nativeRadius h) nativeSlowDomain := by
  intro x hx
  have hq := BaseChartJets.normalizedCoordinates_q_pos hh hh1 hx
  have hc := (BaseChartJets.normalizedCoordinates_smoothAt hh hh1 hx).comp x contDiffAt_fst
  exact (contDiffAt_fst.fst.div (hc.fst.sqrt hq.ne') (Real.sqrt_pos.mpr hq).ne').contDiffWithinAt

/-- Zero extension outside the nominal radial interval in native coordinates. -/
noncomputable def nativeExtension {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    (f : NativePoint → E) : NativePoint → E :=
  extension (nativeRadius F.data.h) (PrimaryTargetBounds.leftRadius W)
      (PrimaryTargetBounds.rightRadius W) f

omit [NormedSpace ℝ E] in
/-- The native extension agrees with `f` inside the nominal interval. -/
theorem nativeExtension_inside {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    (f : NativePoint → E) {x : NativePoint}
    (hx : nativeRadius F.data.h x ∈
      Ioo (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W)) :
    nativeExtension W f x = f x := extension_inside _ _ _ _ hx

omit [NormedSpace ℝ E] in
/-- The native extension vanishes outside the nominal interval. -/
theorem nativeExtension_outside {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    (f : NativePoint → E) {x : NativePoint}
    (hx : nativeRadius F.data.h x ∉ Ioo (PrimaryTargetBounds.leftRadius W)
      (PrimaryTargetBounds.rightRadius W)) :
    nativeExtension W f x = 0 := extension_outside _ _ _ _ hx

/-- Smooth zero extension of a native coefficient whose jets carry the moving flat
weight. No smoothness of the raw coefficient is assumed outside the open moving annulus. -/
theorem NativeJets.native_zero_extension {F : OutgoingProfile.Profile}
    (W : NominalProfile.Witness F)
    {ι : Type*} {V : JetDomain ι NativePoint} {A S : ι → ℝ}
    {P : ι → NativePoint → ℝ} {f : ι → NativePoint → E}
    (hf : NativeJets V (fun i x ↦ A i * Real.sqrt (PrimaryTargetBounds.movingWeight W x.1) * P i x)
      f)
    (hA : ∀ i, 0 ≤ A i) (hS : ∀ i, 1 ≤ S i)
    (hP : ∀ i, ContinuousOn (P i) nativeSlowDomain)
    (hP0 : ∀ i x, x ∈ nativeSlowDomain → 0 ≤ P i x)
    (hdom : ∀ i, windowDomain nativeSlowDomain (nativeRadius F.data.h)
      (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W) ⊆ V.carrier i)
    (q : ℕ) (hG : ∀ i x, x ∈ windowDomain nativeSlowDomain (nativeRadius F.data.h)
      (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W) →
      V.growth i x ≤ S i * edgeGrowth (nativeRadius F.data.h)
        (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W) x ^ q) :
    ∀ i, ContDiffOn ℝ ∞ (nativeExtension W (f i)) nativeSlowDomain := by
  intro i
  have hclass : NativeJets V (fun i x ↦ A i * Real.sqrt (flatWeight (nativeRadius F.data.h)
      (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W)
      (AnnularSlowBase.edgeExponent W / 4) 1 x) * P i x) f := hf
  have hρ := nativeRadius_smooth F.data.h_pos F.data.h_lt_half
  have ha := PrimaryTargetBounds.leftRadius_pos W
  have hab := PrimaryTargetBounds.radii_ordered W
  have hcL : 0 < AnnularSlowBase.edgeExponent W / 4 :=
    div_pos (AnnularSlowBase.edgeExponent_pos W) (by norm_num)
  exact extension_contDiffOn nativeSlowDomain_open hρ ha hab (half_pos hcL) (half_pos one_pos)
    ((hclass.smooth i).mono (hdom i))
    (boundaryControls_of_majorants nativeSlowDomain_open hρ (hP i) ha hab hcL one_pos
      (native_jet_majorant hclass hA hS hP0 hdom q hG i))

/-! ## Native regularity -/

/-- Regularity of the native extension: it is smooth on the native slow domain. -/
structure NativeRegularity {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    (f : NativePoint → E) : Prop where
  /-- The native wave extension is smooth on the native slow-coordinate domain. -/
  smooth : ContDiffOn ℝ ∞ (nativeExtension W f) nativeSlowDomain

/-! ## The constructed primary pulse and its envelope -/

/-- The pulse envelope is continuous on the native slow domain. -/
theorem pulseEnvelope_continuousOn {ι : Type*} {U : PhaseJetBounds.Domain ι PhaseCalculus.Slow}
    (F : Fin 2 → PrimaryPulseBounds.PhaseConstruction U)
    (χ : ι → NativePoint → PhaseCalculus.Slow × ℝ)
    (hχ : ∀ i, ContinuousOn (fun x ↦ (χ i x).2) nativeSlowDomain) (j : Fin 2) (i : ι) :
    ContinuousOn (pulseEnvelope F χ j i) nativeSlowDomain := by
  have hc : Continuous (PrimaryPulseBounds.referenceP ((F j).lam i) ((F j).u i) ((F j).L i)) :=
    continuous_iff_continuousAt.mpr
        (fun t ↦ (PrimaryPulseBounds.referenceP_hasDerivAt _ _ _ t).continuousAt)
  exact hc.comp_continuousOn (continuousOn_const.mul (hχ i))

end NavierStokes.WaveEdgeExtension
