/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Particular.Wave.Assembly
import NavierStokes.Waves.Gaussian.EnvelopeTransport
import NavierStokes.Waves.Physical.LabelSums

/-!
# Gluing native copies into lattice sums

Wave amplitudes are built on native rectangle copies and summed over the lattice
of the auxiliary torus. A copy sum over closed, locally finite support cells agrees
near each point with the single copy whose cell contains it, and vanishes near
points outside every cell, including all derivatives. The weighted bounds of the
classes of Definitions 6.4 and 6.5 are uniform in the band, the label, the rectangle
copy and the point, so native jet bounds on each copy pass to the copy sum. The
germ lemmas for the wave residual operators, and the Gaussian gain lemma, are the
local inputs for the whole-lift bounds.

## Main definitions

* `Cells`: closed, locally finite support cells with a unique cell at each point.
* `LocalJets`: native jet bounds on each copy at its cell.
* `copySum`: the locally finite sum of the copies.
* `nativeCells`: the support cells given by the native compact sets.

## Main results

* `copySum_germ`: near a point of a cell the copy sum is the copy of that cell.
* `copySum_uniformClass`: native jet bounds pass to the copy sum.
* `LocalJets.bilinear`: jet bounds under a bounded bilinear map.
-/

open NavierStokes.HarmonicCalculus (ComplexVector)

noncomputable section

namespace NavierStokes.PeriodizedWaveBounds

open Set Function Filter WeightedClasses
open scoped Topology ContDiff BigOperators

section LocalGluing

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*}

/-- Closed support cells, with a unique cell at a point.  Neither a finite
index set nor one cell covering the whole strip is required. -/
structure Cells (D : Type*) [TopologicalSpace D] (I : Type*) where
  /-- The cell of copy `i` at band `n`. -/
  carrier : ℕ → I → Set D
  /-- Every carrier cell is closed. -/
  closed : ∀ n i, IsClosed (carrier n i)
  /-- At each band the carrier cells form a locally finite family. -/
  locallyFinite : ∀ n, LocallyFinite (carrier n)
  /-- Two carrier cells at the same band can meet only if their indices agree. -/
  unique : ∀ n i j x, x ∈ carrier n i → x ∈ carrier n j → i = j

/-- Native estimates on the functions.  Smoothness is local at the
closed support cell; no continuation of the uncut function around the torus
is imposed.  The weight is evaluated at the global point. -/
structure LocalJets (s : StripData D) (w : ℕ → D → ℝ) (α : ℝ)
    (K : ℕ → I → Set D) (f : ℕ → I → D → E) : Prop where
  /-- Every local field is smooth at domain points in its carrier cell. -/
  smooth : ∀ n i x, x ∈ s.domain → x ∈ K n i → ContDiffAt ℝ ∞ (f n i) x
  /-- Each finite range of local jets has one common localized polynomial majorant. -/
  bounds : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ,
    ∀ n i x, x ∈ s.domain → x ∈ K n i → ∀ j : ℕ, j ≤ m →
      ‖iteratedFDeriv ℝ j (f n i) x‖ ≤ majorant s w α C p n x

/-- The locally finite copy sum `∑' i, f i x`. Local finiteness is proved from the support
cells; it is not encoded by replacing the sum with a selector. -/
noncomputable def copySum (f : I → D → E) (x : D) : E := ∑' i, f i x

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
/-- A function supported in a closed set vanishes near every point outside it. -/
theorem zero_germ_of_support {K : Set D} (hK : IsClosed K) {f : D → E}
    (hf : support f ⊆ K) {x : D} (hx : x ∉ K) : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
  by_contra hne
  exact hy (hf hne)

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
/-- Near a point of cell `i`, the copy sum agrees with copy `i`. -/
theorem copySum_germ (K : Cells D I) (n : ℕ) (f : I → D → E)
    (hs : ∀ i, support (f i) ⊆ K.carrier n i) {i : I} {x : D}
    (hx : x ∈ K.carrier n i) : copySum f =ᶠ[𝓝 x] f i := by
  classical
  have hn := (K.locallyFinite n).iInter_compl_mem_nhds (K.closed n) x
  filter_upwards [hn] with y hy
  apply tsum_eq_single i
  intro j hji
  have hxj : x ∉ K.carrier n j := fun hxj ↦ hji (K.unique n j i x hxj hx)
  by_contra hne
  exact (mem_iInter₂.mp hy j hxj) (hs j hne)

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
/-- Near a point outside every cell, the copy sum vanishes. -/
theorem copySum_zero_germ (K : Cells D I) (n : ℕ) (f : I → D → E)
    (hs : ∀ i, support (f i) ⊆ K.carrier n i) {x : D}
    (hx : ∀ i, x ∉ K.carrier n i) : copySum f =ᶠ[𝓝 x] fun _ ↦ 0 := by
  classical
  have hn := (K.locallyFinite n).iInter_compl_mem_nhds (K.closed n) x
  filter_upwards [hn] with y hy
  have hz : ∀ i, f i y = 0 := by
    intro i
    by_contra hne
    exact (mem_iInter₂.mp hy i (hx i)) (hs i hne)
  simp only [copySum, hz, tsum_zero]

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
/-- At every point, the copy sum either agrees locally with one copy or vanishes locally. -/
private theorem copySum_germ_cover (K : Cells D I) (n : ℕ) (f : I → D → E)
    (hs : ∀ i, support (f i) ⊆ K.carrier n i) (x : D) :
    (∃ i, x ∈ K.carrier n i ∧ copySum f =ᶠ[𝓝 x] f i) ∨
      copySum f =ᶠ[𝓝 x] fun _ ↦ 0 := by
  classical
  by_cases h : ∃ i, x ∈ K.carrier n i
  · obtain ⟨i, hi⟩ := h
    exact Or.inl ⟨i, hi, copySum_germ K n f hs hi⟩
  · exact Or.inr (copySum_zero_germ K n f hs (not_exists.mp h))

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
/-- Near every point, the copy sum is a finite sum. -/
theorem copySum_eventually_finite (K : Cells D I) (n : ℕ) (f : I → D → E)
    (hs : ∀ i, support (f i) ⊆ K.carrier n i) (x : D) :
    ∃ J : Finset I, copySum f =ᶠ[𝓝 x] fun y ↦ ∑ i ∈ J, f i y := by
  classical
  obtain ⟨U, hU, hfin⟩ := K.locallyFinite n x
  refine ⟨hfin.toFinset, ?_⟩
  filter_upwards [hU] with y hy
  apply tsum_eq_sum
  intro i hi
  by_contra hne
  apply hi
  exact hfin.mem_toFinset.mpr ⟨y, hs i hne, hy⟩

omit [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℝ E] in
/-- The copy sum is invariant under a map that permutes the copies. -/
theorem copySum_translate (f : I → D → E) (T : D → D) (e : I ≃ I)
    (h : ∀ i x, f (e i) (T x) = f i x) (x : D) :
    copySum f (T x) = copySum f x := by
  unfold copySum
  calc
    _ = ∑' i, f (e i) (T x) := (e.tsum_eq (fun i ↦ f i (T x))).symm
    _ = _ := tsum_congr (fun i ↦ h i x)

/-- The weighted majorant is monotone in its constant. -/
theorem majorant_mono_constant (s : StripData D) (w : ℕ → D → ℝ) (α : ℝ)
    {C B : ℝ} (hCB : C ≤ B) (p n : ℕ) (x : D) (hw : 0 ≤ w n x) :
    majorant s w α C p n x ≤ majorant s w α B p n x := by
  have hnonneg : 0 ≤ s.epsilon n ^ α * s.growth n x ^ p * w n x :=
    mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (s.epsilon_pos n) α).le
      (pow_nonneg (s.growth_nonneg n x) p)) hw
  simpa only [majorant, mul_assoc] using mul_le_mul_of_nonneg_right hCB hnonneg

end LocalGluing

section UniformLabels

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L I : Type*}

/-- Native bounds uniform also in an external spatial label.  The lattice
copy remains a separate index, so overlap among different labels is not
mistaken for disjointness of copies of one label. -/
structure UniformLocalJets (s : StripData D) (w : L → ℕ → D → ℝ) (α : ℝ)
    (K : L → ℕ → I → Set D) (f : L → ℕ → I → D → E) : Prop where
  /-- Every field in the extra family is smooth at domain points in its carrier cell. -/
  smooth : ∀ l n i x, x ∈ s.domain → x ∈ K l n i → ContDiffAt ℝ ∞ (f l n i) x
  /-- The localized jet majorant is uniform over the extra family index. -/
  bounds : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ,
    ∀ l n i x, x ∈ s.domain → x ∈ K l n i → ∀ j : ℕ, j ≤ m →
      ‖iteratedFDeriv ℝ j (f l n i) x‖ ≤ majorant s (w l) α C p n x

/-- Uniform native jets restrict to native jets for each label. -/
theorem UniformLocalJets.each {s : StripData D} {w : L → ℕ → D → ℝ} {α : ℝ}
    {K : L → ℕ → I → Set D} {f : L → ℕ → I → D → E}
    (hf : UniformLocalJets s w α K f) (l : L) : LocalJets s (w l) α (K l) (f l) := by
  refine ⟨hf.smooth l, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨C, hC, p, hb l⟩

/-- Uniform native jets hold vacuously when there are no labels. -/
theorem UniformLocalJets.of_isEmpty [IsEmpty L] {s : StripData D} {w : L → ℕ → D → ℝ} {α : ℝ}
    {K : L → ℕ → I → Set D} {f : L → ℕ → I → D → E} : UniformLocalJets s w α K f :=
  ⟨fun l ↦ isEmptyElim l, fun _ ↦ ⟨0, le_rfl, 0, fun l ↦ isEmptyElim l⟩⟩

/-- Uniform native jets and local agreement with one copy, or with zero, give the
uniform label class. Gluing uses equality on neighborhoods, not equality of values or
pointwise derivative limits. -/
theorem uniformClass_of_local_germs {s : StripData D} {w : L → ℕ → D → ℝ} {α : ℝ}
    {K : L → ℕ → I → Set D} {f : L → ℕ → I → D → E} {F : L → ℕ → D → E}
    (hw : ∀ l n x, x ∈ s.domain → 0 ≤ w l n x) (hj : UniformLocalJets s w α K f)
    (hcover : ∀ l n x, x ∈ s.domain →
      (∃ i, x ∈ K l n i ∧ F l n =ᶠ[𝓝 x] f l n i) ∨ F l n =ᶠ[𝓝 x] fun _ ↦ 0) :
    LabelSumBounds.UniformClass s w α F := by
  refine ⟨hw, fun l n ↦ s.isOpen_domain.contDiffOn_iff.mpr fun x hx ↦ ?_, fun m ↦ ?_⟩
  · rcases hcover l n x hx with ⟨i, hxi, hg⟩ | hg
    · exact (hj.smooth l n i x hx hxi).congr_of_eventuallyEq hg
    · exact contDiffAt_const.congr_of_eventuallyEq hg
  obtain ⟨C, hC, p, hb⟩ := hj.bounds m
  refine ⟨C, hC, p, ?_⟩
  intro l n x hx j hjm
  rcases hcover l n x hx with ⟨i, hi, hg⟩ | hg
  · rw [(hg.iteratedFDeriv ℝ j).self_of_nhds]
    exact hb l n i x hx hi j hjm
  · simp only [(hg.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply,
      norm_zero]
    exact majorant_nonneg s (w l) α hC p n x (hw l n x hx)

/-- Uniform native jets on each copy give the uniform label class for the copy sums. -/
theorem copySum_uniformClass {s : StripData D} {w : L → ℕ → D → ℝ} {α : ℝ}
    (K : L → Cells D I) {f : L → ℕ → I → D → E}
    (hw : ∀ l n x, x ∈ s.domain → 0 ≤ w l n x)
    (hs : ∀ l n i, support (f l n i) ⊆ (K l).carrier n i)
    (hj : UniformLocalJets s w α (fun l ↦ (K l).carrier) f) :
    LabelSumBounds.UniformClass s w α (fun l n ↦ copySum (f l n)) :=
  uniformClass_of_local_germs hw hj (fun l n x _ ↦ copySum_germ_cover (K l) n (f l n) (hs l n) x)

end UniformLabels

section NativeCells

open CommonCoverSolve TorusInverse TorusAverages

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of lifted points whose copy-`k` coordinates lie in `K`. -/
noncomputable def nativeCell (g : Geometry) (K : Set Plane) (k : Frequency) : Set (P × Plane) :=
  {z | g.coordinates k z.2 ∈ K}

omit [NormedSpace ℝ P] in
/-- A native cell of a closed set is closed. -/
theorem nativeCell_closed (g : Geometry) {K : Set Plane} (hK : IsClosed K) (k : Frequency) :
    IsClosed (nativeCell (P := P) g K k) :=
  hK.preimage ((g.coordinates_contDiff k).continuous.comp continuous_snd)

omit [NormedSpace ℝ P] in
/-- Compact native cells have a locally finite family of all lattice copies.
This applies to a rectangle as well as the closed cutoff support. -/
theorem nativeCell_locallyFinite (g : Geometry) {K : Set Plane} (hK : IsCompact K) :
    LocallyFinite (nativeCell (P := P) g K) := by
  classical
  let κ : Plane → ℝ := K.indicator (fun _ ↦ 1)
  have hκ : HasCompactSupport κ :=
    HasCompactSupport.intro' (K := K) hK hK.isClosed (fun z hz ↦ by simp [κ, hz])
  intro z
  obtain ⟨s, hs⟩ := g.finite_copy_cutoffs hκ (‖z.2‖ + 1)
  refine ⟨{y : P × Plane | ‖y.2‖ < ‖z.2‖ + 1},
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by simp), ?_⟩
  apply s.finite_toSet.subset
  intro k hk
  obtain ⟨y, hy, hnorm⟩ := hk
  by_contra hnot
  have hh := hs y.2 hnorm.le k hnot
  change g.coordinates k y.2 ∈ K at hy
  simp [κ, hy] at hh

/-- The native cells of compact sets whose images are injective in the quotient, as a family of
support cells. -/
noncomputable def nativeCells (g : ℕ → Geometry) (K : ℕ → Set Plane)
    (hK : ∀ n, IsCompact (K n))
    (hinj : ∀ n, InjOn quotientPoint ((fun z ↦ (g n).center + (g n).basis z) '' K n)) :
    Cells (P × Plane) Frequency where
  carrier n := nativeCell (g n) (K n)
  closed n := nativeCell_closed (g n) (hK n).isClosed
  locallyFinite n := nativeCell_locallyFinite (g n) (hK n)
  unique n _ _ _ hi hj := ParticularWaveAssembly.native_copy_unique (g n) (hinj n) hi hj

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A cutoff read in copy-`k` coordinates is supported in the native cell of copy `k`. -/
theorem native_cutoff_support (g : Geometry) {K : Set Plane} {κ : Plane → ℝ}
    (hκ : support κ ⊆ K) (k : Frequency) :
    support (fun z : P × Plane ↦ κ (g.coordinates k z.2)) ⊆ nativeCell g K k :=
  fun _ hx ↦ hκ hx

end NativeCells

section NativeJetOperations

variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {I : Type*}

namespace LocalJets

variable {s : StripData D} {w v : ℕ → D → ℝ} {α β : ℝ}
  {K : ℕ → I → Set D} {f g : ℕ → I → D → E}

/-- A class member gives native jets when used as the same field on every copy. -/
theorem of_memClass {f₀ : ℕ → D → E} (hf : MemClass s w α f₀) :
    LocalJets s w α K (fun n _ ↦ f₀ n) := by
  refine ⟨fun n _ x hx _ ↦ (hf.smooth n).contDiffAt (s.isOpen_domain.mem_nhds hx), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨C, hC, p, fun n _ x hx _ j hj ↦ hb n x hx j hj⟩

/-- Native jets are preserved by a continuous linear map. -/
theorem map (hf : LocalJets s w α K f) (L : E →L[ℝ] F) :
    LocalJets s w α K (fun n i x ↦ L (f n i x)) := by
  refine ⟨fun n i x hx hi ↦ L.contDiff.contDiffAt.comp x (hf.smooth n i x hx hi), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, p, fun n i x hx hi j hj ↦
    norm_iteratedFDeriv_map_le_majorant L
      ((hf.smooth n i x hx hi).of_le (Core.natCast_le_infty j)) (hb n i x hx hi j hj)⟩

/-- Native jets are closed under addition. -/
theorem add (hf : LocalJets s w α K f) (hg : LocalJets s w α K g)
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x) :
    LocalJets s w α K (fun n i x ↦ f n i x + g n i x) := by
  refine ⟨fun n i x hx hi ↦ (hf.smooth n i x hx hi).add (hg.smooth n i x hx hi), ?_⟩
  intro m
  obtain ⟨A, hA, p, ha⟩ := hf.bounds m
  obtain ⟨B, hB, q, hb⟩ := hg.bounds m
  exact ⟨A + B, add_nonneg hA hB, p + q, fun n i x hx hi j hj ↦
    norm_iteratedFDeriv_add_le_majorant ((hf.smooth n i x hx hi).of_le (Core.natCast_le_infty j))
      ((hg.smooth n i x hx hi).of_le (Core.natCast_le_infty j)) hA hB (hw n x hx)
      (ha n i x hx hi j hj) (hb n i x hx hi j hj)⟩

/-- A bounded bilinear map of native jets has native jets with the product weight and summed
exponent. -/
theorem bilinear {u : ℕ → I → D → F} (hf : LocalJets s w α K f)
    (hu : LocalJets s v β K u) (L : E →L[ℝ] F →L[ℝ] G) :
    LocalJets s (fun n x ↦ w n x * v n x) (α + β) K
      (fun n i x ↦ L (f n i x) (u n i x)) := by
  refine ⟨fun n i x hx hi ↦ (L.contDiff.contDiffAt.comp x (hf.smooth n i x hx hi)).clm_apply
    (hu.smooth n i x hx hi), ?_⟩
  intro m
  obtain ⟨A, hA, p, ha⟩ := hf.bounds m
  obtain ⟨B, hB, q, hb⟩ := hu.bounds m
  exact ⟨‖L‖ * (2 : ℝ) ^ m * A * B, by positivity, p + q, fun n i x hx hi j hj ↦
    norm_iteratedFDeriv_bilinear_le_majorant L (hf.smooth n i x hx hi) (hu.smooth n i x hx hi)
      (Core.natCast_le_infty j) hj (fun k hk ↦ ha n i x hx hi k hk)
      (fun k hk ↦ hb n i x hx hi k hk)⟩

/-- Multiplying native jets by unweighted native jets of order zero preserves them. -/
theorem smul {r : ℕ → I → D → ℝ} (hr : LocalJets s (fun _ _ ↦ 1) 0 K r)
    (hf : LocalJets s w α K f) :
    LocalJets s w α K (fun n i x ↦ r n i x • f n i x) := by
  have h := hr.bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ)
  simp only [one_mul, zero_add] at h
  exact h

end LocalJets

end NativeJetOperations

section DifferentialGerms

open HarmonicCalculus LinearWaveResidual
open CurlClassBounds
open ParticularWaveAssembly

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The principal wave residual depends only on the germs of the amplitude and pressure. -/
theorem principal_germ {a b : D → ComplexVector} {p q : D → ℂ} {x : D}
    (ha : a =ᶠ[𝓝 x] b) (hp : p =ᶠ[𝓝 x] q)
    (ε K : ℝ) (R F G Φ : D → ℝ) (Vr Vθ Vz Vf : D → D) :
    LinearWaveResidual.principal ε K R F G Vr Vθ Vz Vf Φ a p =ᶠ[𝓝 x]
      LinearWaveResidual.principal ε K R F G Vr Vθ Vz Vf Φ b q := by
  have ht (i : Fin 3) := along_germ (ha.fun_comp (fun v ↦ v i)) Vf
  filter_upwards [ha, hp, Filter.eventually_all.mpr ht] with y hay hpy hty
  dsimp only [Function.comp_def] at hty
  funext i
  simp only [LinearWaveResidual.principal, shear, hty, hay, hpy]

/-- The remainder wave residual depends only on the germs of the amplitude and pressure. -/
theorem remainder_germ {a b : D → ComplexVector} {p q : D → ℂ} {x : D}
    (ha : a =ᶠ[𝓝 x] b) (hp : p =ᶠ[𝓝 x] q)
    (ε K : ℝ) (R B F G Φ : D → ℝ) (Vr Vθ Vz Vf Vs : D → D) :
    LinearWaveResidual.remainder ε K R B F G Vr Vθ Vz Vf Vs Φ a p =ᶠ[𝓝 x]
      LinearWaveResidual.remainder ε K R B F G Vr Vθ Vz Vf Vs Φ b q := by
  have hr (i : Fin 3) := along_germ (ha.fun_comp (fun v ↦ v i)) Vr
  have hz (i : Fin 3) := along_germ (ha.fun_comp (fun v ↦ v i)) Vz
  have hs (i : Fin 3) := along_germ (ha.fun_comp (fun v ↦ v i)) Vs
  have hrr (i : Fin 3) := along_germ (hr i) Vr
  have hzz (i : Fin 3) := along_germ (hz i) Vz
  filter_upwards [ha, Filter.eventually_all.mpr hr, Filter.eventually_all.mpr hz,
    Filter.eventually_all.mpr hs, Filter.eventually_all.mpr hrr, Filter.eventually_all.mpr hzz,
    along_germ hp Vr, along_germ hp Vz] with y hay hry hzy hsy hrry hzzy hpr hpz
  dsimp only [Function.comp_def] at hry hzy hsy hrry hzzy
  funext i
  simp only [LinearWaveResidual.remainder, slowTransport, baseDerivativeRemainder,
    strippedPressureGradient, viscousRemainder, hry, hzy, hsy, hrry, hzzy, hpr, hpz, hay]

/-- The curl remainder depends only on the germ of the amplitude. -/
theorem curlCorrection_germ {a b : D → ComplexVector} {x : D}
    (ha : a =ᶠ[𝓝 x] b) (K : ℝ) (R Φ : D → ℝ) (Vr Vθ Vz : D → D) :
    curlRemainder K R Vr Vθ Vz (coefficient R Vr Vθ Vz Φ a) =ᶠ[𝓝 x]
      curlRemainder K R Vr Vθ Vz (coefficient R Vr Vθ Vz Φ b) := by
  have hc : coefficient R Vr Vθ Vz Φ a =ᶠ[𝓝 x] coefficient R Vr Vθ Vz Φ b := by
    filter_upwards [ha] with y hy
    simp only [coefficient, hy]
  filter_upwards [curl_germ hc R Vr Vθ Vz] with y hy
  simp only [curlRemainder, hy]

/-- The vector potential depends only on the germ of the amplitude. -/
theorem potential_germ {a b : D → ComplexVector} {x : D}
    (ha : a =ᶠ[𝓝 x] b) (K : ℝ) (R Φ : D → ℝ) (Vr Vθ Vz : D → D) :
    vectorPotential K R Vr Vθ Vz Φ a =ᶠ[𝓝 x] vectorPotential K R Vr Vθ Vz Φ b := by
  filter_upwards [ha] with y hy
  ext i
  simp only [vectorPotential, HarmonicCalculus.vectorMode, HarmonicCalculus.mode, coefficient, hy]

/-- The cylindrical divergence depends only on the germ of the field. -/
theorem divergence_germ {a b : D → ComplexVector} {x : D}
    (ha : a =ᶠ[𝓝 x] b) (R : D → ℝ) (Vr Vθ Vz : D → D) :
    cylindricalDivergence R Vr Vθ Vz a =ᶠ[𝓝 x] cylindricalDivergence R Vr Vθ Vz b := by
  filter_upwards [ha, along_germ (ha.fun_comp (fun v ↦ v 0)) Vr,
    along_germ (ha.fun_comp (fun v ↦ v 1)) Vθ,
    along_germ (ha.fun_comp (fun v ↦ v 2)) Vz] with y hy hr hθ hz
  dsimp only [Function.comp_def] at hr hθ hz
  simp only [cylindricalDivergence, hr, hθ, hz, hy]

/-- The normal coefficient of the zero vector is zero. -/
@[simp] theorem normalCoefficient_zero (N : RealVector) : normalCoefficient N 0 = 0 := by
  simp [normalCoefficient, normalCross]

/-- The potential coefficient of the zero amplitude is zero. -/
@[simp] theorem coefficient_zero (R Φ : D → ℝ) (Vr Vθ Vz : D → D) :
    coefficient R Vr Vθ Vz Φ (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x
  simp only [coefficient, normalCoefficient_zero]

/-- The cylindrical curl of the zero field is zero. -/
@[simp] theorem cylindricalCurl_zero (R : D → ℝ) (Vr Vθ Vz : D → D) :
    cylindricalCurl R Vr Vθ Vz (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x i
  fin_cases i <;> simp [cylindricalCurl, along]

/-- The curl remainder of the zero field is zero. -/
@[simp] theorem curlRemainder_zero (K : ℝ) (R : D → ℝ) (Vr Vθ Vz : D → D) :
    curlRemainder K R Vr Vθ Vz (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x
  simp only [curlRemainder, cylindricalCurl_zero, smul_zero]

/-- The realized coefficient of the zero amplitude is zero. -/
@[simp] theorem realizedCoefficient_zero (K : ℝ) (R Φ : D → ℝ) (Vr Vθ Vz : D → D) :
    realizedCoefficient K R Vr Vθ Vz Φ (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x
  simp only [realizedCoefficient, coefficient_zero, curlRemainder_zero, add_zero]

/-- The vector potential of the zero amplitude is zero. -/
@[simp] theorem vectorPotential_zero (K : ℝ) (R Φ : D → ℝ) (Vr Vθ Vz : D → D) :
    vectorPotential K R Vr Vθ Vz Φ (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x i
  simp [vectorPotential, coefficient_zero, vectorMode, mode]

/-- The principal residual of zero amplitude and pressure is zero. -/
@[simp] theorem principal_zero (ε K : ℝ) (R F G Φ : D → ℝ) (Vr Vθ Vz Vf : D → D) :
    LinearWaveResidual.principal ε K R F G Vr Vθ Vz Vf Φ
      (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x i
  fin_cases i <;> simp [LinearWaveResidual.principal, shear, along]

/-- The derivative of the zero scalar along any field is zero. -/
@[simp] theorem along_zero (V : D → D) :
    along V (fun _ : D ↦ (0 : ℂ)) = fun _ ↦ 0 := by
  funext x
  simp [along]

/-- The remainder residual of zero amplitude and pressure is zero. -/
@[simp] theorem remainder_zero (ε K : ℝ) (R B F G Φ : D → ℝ) (Vr Vθ Vz Vf Vs : D → D) :
    LinearWaveResidual.remainder ε K R B F G Vr Vθ Vz Vf Vs Φ
      (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x i
  fin_cases i <;> simp [LinearWaveResidual.remainder, slowTransport, baseDerivativeRemainder,
    strippedPressureGradient, viscousRemainder, angularGenerator, along_zero, along]

/-- The linear residual of zero amplitude and pressure is zero. -/
@[simp] theorem linearResidual_zero (ε : ℝ) (R : D → ℝ) (Vr Vθ Vz Vt : D → D)
    (B : D → ComplexVector) :
    linearResidual ε R Vr Vθ Vz Vt B (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x i
  fin_cases i <;> simp [linearResidual, transport, LinearWaveResidual.gradient,
    cylindricalVectorLaplacian,
    cylindricalLaplacian, angularGenerator, along_zero, along]

/-- The cylindrical divergence of the zero field is zero. -/
@[simp] theorem cylindricalDivergence_zero (R : D → ℝ) (Vr Vθ Vz : D → D) :
    cylindricalDivergence R Vr Vθ Vz (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x
  simp [cylindricalDivergence, along]

end DifferentialGerms

end NavierStokes.PeriodizedWaveBounds
