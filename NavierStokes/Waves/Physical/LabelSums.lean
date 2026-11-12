/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Physical.Sum
import NavierStokes.Waves.Bounds.Covariance
import NavierStokes.Waves.Primary.Bounds.PulseBounds

/-!
# Uniform weighted bounds for label sums

The coefficient classes of Section 6.4 (Definitions 6.4 and 6.5) are used for whole families of
labels, so here `UniformClass` fixes the constants and polynomial degrees of every finite jet
before the label is chosen. The class is closed under the operations of Proposition 6.6: sums,
continuous linear maps and bilinear products, with a pointwise Leibniz bound. For sums over the
active labels of a band, each point lies in the closed windows of at most `2250` labels (the
coloring of Lemma 6.1), so a finite label sum stays in the class with its constant multiplied
by `2250`, not by the number of labels. Disjoint auxiliary supports make cross-label products
vanish (Proposition 6.6), so the covariance of a label sum is the sum of the label covariances,
as in the proof of Proposition 7.5.

The last sections apply this to the signed covariance remainder used by the correction step and
to the covariance increment of a curl correction.

## Main definitions

* `UniformClass`, `UniformMeanClass`, `UniformWaveClass`: label families in the weighted
  classes with label-independent constants.
* `closedWindow`: the closed window of a label.
* `fieldSum`: the sum of oscillations over the active labels of each band.
* `SupportedOscillations`: oscillations vanishing outside the windows of their labels.
* `signedRemainder`: the signed covariance remainder of the correction step.

## Main results

* `UniformClass.bilinear`: bilinear products of uniform families, the first product of (6.30).
* `finite_sum_jet_bound`, `window_sum_memClass`: a finite label sum stays in the class with
  constant multiplied by `2250`.
* `supported_covariance_fieldSum_eq`: the covariance of a label sum of supported oscillations
  is the sum of the diagonal covariances.
* `SignedFamily.remainder_sum_mem`: the signed remainder lies in the target class.
* `harmonic_covariance_increment_sum_mem`: the covariance increment of a curl correction lies in
  the class of exponent `α + β`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.4: Definitions 6.4 and 6.5 and Proposition 6.6, and the vanishing of cross-label
  products in the proof of Proposition 7.5.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology BigOperators

namespace NavierStokes.LabelSumBounds

open HarmonicWaveInteraction (addBlock)

open WeightedClasses

variable {ι κ E F G : Type*} {D : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

section Classes

variable [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- A family `f_l` of coefficients over labels `l` lies in the weighted class of exponent `α` with
one choice, for each jet order `m`, of the constant `C` and the polynomial degree `p`, valid for
every label and band. The weight `w_l` may depend on the label. -/
structure UniformClass (s : StripData D) (w : ι → ℕ → D → ℝ) (α : ℝ)
    (f : ι → ℕ → D → E) : Prop where
  /-- The weights are nonnegative on the domain. -/
  weight_nonneg : ∀ l n x, x ∈ s.domain → 0 ≤ w l n x
  /-- Every member is smooth on the domain. -/
  smooth : ∀ l n, ContDiffOn ℝ ∞ (f l n) s.domain
  /-- For each jet order `m`, one constant `C` and degree `p` bound all jets up to order `m` of
  every member by the majorant. -/
  bounds : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ,
    ∀ l n x, x ∈ s.domain → ∀ j : ℕ, j ≤ m →
      ‖iteratedFDeriv ℝ j (f l n) x‖ ≤ majorant s (w l) α C p n x

/-- The uniform mean class: weight `ζ`, as in (6.24). -/
noncomputable abbrev UniformMeanClass (s : StripData D) (α : ℝ)
    (f : ι → ℕ → D → E) : Prop :=
  UniformClass s (fun _ _ x ↦ s.zeta x) α f

/-- The uniform wave class: weight `P_l ζ`, with a label-dependent pulse envelope `P_l`. -/
noncomputable abbrev UniformWaveClass (s : StripData D) (P : ι → ℕ → D → ℝ) (α : ℝ)
    (f : ι → ℕ → D → E) : Prop :=
  UniformClass s (fun l n x ↦ Real.sqrt (s.zeta x) * P l n x) α f

namespace UniformClass

variable {s : StripData D} {w v : ι → ℕ → D → ℝ} {α β : ℝ}
variable {f g : ι → ℕ → D → E}

/-- Each member of a uniform family lies in the class. -/
theorem each (hf : UniformClass s w α f) (l : ι) : MemClass s (w l) α (f l) := by
  refine ⟨hf.weight_nonneg l, hf.smooth l, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨C, hC, p, hb l⟩

/-- Reindexing labels keeps a uniform family. -/
theorem reindex (hf : UniformClass s w α f) (a : κ → ι) :
    UniformClass s (fun l ↦ w (a l)) α (fun l ↦ f (a l)) := by
  refine ⟨fun l ↦ hf.weight_nonneg (a l), fun l ↦ hf.smooth (a l), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨C, hC, p, fun l ↦ hb (a l)⟩

/-- The zero family is uniform. -/
theorem zero (hw : ∀ l n x, x ∈ s.domain → 0 ≤ w l n x) :
    UniformClass s w α (fun _ _ _ ↦ (0 : E)) := by
  refine ⟨hw, fun _ _ ↦ contDiffOn_const, ?_⟩
  intro m
  refine ⟨0, le_rfl, 0, ?_⟩
  intro l n x _ j _
  simp [majorant]

/-- Uniform families are stable under equality on the domain. -/
theorem congr (hf : UniformClass s w α f) (hfg : ∀ l n, EqOn (f l n) (g l n) s.domain) :
    UniformClass s w α g := by
  refine ⟨hf.weight_nonneg, fun l n ↦ (hf.smooth l n).congr
    (fun x hx ↦ (hfg l n hx).symm), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨C, hC, p, ?_⟩
  intro l n x hx j hj
  have he : f l n =ᶠ[𝓝 x] g l n :=
    eventually_of_mem (s.isOpen_domain.mem_nhds hx) (hfg l n)
  rw [← (he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hb l n x hx j hj

/-- A uniform family for a smaller weight is uniform for a larger one. -/
theorem mono_weight (hf : UniformClass s w α f)
    (hv : ∀ l n x, x ∈ s.domain → 0 ≤ v l n x)
    (hwv : ∀ l n x, x ∈ s.domain → w l n x ≤ v l n x) : UniformClass s v α f := by
  refine ⟨hv, hf.smooth, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨C, hC, p, ?_⟩
  intro l n x hx j hj
  apply (hb l n x hx j hj).trans
  exact mul_le_mul_of_nonneg_left (hwv l n x hx)
    (mul_nonneg (mul_nonneg hC (Real.rpow_pos_of_pos (s.epsilon_pos n) α).le)
      (pow_nonneg (s.growth_nonneg n x) p))

/-- Lowering the exponent keeps a uniform family. -/
theorem mono_exponent (hf : UniformClass s w α f) (hβα : β ≤ α) :
    UniformClass s w β f := by
  refine ⟨hf.weight_nonneg, hf.smooth, fun m ↦ ?_⟩
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨C, hC, p, fun l n x hx j hj ↦
    (hb l n x hx j hj).trans (majorant_anti_exponent hC hβα p n (hf.weight_nonneg l n x hx))⟩

/-- Sums of uniform families are uniform. -/
theorem add (hf : UniformClass s w α f) (hg : UniformClass s w α g) :
    UniformClass s w α (fun l n x ↦ f l n x + g l n x) := by
  refine ⟨hf.weight_nonneg, fun l n ↦ (hf.smooth l n).add (hg.smooth l n), ?_⟩
  intro m
  obtain ⟨A, hA, p, ha⟩ := hf.bounds m
  obtain ⟨B, hB, q, hb⟩ := hg.bounds m
  exact ⟨A + B, add_nonneg hA hB, p + q, fun l n x hx j hj ↦
    norm_iteratedFDeriv_add_le_majorant ((hf.each l).contDiffAt n hx j)
      ((hg.each l).contDiffAt n hx j) hA hB (hf.weight_nonneg l n x hx) (ha l n x hx j hj)
      (hb l n x hx j hj)⟩

/-- A continuous linear map applied to a uniform family gives a uniform family. -/
theorem map (hf : UniformClass s w α f) (L : E →L[ℝ] F) :
    UniformClass s w α (fun l n x ↦ L (f l n x)) := by
  refine ⟨hf.weight_nonneg, fun l n ↦ (hf.smooth l n).continuousLinearMap_comp L, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, p, fun l n x hx j hj ↦
    norm_iteratedFDeriv_map_le_majorant L ((hf.each l).contDiffAt n hx j) (hb l n x hx j hj)⟩

/-- Negation keeps a uniform family. -/
theorem neg (hf : UniformClass s w α f) :
    UniformClass s w α (fun l n x ↦ -f l n x) := by
  simpa only [_root_.neg_apply, ContinuousLinearMap.id_apply] using
    hf.map (-(ContinuousLinearMap.id ℝ E))

/-- Differences of uniform families are uniform. -/
theorem sub (hf : UniformClass s w α f) (hg : UniformClass s w α g) :
    UniformClass s w α (fun l n x ↦ f l n x - g l n x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A finite sum over a fixed index set of uniform families is uniform. -/
theorem sum (F : Finset κ) (f : κ → ι → ℕ → D → E)
    (hw : ∀ l n x, x ∈ s.domain → 0 ≤ w l n x)
    (hf : ∀ k ∈ F, UniformClass s w α (f k)) :
    UniformClass s w α (fun l n x ↦ ∑ k ∈ F, f k l n x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
    (zero hw : UniformClass s w α (fun _ _ _ ↦ (0 : E)))
  | @insert a F ha ih =>
      simpa only [Finset.sum_insert ha] using
        (hf a (Finset.mem_insert_self _ _)).add
          (ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)))

end UniformClass

namespace UniformClass

variable {s : StripData D} {w v : ι → ℕ → D → ℝ} {α β : ℝ}
variable {f : ι → ℕ → D → E} {g : ι → ℕ → D → F}

/-- A continuous bilinear map of two uniform families lies in the class of the sum of the exponents
with the product weight, the first product of (6.30). -/
theorem bilinear (hf : UniformClass s w α f) (hg : UniformClass s v β g)
    (L : E →L[ℝ] F →L[ℝ] G) :
    UniformClass s (fun l n x ↦ w l n x * v l n x) (α + β)
      (fun l n x ↦ L (f l n x) (g l n x)) := by
  refine ⟨fun l n x hx ↦ mul_nonneg (hf.weight_nonneg l n x hx) (hg.weight_nonneg l n x hx),
    fun l n ↦ (L.contDiff.comp_contDiffOn (hf.smooth l n)).clm_apply (hg.smooth l n), ?_⟩
  intro m
  obtain ⟨A, hA, p, ha⟩ := hf.bounds m
  obtain ⟨B, hB, q, hb⟩ := hg.bounds m
  exact ⟨‖L‖ * 2 ^ m * A * B, by positivity, p + q, fun l n x hx j hj ↦
    norm_iteratedFDeriv_bilinear_le_majorant L ((hf.each l).contDiffAt n hx j)
      ((hg.each l).contDiffAt n hx j) le_rfl hj (ha l n x hx) (hb l n x hx)⟩

end UniformClass

/-! ## Closed, enlarged label windows -/

/-- Points `(log₂ q⁻¹, x)` of the dyadic coordinate and the slow chart. -/
abbrev WindowPoint := ℝ × SlotColoring.Position

/-- The closed window of a label: the bands within two of its band times its two-mesh box in the
slow chart. -/
noncomputable def closedWindow (d : ℝ) (l : SlotColoring.Label) : Set WindowPoint :=
  Icc ((l.1 : ℝ) - 2) ((l.1 : ℝ) + 2) ×ˢ SlotColoring.physicalBox d l

/-- Distinct labels of positive band whose closed windows share a point are adjacent in the coloring
graph. -/
theorem closedWindow_adjacency {d : ℝ} {l k : SlotColoring.Label} {x : WindowPoint}
    (hl : 1 ≤ l.1) (hk : 1 ≤ k.1) (hne : l ≠ k)
    (hxl : x ∈ closedWindow d l) (hxk : x ∈ closedWindow d k) : SlotColoring.Adj d l k := by
  have hlk : l.1 ≤ k.1 + 4 := by
    have h : (l.1 : ℝ) ≤ (k.1 : ℝ) + 4 := by linarith [hxl.1.1, hxk.1.2]
    exact_mod_cast h
  have hkl : k.1 ≤ l.1 + 4 := by
    have h : (k.1 : ℝ) ≤ (l.1 : ℝ) + 4 := by linarith [hxk.1.1, hxl.1.2]
    exact_mod_cast h
  exact ⟨hl, hk, hne, hlk, hkl, x.2, hxl.2, hxk.2⟩

/-- The supports of the dyadic and slow masks of a label lie in its closed window. -/
theorem labelRegion_subset_closedWindow {d : ℝ} {l : SlotColoring.Label} {x : WindowPoint}
    (hl : 1 ≤ l.1) (hx : x ∈ PhysicalWaveSum.labelRegion d l) (hq : 0 < x.1) :
    (SquaredPartition.logCoordinate x.1, x.2) ∈ closedWindow d l := by
  have ht := PhysicalWaveSum.logCoordinate_in_band hq
    (PhysicalWaveSum.labelRegion_band hx).1 (PhysicalWaveSum.labelRegion_band hx).2
  refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  exact SquaredPartition.physicalSlowMask_tsupport_subset_physicalBox d hl _ _ hx.2

/-- The jets of a finite label sum at `x` are bounded by `2250` times the largest jet bound among
the labels whose windows contain the image of `x`, however many labels the family has. -/
theorem finite_sum_jet_bound {U : Set D} (hU : IsOpen U) {x : D} (hx : x ∈ U)
    (F : Finset ι) (label : ι → SlotColoring.Label)
    (hinj : Set.InjOn label (F : Set ι)) (hlevel : ∀ l ∈ F, 1 ≤ (label l).1)
    (d : ℝ) (χ : D → WindowPoint) (hχ : ContinuousAt χ x)
    (f : ι → D → E) (m : ℕ) (hf : ∀ l ∈ F, ContDiffAt ℝ m (f l) x)
    (hs : ∀ l ∈ F, ∀ y ∈ U, f l y ≠ 0 → χ y ∈ closedWindow d (label l))
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ l ∈ F, χ x ∈ closedWindow d (label l) → ‖iteratedFDeriv ℝ m (f l) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun y ↦ ∑ l ∈ F, f l y) x‖ ≤ 2250 * B := by
  classical
  let A := F.filter (fun l ↦ χ x ∈ closedWindow d (label l))
  have hAF : A ⊆ F := Finset.filter_subset _ _
  -- the coloring of Lemma 6.1 separates any two labels of `A`
  have hcard : A.card ≤ 2250 := by
    rw [← Finset.card_image_of_injOn (hinj.mono hAF)]
    refine (Finset.card_le_card_of_injOn (t := Finset.univ) SlotColoring.colorData
      (fun _ _ ↦ Finset.mem_univ _) ?_).trans_eq SlotColoring.palette_card
    rintro _ hl _ hk hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hk
    exact by_contra fun hne ↦ SlotColoring.colorData_proper d (closedWindow_adjacency
      (hlevel a (hAF ha)) (hlevel b (hAF hb')) hne (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb').2) hc
  have he : (∑ l ∈ A, iteratedFDeriv ℝ m (f l) x) =
      ∑ l ∈ F, iteratedFDeriv ℝ m (f l) x := by
    apply Finset.sum_subset hAF
    intro l hl hn
    refine PhysicalWaveSum.jet_zero_off_tsupport _ m fun ht ↦ hn (Finset.mem_filter.mpr ⟨hl, ?_⟩)
    exact PhysicalWaveSum.closed_property_on_tsupport hU hx hχ (isClosed_Icc.prod <| by
      simp only [SlotColoring.physicalBox, ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_le (by fun_prop) continuous_const)
      (hs l hl) ht
  rw [iteratedFDeriv_fun_sum_apply (u := F) hf, ← he]
  calc
    _ ≤ ∑ l ∈ A, ‖iteratedFDeriv ℝ m (f l) x‖ := norm_sum_le _ _
    _ ≤ ∑ _l ∈ A, B := Finset.sum_le_sum fun l hl ↦
      hb l (hAF hl) (Finset.mem_filter.mp hl).2
    _ = (A.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2250 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

/-- A band-dependent finite label sum of a uniform family lies in the class with the same exponent
and polynomial degree; the constant is multiplied by `2250`. -/
private theorem window_sum_memClass {s : StripData D} {w : ℕ → D → ℝ} {α : ℝ}
    (labels : ℕ → Finset ι) (label : ℕ → ι → SlotColoring.Label)
    (hinj : ∀ n, Set.InjOn (label n) (labels n : Set ι))
    (hlevel : ∀ n l, l ∈ labels n → 1 ≤ (label n l).1)
    (d : ℝ) (χ : ℕ → D → WindowPoint) (hχ : ∀ n, ContinuousOn (χ n) s.domain)
    {f : ι → ℕ → D → E} (hf : UniformClass s (fun _ ↦ w) α f)
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    (hs : ∀ n l, l ∈ labels n → ∀ x ∈ s.domain,
      f l n x ≠ 0 → χ n x ∈ closedWindow d (label n l)) :
    MemClass s w α (fun n x ↦ ∑ l ∈ labels n, f l n x) := by
  refine ⟨hw, fun n ↦ ContDiffOn.sum (fun l _ ↦ hf.smooth l n), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨2250 * C, by positivity, p, ?_⟩
  intro n x hx j hj
  have hbound := finite_sum_jet_bound s.isOpen_domain hx (labels n) (label n)
    (hinj n) (hlevel n) d (χ n) ((hχ n).continuousAt (s.isOpen_domain.mem_nhds hx))
    (fun l ↦ f l n) j (fun l _ ↦ (hf.each l).contDiffAt n hx j)
    (fun l hl ↦ hs n l hl) (majorant_nonneg s w α hC p n x (hw n x hx))
    (fun l _ _ ↦ hb l n x hx j hj)
  exact hbound.trans_eq (by unfold majorant; ring)

/-! ## Uniform estimates for the angular covariance -/

open HarmonicFields CorrectionState

/-- Real projection keeps a uniform family. -/
theorem uniform_realCoefficients {s : StripData D} {P : ι → ℕ → D → ℝ} {α : ℝ}
    (a : ι → ℕ → Coefficients D)
    (ha : ∀ j, UniformWaveClass s P α (fun l n x ↦ a l n j x)) (j : ℤ) :
    UniformWaveClass s P α (fun l n x ↦ HarmonicResidual.realCoefficients (a l n) j x) := by
  have h := ((ha j).add ((ha (-j)).map (Complex.conjCLE : ℂ →L[ℝ] ℂ))).map
    (ContinuousLinearMap.mul ℝ ℂ (2 : ℂ)⁻¹)
  simp only [HarmonicResidual.realCoefficients_apply,
    ContinuousLinearMap.mul_apply'] at h ⊢
  exact h

/-- The covariance of two band-limited uniform block families with a common carrier lies in the
product class. The angular mean pairs the harmonics `j` and `-j` of the real projections
(Proposition 6.6) before any slow derivative is taken, so no phase derivative or carrier frequency
enters. -/
private theorem uniform_mixedBlockCovariance {s : StripData D} {P : ι → ℕ → D → ℝ} {α β : ℝ}
    (a b : ι → HarmonicBlock D) (N : ℕ) (hband : ∀ l, (a l).BandLimited N)
    (hfreq : ∀ l, (b l).frequency = (a l).frequency)
    (hphase : ∀ l, (b l).phase = (a l).phase)
    (hangular : ∀ l, (b l).angularFrequency = (a l).angularFrequency)
    (ha : ∀ i j, UniformWaveClass s P α (fun l n x ↦ (a l).velocity n i j x))
    (hb : ∀ i j, UniformWaveClass s P β (fun l n x ↦ (b l).velocity n i j x))
    (hP0 : ∀ l n x, x ∈ s.domain → 0 ≤ P l n x)
    (hP1 : ∀ l n x, x ∈ s.domain → P l n x ≤ 1)
    (hkp : ∀ l n, (a l).angularFrequency n ≠ 0) (i j : Fin 3) :
    UniformMeanClass s (α + β)
      (fun l ↦ bilinearCovariance (a l).oscillation (b l).oscillation i j) := by
  open HarmonicResidual in
  let F := Finset.Icc (-(N : ℤ)) N
  have hsum : UniformMeanClass s (α + β) (fun l n x ↦ ∑ k ∈ F,
      realCoefficients ((a l).velocity n i) k x * realCoefficients ((b l).velocity n j) (-k) x) :=
    UniformClass.sum F _ (fun _ _ x hx ↦ s.zeta_nonneg x hx) fun k _ ↦
      ((uniform_realCoefficients _ (ha i) k).bilinear (uniform_realCoefficients _ (hb j) (-k))
        (ContinuousLinearMap.mul ℝ ℂ)).mono_weight (fun _ _ x hx ↦ s.zeta_nonneg x hx)
        fun l n x hx ↦ by
          rw [mul_mul_mul_comm, Real.mul_self_sqrt (s.zeta_nonneg x hx)]
          exact mul_le_of_le_one_right (s.zeta_nonneg x hx)
            (by nlinarith [hP0 l n x hx, hP1 l n x hx])
  refine (hsum.map Complex.reCLM).congr fun l n x _ ↦ ?_
  have hF : (realCoefficients ((a l).velocity n i)).support ⊆ F := fun k hk ↦ by
    have := band_realCoefficients ((hband l).1 n i) k hk
    simp only [F, Finset.mem_Icc]
    omega
  have hc := HarmonicCovariance.realAngularProduct_eq ((a l).velocity n i) ((b l).velocity n j)
    ((a l).frequency n) ((a l).phase n) (hkp l n) x
  rw [HarmonicFields.angularMean_product _ _ _ _ (hkp l n) x, Finset.sum_subset hF fun k _ hk ↦ by
    simp only [Finsupp.notMem_support_iff.mp hk, Pi.zero_apply, zero_mul]] at hc
  simp only [bilinearCovariance, HarmonicBlock.oscillation, hfreq, hphase, hangular]
  exact hc.symm

end Classes

/-! ## Finite label sums and diagonal covariance from disjoint supports -/

open HarmonicFields CorrectionState

/-- The sum of oscillations over the active labels of each band. -/
noncomputable def fieldSum (labels : ℕ → Finset ι) (u : ι → Oscillation D) : Oscillation D :=
  fun n p i ↦ ∑ l ∈ labels n, u l n p i

/-- Continuity of an oscillation in the angle, needed for angular averages. -/
noncomputable def AngularContinuous (u : Oscillation D) : Prop :=
  ∀ n x i, Continuous (fun θ : ℝ ↦ u n (x, θ) i)

/-- The oscillation of a harmonic block is continuous in the angle. -/
theorem block_angularContinuous (a : HarmonicBlock D) : AngularContinuous a.oscillation :=
  fun n x i ↦ Complex.continuous_re.comp
    (HarmonicFields.field_angular_continuous (a.velocity n i) (a.frequency n) (a.phase n)
      (a.angularFrequency n) x)

/-- Sums of angle-continuous oscillations are angle-continuous. -/
theorem AngularContinuous.add {u v : Oscillation D} (hu : AngularContinuous u)
    (hv : AngularContinuous v) : AngularContinuous (u + v) :=
  fun n x i ↦ (hu n x i).add (hv n x i)

/-- The label sum is additive. -/
theorem fieldSum_add (labels : ℕ → Finset ι) (u v : ι → Oscillation D) :
    fieldSum labels (fun l ↦ u l + v l) = fieldSum labels u + fieldSum labels v := by
  funext n x i
  simp only [fieldSum, Pi.add_apply, Finset.sum_add_distrib]

/-- A label sum of angle-continuous oscillations is angle-continuous. -/
theorem fieldSum_angularContinuous (labels : ℕ → Finset ι) (u : ι → Oscillation D)
    (hu : ∀ l, AngularContinuous (u l)) : AngularContinuous (fieldSum labels u) :=
  fun n x i ↦ continuous_finsetSum (labels n) (fun l _ ↦ hu l n x i)

section Supported

variable {d h : ℝ} {vr vt : Plane} {sys : PartitionedCovariance.SlotSystem d h vr vt}
  {label : ℕ → ι → SlotColoring.Label} {χ : ℕ → D → WindowPoint} {Y : ℕ → D → Plane}
  {U : Set D} {u v : ι → Oscillation D}

variable (sys label χ Y U u) in
/-- Each label's oscillation vanishes outside its slow window and its enlarged auxiliary rectangle,
in one common auxiliary coordinate. -/
noncomputable def SupportedOscillations : Prop :=
  ∀ l n x, x ∈ U → ∀ θ i, u l n (x, θ) i ≠ 0 →
    χ n x ∈ closedWindow d (label n l) ∧
      Y n x ∈ SlotGeometry.liftedSupport (SlotColoring.nativeIndex h (label n l).1)
        (PartitionedCovariance.slotSet h sys.radius vr vt (label n l))

/-- A supported oscillation vanishes at points outside the window of the label. -/
private theorem SupportedOscillations.eq_zero (hu : SupportedOscillations sys label χ Y U u) {l : ι}
    {n : ℕ} {x : D} (hx : x ∈ U) (hout : χ n x ∉ closedWindow d (label n l)) (θ : ℝ)
    (i : Fin 3) : u l n (x, θ) i = 0 :=
  by_contra fun hn ↦ hout (hu l n x hx θ i hn).1

/-- Sums of supported oscillation families are supported. -/
theorem SupportedOscillations.add (hu : SupportedOscillations sys label χ Y U u)
    (hv : SupportedOscillations sys label χ Y U v) :
    SupportedOscillations sys label χ Y U (fun l ↦ u l + v l) := fun l n x hx θ i hn ↦
  (em _).elim (fun h0 ↦ hv l n x hx θ i (by simpa only [Pi.add_apply, h0, zero_add] using hn))
    (hu l n x hx θ i)

/-- Differences of supported oscillation families are supported. -/
theorem SupportedOscillations.sub (hu : SupportedOscillations sys label χ Y U u)
    (hv : SupportedOscillations sys label χ Y U v) :
    SupportedOscillations sys label χ Y U (fun l ↦ u l - v l) := fun l n x hx θ i hn ↦
  (em _).elim (fun h0 ↦ hv l n x hx θ i
    (by simpa only [Pi.sub_apply, h0, zero_sub, neg_ne_zero] using hn)) (hu l n x hx θ i)

/-- For supported oscillations the covariance of a label sum is the sum of the diagonal
covariances: products of distinct labels vanish, since their windows overlap only for labels
adjacent in the coloring graph, whose auxiliary rectangles are disjoint (Proposition 6.6). -/
private theorem supported_covariance_fieldSum_eq (labels : ℕ → Finset ι)
    (label : ℕ → ι → SlotColoring.Label) (hinj : ∀ n, Set.InjOn (label n) (labels n : Set ι))
    (hlevel : ∀ n l, l ∈ labels n → 1 ≤ (label n l).1)
    (χ : ℕ → D → WindowPoint) (Y : ℕ → D → Plane) (u v : ι → Oscillation D)
    (hu : ∀ l, AngularContinuous (u l)) (hv : ∀ l, AngularContinuous (v l))
    (hsu : SupportedOscillations sys label χ Y U u)
    (hsv : SupportedOscillations sys label χ Y U v)
    (n : ℕ) {x : D} (hx : x ∈ U) (i j : Fin 3) :
    bilinearCovariance (fieldSum labels u) (fieldSum labels v) i j n x =
      ∑ l ∈ labels n, bilinearCovariance (u l) (v l) i j n x := by
  have hcross (θ : ℝ) : ∀ l ∈ labels n, ∀ k ∈ labels n, l ≠ k →
      u l n (x, θ) i * v k n (x, θ) j = 0 := by
    intro l hl k hk hne
    by_cases hlu : u l n (x, θ) i = 0
    · simp only [hlu, zero_mul]
    by_cases hkv : v k n (x, θ) j = 0
    · simp only [hkv, mul_zero]
    obtain ⟨hwl, hsl⟩ := hsu l n x hx θ i hlu
    obtain ⟨hwk, hsk⟩ := hsv k n x hx θ j hkv
    exact (Set.disjoint_left.mp (sys.disjoint _ _ (closedWindow_adjacency (hlevel n l hl)
      (hlevel n k hk) (fun he ↦ hne (hinj n hl hk he)) hwl hwk)) hsl hsk).elim
  change HarmonicResidual.realAngularMean (fun θ ↦
    (∑ l ∈ labels n, u l n (x, θ) i) * (∑ l ∈ labels n, v l n (x, θ) j)) = _
  simp only [PartitionedCovariance.sum_product_diagonal (labels n) _ _ (hcross _)]
  exact HarmonicResidual.realAngularMean_sum (labels n) _
    (fun l _ ↦ (hu l n x i).mul (hv l n x j))

end Supported

/-! ## The full signed covariance remainder -/

/-- The symmetrized covariance `⟨u ⊗ v⟩ + ⟨v ⊗ u⟩`. -/
noncomputable def symmetricCovariance (u v : Oscillation D) : Tensor D :=
  bilinearCovariance u v + bilinearCovariance v u

/-- The signed covariance remainder of the correction step: `⟨o ⊗ (t+c)⟩ + ⟨(t+c) ⊗ o⟩ + ⟨(t+c) ⊗
(t+c)⟩ - ⟨p ⊗ t⟩ - ⟨t ⊗ p⟩`. -/
noncomputable def signedRemainder (primary old tangent curl : Oscillation D) : Tensor D :=
  (bilinearCovariance old (tangent + curl) + bilinearCovariance (tangent + curl) old +
    bilinearCovariance (tangent + curl) (tangent + curl)) - symmetricCovariance primary tangent

section Linearity

variable {u v w : Oscillation D} (hu : AngularContinuous u) (hv : AngularContinuous v)
  (hw : AngularContinuous w)
include hu hv hw

/-- The covariance is additive in its first argument. -/
private theorem covariance_add_left :
    bilinearCovariance (u + v) w = bilinearCovariance u w + bilinearCovariance v w := by
  funext i j n x
  change HarmonicResidual.realAngularMean
    (fun θ ↦ (u n (x, θ) i + v n (x, θ) i) * w n (x, θ) j) = _
  simp only [add_mul]
  exact HarmonicResidual.realAngularMean_add
    ((hu n x i).fun_mul (hw n x j)) ((hv n x i).fun_mul (hw n x j))

/-- The covariance is additive in its second argument. -/
private theorem covariance_add_right :
    bilinearCovariance u (v + w) = bilinearCovariance u v + bilinearCovariance u w := by
  funext i j n x
  change HarmonicResidual.realAngularMean
    (fun θ ↦ u n (x, θ) i * (v n (x, θ) j + w n (x, θ) j)) = _
  simp only [mul_add]
  exact HarmonicResidual.realAngularMean_add
    ((hu n x i).fun_mul (hv n x j)) ((hu n x i).fun_mul (hw n x j))

end Linearity

/-- The signed remainder equals `sym⟨(o - p) ⊗ t⟩ + sym⟨o ⊗ c⟩ + ⟨(t+c) ⊗ (t+c)⟩`. -/
private theorem signedRemainder_exact (primary old tangent curl : Oscillation D)
    (hp : AngularContinuous primary) (ho : AngularContinuous old)
    (ht : AngularContinuous tangent) (hc : AngularContinuous curl) :
    signedRemainder primary old tangent curl =
      symmetricCovariance (old - primary) tangent + symmetricCovariance old curl +
        bilinearCovariance (tangent + curl) (tangent + curl) := by
  have hd : AngularContinuous (old - primary) := fun n x i ↦ (ho n x i).sub (hp n x i)
  have h1 := covariance_add_left hd hp ht
  have h2 := covariance_add_right ht hd hp
  rw [sub_add_cancel] at h1 h2
  unfold signedRemainder symmetricCovariance
  rw [covariance_add_right ho ht hc, covariance_add_left ht hc ho, h1, h2]
  abel

/-- `⟨(u+v)⊗(u+v)⟩ - ⟨u⊗u⟩ = ⟨u⊗v⟩ + ⟨v⊗u⟩ + ⟨v⊗v⟩`. -/
theorem covariance_increment_exact (u v : Oscillation D)
    (hu : AngularContinuous u) (hv : AngularContinuous v) :
    bilinearCovariance (u + v) (u + v) - bilinearCovariance u u =
      bilinearCovariance u v + bilinearCovariance v u + bilinearCovariance v v := by
  rw [covariance_add_left hu hv (hu.add hv), covariance_add_right hu hu hv,
    covariance_add_right hv hu hv]
  abel

/-- Two harmonic blocks with the same frequency, phase and angular frequency. -/
structure SameCarrier (a b : HarmonicBlock D) : Prop where
  /-- The two blocks use the same frequency sequence. -/
  frequency : b.frequency = a.frequency
  /-- The two blocks use the same phase family. -/
  phase : b.phase = a.phase
  /-- The two blocks use the same angular-frequency sequence. -/
  angular : b.angularFrequency = a.angularFrequency

/-- The difference of two blocks, keeping the carrier of the first. -/
noncomputable def subBlock (a b : HarmonicBlock D) : HarmonicBlock D :=
  { a with velocity := fun n i ↦ a.velocity n i - b.velocity n i
           pressure := fun n ↦ a.pressure n - b.pressure n }

/-- For blocks with the same carrier, the oscillation of the sum is the sum of the oscillations. -/
theorem addBlock_oscillation (a b : HarmonicBlock D) (h : SameCarrier a b) :
    (addBlock a b).oscillation = a.oscillation + b.oscillation := by
  funext n x i
  simp only [addBlock, HarmonicBlock.oscillation, HarmonicFields.field,
    HarmonicFields.evaluate_add, Complex.add_re, Pi.add_apply, h.frequency, h.phase, h.angular]

/-- For blocks with the same carrier, the oscillation of the difference is the difference of the
oscillations. -/
theorem subBlock_oscillation (a b : HarmonicBlock D) (h : SameCarrier a b) :
    (subBlock a b).oscillation = a.oscillation - b.oscillation := by
  funext n x i
  simp only [subBlock, HarmonicBlock.oscillation, HarmonicFields.field,
    HarmonicFields.evaluate_eq_hom, map_sub,
    Complex.sub_re, Pi.sub_apply, h.frequency, h.phase, h.angular]

/-- Sums of band-limited blocks are band-limited. -/
theorem addBlock_band {a b : HarmonicBlock D} {N : ℕ}
    (ha : a.BandLimited N) (hb : b.BandLimited N) : (addBlock a b).BandLimited N :=
  ⟨fun n i ↦ (ha.1 n i).add (hb.1 n i),
    fun n ↦ (ha.2 n).add (hb.2 n)⟩

/-- Differences of band-limited blocks are band-limited. -/
theorem subBlock_band {a b : HarmonicBlock D} {N : ℕ}
    (ha : a.BandLimited N) (hb : b.BandLimited N) : (subBlock a b).BandLimited N :=
  ⟨fun n i ↦ HarmonicResidual.band_sub (ha.1 n i) (hb.1 n i),
    fun n ↦ HarmonicResidual.band_sub (ha.2 n) (hb.2 n)⟩

/-! ## Membership of the label sums in the classes -/

section Classes

variable [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- For supported band-limited harmonic blocks with uniform coefficients, the covariance of the
finite label sum lies in the doubled class. Different labels may have different phases and
carriers. -/
theorem harmonic_covariance_sum_mem {s : StripData D} {P : ι → ℕ → D → ℝ} {α β : ℝ}
    {d h : ℝ} {vr vt : Plane}
    {sys : PartitionedCovariance.SlotSystem d h vr vt}
    (labels : ℕ → Finset ι) (label : ℕ → ι → SlotColoring.Label)
    (hinj : ∀ n, Set.InjOn (label n) (labels n : Set ι))
    (hlevel : ∀ n l, l ∈ labels n → 1 ≤ (label n l).1)
    (χ : ℕ → D → WindowPoint) (hχ : ∀ n, ContinuousOn (χ n) s.domain)
    (Y : ℕ → D → Plane)
    (a b : ι → HarmonicBlock D) (N : ℕ) (hband : ∀ l, (a l).BandLimited N)
    (hfreq : ∀ l, (b l).frequency = (a l).frequency)
    (hphase : ∀ l, (b l).phase = (a l).phase)
    (hangular : ∀ l, (b l).angularFrequency = (a l).angularFrequency)
    (ha : ∀ i j, UniformWaveClass s P α (fun l n x ↦ (a l).velocity n i j x))
    (hb : ∀ i j, UniformWaveClass s P β (fun l n x ↦ (b l).velocity n i j x))
    (hP0 : ∀ l n x, x ∈ s.domain → 0 ≤ P l n x)
    (hP1 : ∀ l n x, x ∈ s.domain → P l n x ≤ 1)
    (hkp : ∀ l n, (a l).angularFrequency n ≠ 0)
    (hsu : SupportedOscillations sys label χ Y s.domain (fun l ↦ (a l).oscillation))
    (hsv : SupportedOscillations sys label χ Y s.domain (fun l ↦ (b l).oscillation))
    (i j : Fin 3) :
    MeanClass s (α + β) (bilinearCovariance
      (fieldSum labels (fun l ↦ (a l).oscillation))
      (fieldSum labels (fun l ↦ (b l).oscillation)) i j) := by
  have hs := window_sum_memClass labels label hinj hlevel d χ hχ
    (uniform_mixedBlockCovariance a b N hband hfreq hphase hangular ha hb hP0 hP1 hkp i j)
    (fun _ x hx ↦ s.zeta_nonneg x hx) fun n l _ x hx hne ↦ by_contra fun hout ↦ hne <| by
      simp only [bilinearCovariance, angularAverage, hsu.eq_zero hx hout, zero_mul,
        intervalIntegral.integral_zero, zero_div]
  refine MemClass.congr hs fun n x hx ↦ ?_
  exact (supported_covariance_fieldSum_eq labels label hinj hlevel χ Y _ _
    (fun l ↦ block_angularContinuous (a l)) (fun l ↦ block_angularContinuous (b l)) hsu hsv
    n hx i j).symm

/-- The symmetrized covariance of two band-limited uniform block families lies in the product
class. -/
private theorem uniform_symmetricCovariance {s : StripData D} {P : ι → ℕ → D → ℝ} {α β : ℝ}
    (a b : ι → HarmonicBlock D) (N : ℕ) (hband : ∀ l, (a l).BandLimited N)
    (hcarrier : ∀ l, SameCarrier (a l) (b l))
    (ha : ∀ i j, UniformWaveClass s P α (fun l n x ↦ (a l).velocity n i j x))
    (hb : ∀ i j, UniformWaveClass s P β (fun l n x ↦ (b l).velocity n i j x))
    (hP0 : ∀ l n x, x ∈ s.domain → 0 ≤ P l n x)
    (hP1 : ∀ l n x, x ∈ s.domain → P l n x ≤ 1)
    (hkp : ∀ l n, (a l).angularFrequency n ≠ 0) (i j : Fin 3) :
    UniformMeanClass s (α + β) (fun l ↦ symmetricCovariance (a l).oscillation
      (b l).oscillation i j) := by
  have hf := uniform_mixedBlockCovariance a b N hband
    (fun l ↦ (hcarrier l).frequency) (fun l ↦ (hcarrier l).phase) (fun l ↦ (hcarrier l).angular)
    ha hb hP0 hP1 hkp
  exact (hf i j).add <| (hf j i).congr fun l n x _ ↦ by rw [bilinearCovariance_comm]

/-- Input bounds for the signed remainder, with one witness for all labels. -/
structure SignedFamily (s : StripData D) (P : ι → ℕ → D → ℝ) (α δ β η : ℝ) where
  /-- The primary blocks. -/
  primary : ι → HarmonicBlock D
  /-- The current blocks before correction. -/
  old : ι → HarmonicBlock D
  /-- The tangential correction blocks. -/
  tangent : ι → HarmonicBlock D
  /-- The curl correction blocks. -/
  curl : ι → HarmonicBlock D
  /-- A common harmonic bandwidth. -/
  bandwidth : ℕ
  /-- The primary blocks are band-limited. -/
  primary_band : ∀ l, (primary l).BandLimited bandwidth
  /-- The current blocks are band-limited. -/
  old_band : ∀ l, (old l).BandLimited bandwidth
  /-- The tangential corrections are band-limited. -/
  tangent_band : ∀ l, (tangent l).BandLimited bandwidth
  /-- The curl corrections are band-limited. -/
  curl_band : ∀ l, (curl l).BandLimited bandwidth
  /-- Current and primary blocks share a carrier. -/
  primary_carrier : ∀ l, SameCarrier (old l) (primary l)
  /-- Current and tangential blocks share a carrier. -/
  tangent_carrier : ∀ l, SameCarrier (old l) (tangent l)
  /-- Current and curl blocks share a carrier. -/
  curl_carrier : ∀ l, SameCarrier (old l) (curl l)
  /-- The current coefficients lie in the wave class of exponent `α`. -/
  old_bounds : ∀ i j, UniformWaveClass s P α (fun l n x ↦ (old l).velocity n i j x)
  /-- Current minus primary coefficients lie in the wave class of the improved exponent `δ`. -/
  difference_bounds : ∀ i j, UniformWaveClass s P δ
    (fun l n x ↦ (old l).velocity n i j x - (primary l).velocity n i j x)
  /-- The tangential coefficients lie in the wave class of exponent `β`. -/
  tangent_bounds : ∀ i j, UniformWaveClass s P β (fun l n x ↦ (tangent l).velocity n i j x)
  /-- The curl coefficients lie in the wave class of exponent `η`. -/
  curl_bounds : ∀ i j, UniformWaveClass s P η (fun l n x ↦ (curl l).velocity n i j x)
  /-- The pulse envelope is nonnegative. -/
  envelope_nonneg : ∀ l n x, x ∈ s.domain → 0 ≤ P l n x
  /-- The pulse envelope is at most one. -/
  envelope_le_one : ∀ l n x, x ∈ s.domain → P l n x ≤ 1
  /-- The angular frequencies are nonzero. -/
  angular_ne_zero : ∀ l n, (old l).angularFrequency n ≠ 0

/-- The signed remainder of the assembled fields lies in the target class, uniformly over finite
active label sets. -/
theorem SignedFamily.remainder_sum_mem {s : StripData D} {P : ι → ℕ → D → ℝ} {α δ β η γ : ℝ}
    (f : SignedFamily s P α δ β η) (hβη : β ≤ η)
    (hγd : γ ≤ δ + β) (hγc : γ ≤ α + η) (hγs : γ ≤ 2 * β)
    {d h : ℝ} {vr vt : Plane}
    {sys : PartitionedCovariance.SlotSystem d h vr vt}
    (labels : ℕ → Finset ι) (label : ℕ → ι → SlotColoring.Label)
    (hinj : ∀ n, Set.InjOn (label n) (labels n : Set ι))
    (hlevel : ∀ n l, l ∈ labels n → 1 ≤ (label n l).1)
    (χ : ℕ → D → WindowPoint) (hχ : ∀ n, ContinuousOn (χ n) s.domain)
    (Y : ℕ → D → Plane)
    (hp : SupportedOscillations sys label χ Y s.domain (fun l ↦ (f.primary l).oscillation))
    (ho : SupportedOscillations sys label χ Y s.domain (fun l ↦ (f.old l).oscillation))
    (ht : SupportedOscillations sys label χ Y s.domain (fun l ↦ (f.tangent l).oscillation))
    (hc : SupportedOscillations sys label χ Y s.domain (fun l ↦ (f.curl l).oscillation))
    (i j : Fin 3) :
    MeanClass s γ (signedRemainder
      (fieldSum labels (fun l ↦ (f.primary l).oscillation))
      (fieldSum labels (fun l ↦ (f.old l).oscillation))
      (fieldSum labels (fun l ↦ (f.tangent l).oscillation))
      (fieldSum labels (fun l ↦ (f.curl l).oscillation)) i j) := by
  have hu : UniformMeanClass s γ (fun l ↦ signedRemainder (f.primary l).oscillation
      (f.old l).oscillation (f.tangent l).oscillation (f.curl l).oscillation i j) := by
    let diff := fun l ↦ subBlock (f.old l) (f.primary l)
    let inc := fun l ↦ addBlock (f.tangent l) (f.curl l)
    have hdt : ∀ l, SameCarrier (diff l) (f.tangent l) := fun l ↦
      ⟨(f.tangent_carrier l).frequency, (f.tangent_carrier l).phase, (f.tangent_carrier l).angular⟩
    have htc : ∀ l, SameCarrier (f.tangent l) (f.curl l) := fun l ↦
      ⟨(f.curl_carrier l).frequency.trans (f.tangent_carrier l).frequency.symm,
        (f.curl_carrier l).phase.trans (f.tangent_carrier l).phase.symm,
        (f.curl_carrier l).angular.trans (f.tangent_carrier l).angular.symm⟩
    have hd := uniform_symmetricCovariance diff f.tangent f.bandwidth
      (fun l ↦ subBlock_band (f.old_band l) (f.primary_band l)) hdt
      f.difference_bounds f.tangent_bounds f.envelope_nonneg f.envelope_le_one f.angular_ne_zero i j
    have hc := uniform_symmetricCovariance f.old f.curl f.bandwidth f.old_band f.curl_carrier
      f.old_bounds f.curl_bounds f.envelope_nonneg f.envelope_le_one f.angular_ne_zero i j
    have hinc : ∀ i j, UniformWaveClass s P β (fun l n x ↦ (inc l).velocity n i j x) := by
      intro i j
      exact (f.tangent_bounds i j).add ((f.curl_bounds i j).mono_exponent hβη)
    have hi := uniform_mixedBlockCovariance inc inc f.bandwidth
      (fun l ↦ addBlock_band (f.tangent_band l) (f.curl_band l)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) hinc hinc f.envelope_nonneg f.envelope_le_one
      (fun l n ↦ (f.tangent_carrier l).angular ▸ f.angular_ne_zero l n) i j
    have hall := ((hd.mono_exponent hγd).add (hc.mono_exponent hγc)).add
      (hi.mono_exponent (by linarith : γ ≤ β + β))
    apply hall.congr
    intro l n x _
    have he := congrArg (fun T : Tensor D ↦ T i j n x)
      (signedRemainder_exact (f.primary l).oscillation (f.old l).oscillation
        (f.tangent l).oscillation (f.curl l).oscillation
        (block_angularContinuous _) (block_angularContinuous _)
        (block_angularContinuous _) (block_angularContinuous _))
    simpa only [diff, inc, subBlock_oscillation _ _ (f.primary_carrier l),
      addBlock_oscillation _ _ (htc l), Pi.add_apply] using he.symm
  have hsum := window_sum_memClass labels label hinj hlevel d χ hχ hu
    (fun _ x hx ↦ s.zeta_nonneg x hx)
    fun n l _ x hx hne ↦ by_contra fun hout ↦ hne <| by
      simp only [signedRemainder, symmetricCovariance, bilinearCovariance, angularAverage,
        Pi.add_apply, Pi.sub_apply, hp.eq_zero hx hout, ho.eq_zero hx hout, ht.eq_zero hx hout,
        hc.eq_zero hx hout, zero_add, zero_mul, intervalIntegral.integral_zero, zero_div, sub_self]
  refine MemClass.congr hsum fun n x hx ↦ ?_
  -- expand the remainder into covariances of label sums, each diagonal by support
  have hs := supported_covariance_fieldSum_eq (sys := sys) (U := s.domain) labels label hinj
    hlevel χ Y
  have hB (a : ι → HarmonicBlock D) l := block_angularContinuous (a l)
  have hi l := (hB f.tangent l).add (hB f.curl l)
  have hoi := hs _ _ (hB f.old) hi ho (ht.add hc) n hx i j
  have hio := hs _ _ hi (hB f.old) (ht.add hc) ho n hx i j
  have hii := hs _ _ hi hi (ht.add hc) (ht.add hc) n hx i j
  simp only [fieldSum_add] at hoi hio hii
  simp only [signedRemainder, symmetricCovariance, Pi.sub_apply, Pi.add_apply, hoi, hio, hii,
    hs _ _ (hB f.primary) (hB f.tangent) hp ht n hx i j,
    hs _ _ (hB f.tangent) (hB f.primary) ht hp n hx i j, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

/-- Uniform bounds on the nonzero harmonics of a block family give a uniform family of
coefficients. -/
theorem uniform_coefficients_of_nonzero {s : StripData D} {P : ι → ℕ → D → ℝ} {α : ℝ}
    (a : ι → HarmonicBlock D)
    (ha : ∀ i j, j ≠ 0 → UniformWaveClass s P α (fun l n x ↦ (a l).velocity n i j x))
    (hz : ∀ l n i, (a l).velocity n i 0 = 0)
    (hP : ∀ l n x, x ∈ s.domain → 0 ≤ P l n x) :
    ∀ i j, UniformWaveClass s P α (fun l n x ↦ (a l).velocity n i j x) := by
  intro i j
  by_cases hj : j = 0
  · subst j
    have hzero : UniformWaveClass s P α (fun _ _ _ ↦ (0 : ℂ)) :=
      UniformClass.zero (fun l n x hx ↦ mul_nonneg (Real.sqrt_nonneg _) (hP l n x hx))
    apply hzero.congr
    intro l n x _
    simp only [hz, Pi.zero_apply]
  · exact ha i j hj

/-- The covariance increment from adding a supported curl correction lies in the class of exponent
`α + β`; with `α = 1/2` and `β = 1 - κ` this is `3/2 - κ`, independent of the number of active
labels. -/
theorem harmonic_covariance_increment_sum_mem
    {s : StripData D} {P : ι → ℕ → D → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    {d h : ℝ} {vr vt : Plane}
    {sys : PartitionedCovariance.SlotSystem d h vr vt}
    (labels : ℕ → Finset ι) (label : ℕ → ι → SlotColoring.Label)
    (hinj : ∀ n, Set.InjOn (label n) (labels n : Set ι))
    (hlevel : ∀ n l, l ∈ labels n → 1 ≤ (label n l).1)
    (χ : ℕ → D → WindowPoint) (hχ : ∀ n, ContinuousOn (χ n) s.domain)
    (Y : ℕ → D → Plane)
    (a b : ι → HarmonicBlock D) (N : ℕ)
    (hNa : ∀ l, (a l).BandLimited N) (hNb : ∀ l, (b l).BandLimited N)
    (hcarrier : ∀ l, SameCarrier (a l) (b l))
    (ha : ∀ i j, UniformWaveClass s P α (fun l n x ↦ (a l).velocity n i j x))
    (hb : ∀ i j, UniformWaveClass s P β (fun l n x ↦ (b l).velocity n i j x))
    (hP0 : ∀ l n x, x ∈ s.domain → 0 ≤ P l n x)
    (hP1 : ∀ l n x, x ∈ s.domain → P l n x ≤ 1)
    (hkp : ∀ l n, (a l).angularFrequency n ≠ 0)
    (hsu : SupportedOscillations sys label χ Y s.domain (fun l ↦ (a l).oscillation))
    (hsv : SupportedOscillations sys label χ Y s.domain (fun l ↦ (b l).oscillation))
    (i j : Fin 3) :
    MeanClass s (α + β) (fun n x ↦
      bilinearCovariance
        (fieldSum labels (fun l ↦ (a l).oscillation) + fieldSum labels
          (fun l ↦ (b l).oscillation))
        (fieldSum labels (fun l ↦ (a l).oscillation) + fieldSum labels
          (fun l ↦ (b l).oscillation)) i j n x -
      bilinearCovariance (fieldSum labels (fun l ↦ (a l).oscillation))
        (fieldSum labels (fun l ↦ (a l).oscillation)) i j n x) := by
  let u := fieldSum labels (fun l ↦ (a l).oscillation)
  let v := fieldSum labels (fun l ↦ (b l).oscillation)
  have hab := harmonic_covariance_sum_mem labels label hinj hlevel χ hχ Y a b N hNa
    (fun l ↦ (hcarrier l).frequency) (fun l ↦ (hcarrier l).phase)
    (fun l ↦ (hcarrier l).angular) ha hb hP0 hP1 hkp hsu hsv
  have hba : MeanClass s (α + β) (bilinearCovariance v u i j) := by
    simpa only [bilinearCovariance_comm] using hab j i
  have hbb := harmonic_covariance_sum_mem labels label hinj hlevel χ hχ Y b b N hNb
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hb hb hP0 hP1
    (fun l n ↦ by rw [(hcarrier l).angular]; exact hkp l n) hsv hsv i j
  have hall := ((hab i j).add hba).add (hbb.mono_exponent (by linarith : α + β ≤ β + β))
  apply MemClass.congr hall
  intro n x _
  exact (congrArg (fun T : Tensor D ↦ T i j n x)
    (covariance_increment_exact u v
      (fieldSum_angularContinuous labels _ (fun l ↦ block_angularContinuous (a l)))
      (fieldSum_angularContinuous labels _ (fun l ↦ block_angularContinuous (b l))))).symm

end Classes

end NavierStokes.LabelSumBounds
