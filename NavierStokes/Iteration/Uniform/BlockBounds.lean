/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Cycle.State.Reindex
import NavierStokes.Waves.Primary.UniformWeights
import NavierStokes.Torus.Harmonics.Interaction.WaveInteraction
import NavierStokes.Waves.Periodic.PeriodizedWaveBounds

/-!
# Uniform coefficient bounds for the harmonic blocks

The correction cycle of Section 9 assembles each new wave family into harmonic blocks of velocity
and pressure coefficients, one per signed angular mode. The uniform weighted classes, whose
constants are chosen before labels and bands, survive every step of that assembly. Restriction to
angle zero, isometric coordinate changes, conjugate pairs and finite signed harmonic sums all
preserve the constants. The endpoints are the signed block constructor, the particular native
assembly, and the reindexing of correction states.

## Main results

* `pair_uniform`: conjugate pairs of uniformly classed coefficients are uniformly classed.
* `native_assembledBlock_original_uniform`: the native assembly of the particular solution, read
  back in the original coordinates, keeps the uniform constants.
* `block_velocity_reindex`: reindexing a correction state along an isometry keeps the bounds.
-/

noncomputable section

namespace NavierStokes.UniformBlockBounds

open Set Filter Function WeightedClasses LabelSumBounds HarmonicCalculus HarmonicFields
open scoped Topology ContDiff BigOperators

section Restriction

variable {D E : Type} {F ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An isometry preserves the constants and polynomial degrees of every
finite-jet bound, uniformly over the extra index. -/
theorem uniform_reindex (e : E ≃ₗᵢ[ℝ] D) {s : StripData D}
    {w : ι → ℕ → D → ℝ} {α : ℝ} {f : ι → ℕ → D → F}
    (hf : UniformClass s w α f) :
    UniformClass (ParticularWaveBounds.reindexStrip e s)
      (fun l n x ↦ w l n (e x)) α (fun l n x ↦ f l n (e x)) := by
  refine ⟨fun l n x hx ↦ hf.weight_nonneg l n (e x) hx,
    fun l n ↦ (hf.smooth l n).comp e.toContinuousLinearEquiv.contDiff.contDiffOn
      (fun _ hx ↦ hx), fun m ↦ ?_⟩
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨C, hC, p, fun l n x hx j hj ↦ ?_⟩
  change ‖iteratedFDeriv ℝ j (f l n ∘ e) x‖ ≤ _
  rw [e.norm_iteratedFDeriv_comp_right]
  exact hb l n (e x) hx j hj

end Restriction

section ZeroSection

variable {D : Type} {F ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restriction to angle zero does not enlarge a single jet constant. -/
private theorem uniform_zeroSection {s : StripData (D × ℝ)} {w : ι → ℕ → D × ℝ → ℝ}
    {α : ℝ} {f : ι → ℕ → D × ℝ → F} (hf : UniformClass s w α f) :
    UniformClass (SignedWaveUpdate.sectionStrip s) (fun l n x ↦ w l n (x,0)) α
      (fun l n x ↦ f l n (x,0)) := by
  refine ⟨fun l n x hx ↦ hf.weight_nonneg l n _ hx,
    fun l n ↦ (hf.smooth l n).comp (SignedWaveUpdate.zeroSection (D := D)).contDiff.contDiffOn
      (fun _ hx ↦ hx), fun m ↦ ?_⟩
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨C, hC, p, fun l n x hx j hj ↦ ?_⟩
  have hc := JetBounds.norm_jet_comp_linear s.isOpen_domain (hf.smooth l n)
    (SignedWaveUpdate.zeroSection (D := D)) hx j
  have hp : ‖SignedWaveUpdate.zeroSection (D := D)‖^j ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) SignedWaveUpdate.zeroSection_norm_le
  exact (hc.trans (mul_le_of_le_one_right (norm_nonneg _) hp)).trans (hb l n (x,0) hx j hj)

/-- Taking the angle-zero section of the product strip returns the original strip. -/
private theorem sectionStrip_productStrip (s : StripData D) :
    SignedWaveUpdate.sectionStrip (HarmonicWaveInteraction.productStrip s) = s := by rfl

/-- Restricting a uniform class on the product strip to angle zero gives a uniform class on the
strip. -/
theorem uniform_slice {s : StripData D} {w : ι → ℕ → D → ℝ} {α : ℝ}
    {f : ι → ℕ → D × ℝ → F}
    (hf : UniformClass (HarmonicWaveInteraction.productStrip s)
      (fun l n x ↦ w l n x.1) α f) :
    UniformClass s w α (fun l n x ↦ f l n (x,0)) :=
  sectionStrip_productStrip s ▸ uniform_zeroSection hf

end ZeroSection

section Pairing

variable {D : Type} {ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {s : StripData D} {w : ι → ℕ → D → ℝ} {α γ : ℝ}

/-- A conjugate pair retains uniformity, including both negative and
positive Fourier modes. -/
theorem pair_uniform {a : ι → ℕ → D → ℂ} (ha : UniformClass s w α a) (j m : ℤ) :
    UniformClass s w α (fun l n x ↦ ErrorHarmonics.conjugatePair j (a l n) m x) := by
  have hp : UniformClass s w α (fun l n x ↦ a l n x / 2) := by
    simpa only [ContinuousLinearMap.mul_apply', div_eq_mul_inv, mul_comm] using
      ha.map (ContinuousLinearMap.mul ℝ ℂ (2 : ℂ)⁻¹)
  have hn : UniformClass s w α (fun l n x ↦ (starRingEnd ℂ) (a l n x / 2)) :=
    hp.map (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hz := UniformClass.zero (s := s) (α := α) (E := ℂ) ha.weight_nonneg
  by_cases hm : m = j <;> by_cases hm' : -m = j
  · simpa only [ParticularWaveAssembly.pair_apply, ite_eq_left hm, ite_eq_left hm'] using hp.add hn
  · simpa only [ParticularWaveAssembly.pair_apply, ite_eq_left hm, ite_eq_right hm', map_zero,
      add_zero] using hp
  · simpa only [ParticularWaveAssembly.pair_apply, ite_eq_right hm, ite_eq_left hm',
      zero_add] using hn
  · simpa only [ParticularWaveAssembly.pair_apply, ite_eq_right hm, ite_eq_right hm', map_zero,
      add_zero] using hz

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The conjugate pair of a difference is the difference of the conjugate pairs. -/
theorem pair_sub_apply (j m : ℤ) (a b : D → ℂ) (x : D) :
    ErrorHarmonics.conjugatePair j (fun y ↦ a y - b y) m x =
      ErrorHarmonics.conjugatePair j a m x - ErrorHarmonics.conjugatePair j b m x := by
  simp only [ParticularWaveAssembly.pair_apply]
  split_ifs <;> simp [sub_div, map_sub]
  all_goals ring

/-- The velocity and pressure coefficients of a coefficient block inherit uniform bounds from their
inputs. -/
theorem coefficientBlock_uniform
    (k : ι → ℕ → ℝ) (Φ : ι → ℕ → D → ℝ) (kp : ι → ℕ → ℤ)
    {v : ι → ℕ → D → ComplexVector} {p : ι → ℕ → D → ℂ}
    (hv : UniformClass s w α v) (hp : UniformClass s w γ p) :
    (∀ i m, UniformClass s w α (fun l n x ↦
      (SignedWaveUpdate.coefficientBlock (k l) (Φ l) (kp l) (v l) (p l)).velocity n i m x)) ∧
    (∀ m, UniformClass s w γ (fun l n x ↦
      (SignedWaveUpdate.coefficientBlock (k l) (Φ l) (kp l) (v l) (p l)).pressure n m x)) :=
  ⟨fun i m ↦ pair_uniform (hv.map (ContinuousLinearMap.proj i)) 1 m,
    fun m ↦ pair_uniform hp 1 m⟩

end Pairing

section ProductSignedBlocks

variable {D : Type} {ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {s : StripData D} {P : ι → ℕ → D → ℝ} {α γ : ℝ}

/-- Uniform wave bounds on the product strip give uniform wave bounds for the block of
coefficients. -/
theorem blockOfCoefficients_product_uniform
    (a : ι → LinearWaveBounds.WaveCoefficients (D × ℝ)) (kp : ι → ℕ → ℤ)
    (ha : UniformWaveClass (HarmonicWaveInteraction.productStrip s) (fun l n x ↦ P l n x.1)
      α (fun l ↦ (a l).amplitude))
    (hp : UniformWaveClass (HarmonicWaveInteraction.productStrip s) (fun l n x ↦ P l n x.1)
      γ (fun l ↦ (a l).pressure)) :
    (∀ i m, UniformWaveClass s P α
      (fun l n x ↦ (SignedWaveUpdate.blockOfCoefficients (a l) (kp l)).velocity n i m x)) ∧
    (∀ m, UniformWaveClass s P γ
      (fun l n x ↦ (SignedWaveUpdate.blockOfCoefficients (a l) (kp l)).pressure n m x)) :=
  sectionStrip_productStrip s ▸ coefficientBlock_uniform (fun l ↦ (a l).frequency)
    (fun l n x ↦ (a l).phase n (x,0)) kp (uniform_zeroSection ha) (uniform_zeroSection hp)

/-- The change of block velocity caused by the curl correction of the common copy is in the uniform
wave class: the amplitude difference is exactly the curl correction, and the conjugate pair of a
difference is the difference of the pairs. -/
theorem commonCorrected_product_difference_uniform {I : Type}
    (a : ι → PeriodizedWaveBounds.CopyData (D × ℝ) I)
    (d : ι → LinearWaveBounds.GraphDirections (D × ℝ)) (kp : ι → ℕ → ℤ)
    (hc : UniformWaveClass (HarmonicWaveInteraction.productStrip s) (fun l n x ↦ P l n x.1) α
      (fun l ↦ (a l).common.curlCorrection (HarmonicWaveInteraction.productStrip s) (d l)))
    (i : Fin 3) (m : ℤ) :
    UniformWaveClass s P α
      (fun l n x ↦ (SignedWaveUpdate.blockOfCoefficients
        ((a l).commonCorrected (HarmonicWaveInteraction.productStrip s) (d l)) (kp l)).velocity
          n i m x -
        (SignedWaveUpdate.blockOfCoefficients (a l).common (kp l)).velocity n i m x) := by
  have hab : UniformWaveClass (HarmonicWaveInteraction.productStrip s) (fun l n x ↦ P l n x.1) α
      (fun l n x ↦ ((a l).commonCorrected (HarmonicWaveInteraction.productStrip s) (d l)).amplitude
        n x - (a l).common.amplitude n x) :=
    hc.congr fun l n x _ ↦ by
      simp only [PeriodizedWaveBounds.CopyData.commonCorrected,
        LinearWaveBounds.WaveCoefficients.addAmplitude, add_sub_cancel_left]
  have hh := pair_uniform ((uniform_zeroSection hab).map (ContinuousLinearMap.proj i)) 1 m
  rw [sectionStrip_productStrip] at hh
  exact hh.congr fun l n x _ ↦ pair_sub_apply 1 m _ _ x

end ProductSignedBlocks

section FiniteAssembly

variable {D : Type} {ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {s : StripData D} {w : ι → ℕ → D → ℝ} {α γ : ℝ}

/-- A fixed finite signed harmonic sum preserves uniformity in the
spatial label, independently of the total number of such labels. -/
private theorem assembledBlock_uniform
    (N : ℕ) (k : ι → ℕ → ℝ) (Φ : ι → ℕ → D → ℝ) (kp : ι → ℕ → ℤ)
    {v : ι → ℤ → ℕ → D → ComplexVector} {p : ι → ℤ → ℕ → D → ℂ}
    (hw : ∀ l n x, x ∈ s.domain → 0 ≤ w l n x)
    (hv : ∀ j ∈ ParticularWaveAssembly.modes N, UniformClass s w α (fun l ↦ v l j))
    (hp : ∀ j ∈ ParticularWaveAssembly.modes N, UniformClass s w γ (fun l ↦ p l j)) :
    (∀ i m, UniformClass s w α (fun l n x ↦
      (ParticularWaveAssembly.assembledBlock N (k l) (Φ l) (kp l) (v l) (p l)).velocity n i m x)) ∧
    (∀ m, UniformClass s w γ (fun l n x ↦
      (ParticularWaveAssembly.assembledBlock N (k l) (Φ l) (kp l) (v l) (p l)).pressure
        n m x)) := by
  refine ⟨fun i m ↦ ?_, fun m ↦ ?_⟩
  · refine (UniformClass.sum (ParticularWaveAssembly.modes N)
      (fun j l n x ↦
        (ParticularWaveAssembly.modeBlock j (k l) (Φ l) (kp l) (v l j) (p l j)).velocity n i m x)
      hw (fun j hj ↦ pair_uniform ((hv j hj).map (ContinuousLinearMap.proj i)) j m)).congr
      fun l n x _ ↦ ?_
    change _ = (∑ j ∈ ParticularWaveAssembly.modes N,
      (ParticularWaveAssembly.modeBlock j (k l) (Φ l) (kp l) (v l j) (p l j)).velocity n i) m x
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_apply]
  · refine (UniformClass.sum (ParticularWaveAssembly.modes N)
      (fun j l n x ↦
        (ParticularWaveAssembly.modeBlock j (k l) (Φ l) (kp l) (v l j) (p l j)).pressure n m x)
      hw (fun j hj ↦ pair_uniform (hp j hj) j m)).congr fun l n x _ ↦ ?_
    change _ = (∑ j ∈ ParticularWaveAssembly.modes N,
      (ParticularWaveAssembly.modeBlock j (k l) (Φ l) (kp l) (v l j) (p l j)).pressure n) m x
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_apply]

end FiniteAssembly

section NativeAssembly

variable {Q : Type} {ι F : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The angle shuffle followed by the zero section. -/
private theorem nativeSlice_uniform {s : StripData ((Q × ℝ) × Plane)}
    {w : ι → ℕ → (Q × ℝ) × Plane → ℝ} {α : ℝ}
    {f : ι → ℕ → (Q × ℝ) × Plane → F} (hf : UniformClass s w α f) :
    UniformClass (ParticularWaveAssembly.sectionStrip s)
      (fun l n x ↦ w l n (ParticularWaveAssembly.angleShuffle (x,0))) α
      (fun l n x ↦ f l n (ParticularWaveAssembly.angleShuffle (x,0))) :=
  uniform_zeroSection (uniform_reindex (ParticularWaveAssembly.angleShuffle (P := Q)) hf)

/-- The native whole-angle strip used by the particular solver. -/
noncomputable def nativeStrip (s : StripData (Q × Plane)) :
    StripData ((Q × ℝ) × Plane) :=
  ParticularWaveBounds.reindexStrip (ParticularWaveAssembly.angleShuffle (P := Q)).symm
    (HarmonicWaveInteraction.productStrip s)

/-- Taking the section of the native strip returns the original strip. -/
private theorem sectionStrip_nativeStrip (s : StripData (Q × Plane)) :
    ParticularWaveAssembly.sectionStrip (nativeStrip s) = s := by rfl

/-- Full-angle, already periodized mode coefficients on the native strip produce the finite
particular block over the modes up to `N`, with uniform velocity and pressure bounds in the original
coordinates. -/
theorem native_assembledBlock_original_uniform
    {s : StripData (Q × Plane)}
    {w : ι → ℕ → (Q × ℝ) × Plane → ℝ} {α γ : ℝ}
    (N : ℕ) (k : ι → ℕ → ℝ) (Φ : ι → ℕ → Q × Plane → ℝ) (kp : ι → ℕ → ℤ)
    {v : ι → ℤ → ℕ → (Q × ℝ) × Plane → ComplexVector}
    {p : ι → ℤ → ℕ → (Q × ℝ) × Plane → ℂ}
    (hw : ∀ l n x, x ∈ (nativeStrip s).domain → 0 ≤ w l n x)
    (hv : ∀ j ∈ ParticularWaveAssembly.modes N, UniformClass (nativeStrip s) w α (fun l ↦ v l j))
    (hp : ∀ j ∈ ParticularWaveAssembly.modes N, UniformClass (nativeStrip s) w γ (fun l ↦ p l j)) :
    (∀ i m, UniformClass s (fun l n x ↦ w l n (ParticularWaveAssembly.angleShuffle (x,0))) α
      (fun l n x ↦ (ParticularWaveAssembly.assembledBlock N (k l) (Φ l) (kp l)
        (fun j n x ↦ v l j n (ParticularWaveAssembly.angleShuffle (x,0)))
        (fun j n x ↦ p l j n (ParticularWaveAssembly.angleShuffle (x,0)))).velocity n i m x)) ∧
    (∀ m, UniformClass s (fun l n x ↦ w l n (ParticularWaveAssembly.angleShuffle (x,0))) γ
      (fun l n x ↦ (ParticularWaveAssembly.assembledBlock N (k l) (Φ l) (kp l)
        (fun j n x ↦ v l j n (ParticularWaveAssembly.angleShuffle (x,0)))
        (fun j n x ↦ p l j n (ParticularWaveAssembly.angleShuffle (x,0)))).pressure n m x)) := by
  have h := assembledBlock_uniform N k Φ kp (fun l n x hx ↦ hw l n _ hx)
    (fun j hj ↦ nativeSlice_uniform (hv j hj)) (fun j hj ↦ nativeSlice_uniform (hp j hj))
  rw [sectionStrip_nativeStrip] at h
  exact h

end NativeAssembly

section StateReindex

variable {D E : Type} {ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The last coordinate reassociation acts on the stored velocity
coefficients and preserves the uniform class. -/
theorem block_velocity_reindex (e : D ≃ₗᵢ[ℝ] E) {s : StripData E}
    {w : ι → ℕ → E → ℝ} {α : ℝ} {a : ι → CorrectionState.HarmonicBlock E}
    (i : Fin 3) (j : ℤ) (ha : UniformClass s w α (fun l n x ↦ (a l).velocity n i j x)) :
    UniformClass (StateReindex.strip e s) (fun l n x ↦ w l n (e x)) α
      (fun l n x ↦ (StateReindex.block e (a l)).velocity n i j x) :=
  uniform_reindex e ha

end StateReindex

end NavierStokes.UniformBlockBounds
