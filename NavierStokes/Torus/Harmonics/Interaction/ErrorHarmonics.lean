/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Bounds.Linear
import NavierStokes.Iteration.Correction.State

/-!
# Explicit harmonic witnesses for the retained error fields

Each retained error field is written as a harmonic block built from the field itself. A real
wave `Re(a e^{ijφ})` becomes the conjugate pair of coefficients `a/2` at `j` and `conj a / 2` at
`-j`, which is conjugate symmetric and band limited by `|j|`. Mean aliases occupy the zeroth
harmonic. The Gaussian error of an excluded slot keeps its carrier, and its block is shown to
evaluate to the error from the angular independence of the data. Blocks with one label add
coefficientwise, keeping band limits and conjugate symmetry, as in the collection of label and
harmonic pairs before Proposition 6.6.

## Main definitions

* `conjugatePair`: the coefficients of the real wave `Re(a e^{ijφ})`.
* `pairedBlock`, `zeroBlock`, `gaussianBlock`: the blocks of the retained error fields.
* `sumBlock`: the coefficientwise sum of blocks with one label.

## Main results

* `pairedBlock_evaluation`: the paired block evaluates to the real waves.
* `gaussianBlock_represents`: the Gaussian block evaluates to the Gaussian error field.
* `sumBlock_band`, `sumBlock_real`, `sumBlock_represents`: sums keep band limits and conjugate
  symmetry and evaluate to the sum of the oscillations.
-/

noncomputable section

namespace NavierStokes.ErrorHarmonics

open Set Filter Function MeasureTheory
open HarmonicFields CorrectionState
open scoped BigOperators ContDiff Topology ComplexConjugate

/-- The coefficients `a/2` at `j` and `conj a / 2` at `-j` of the real wave `Re(a e^{ijφ})`. -/
noncomputable def conjugatePair {D : Type} (j : ℤ) (a : D → ℂ) : Coefficients D := by
  let c : Coefficients D := AddMonoidAlgebra.single j (fun x ↦ a x / 2)
  exact c + conjugateReverse c

/-- The field of a conjugate pair is the real wave. -/
theorem field_conjugatePair {D : Type} (j : ℤ) (a : D → ℂ) (k : ℝ) (Φ : D → ℝ)
    (kp : ℤ) (p : D × ℝ) :
    field (conjugatePair j a) k Φ kp p =
      ((a p.1 * character j (k * Φ p.1 + (kp : ℝ) * p.2)).re : ℂ) := by
  rw [field, conjugatePair, evaluate_add, evaluate_conjugateReverse, evaluate_single,
    Complex.re_eq_add_conj]
  simp only [map_mul, map_div₀, map_ofNat]
  ring

/-- A conjugate pair is conjugate symmetric. -/
theorem conjugatePair_symmetric {D : Type} (j : ℤ) (a : D → ℂ) :
    ConjugateSymmetric (conjugatePair j a) := by
  classical
  intro m x
  let c : Coefficients D := AddMonoidAlgebra.single j (fun x ↦ a x / 2)
  change c (-m) x + conj (c (-(-m)) x) = conj (c m x + conj (c (-m) x))
  simp only [map_add, neg_neg, starRingEnd_self_apply]
  exact add_comm _ _

/-- A conjugate pair at `j` has band limit `|j|`. -/
theorem band_conjugatePair {D : Type} (j : ℤ) (a : D → ℂ) :
    HarmonicFields.BandLimited (conjugatePair j a) j.natAbs := by
  have hc : HarmonicFields.BandLimited
      (AddMonoidAlgebra.single j (fun x ↦ a x / 2) : Coefficients D) j.natAbs := by
    intro m hm
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset hm) ▸ le_rfl
  have hrev {c : Coefficients D} {N : ℕ} (hc : HarmonicFields.BandLimited c N) :
      HarmonicFields.BandLimited (conjugateReverse c) N := by
    intro m hm
    have hn : -m ∈ c.support := by
      by_contra hn
      refine (Finsupp.mem_support_iff.mp hm) (funext fun x ↦ ?_)
      simp only [conjugateReverse_apply, Finsupp.notMem_support_iff.mp hn, Pi.zero_apply, map_zero]
    simpa only [Int.natAbs_neg] using hc (-m) hn
  exact hc.add (hrev hc)

/-- The pressure-free block whose velocity components are the real waves `Re(aᵢ e^{ijφ})`. -/
noncomputable def pairedBlock {D : Type} (j : ℤ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ)
    (kp : ℕ → ℤ) (a : ℕ → D → HarmonicCalculus.ComplexVector) : HarmonicBlock D where
  velocity n i := conjugatePair j (fun x ↦ a n x i)
  pressure _ := 0
  frequency := k
  phase := Φ
  angularFrequency := kp

/-- The paired block evaluates to the real waves. -/
theorem pairedBlock_evaluation {D : Type} (j : ℤ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ)
    (kp : ℕ → ℤ) (a : ℕ → D → HarmonicCalculus.ComplexVector) (n : ℕ) (p : D × ℝ) (i : Fin 3) :
    (pairedBlock j k Φ kp a).oscillation n p i =
      (a n p.1 i * character j (k n * Φ n p.1 + (kp n : ℝ) * p.2)).re := by
  have h := congrArg Complex.re (field_conjugatePair j (fun x ↦ a n x i) (k n) (Φ n) (kp n) p)
  simp only [Complex.ofReal_re] at h
  exact h

/-- The pressure-free block carrying a mean vector in the zeroth harmonic. -/
noncomputable def zeroBlock {D : Type} (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ)
    (a : MeanVector D) : HarmonicBlock D where
  velocity n i := constantCoefficient (fun x ↦ (a n x i : ℂ))
  pressure _ := 0
  frequency := k
  phase := Φ
  angularFrequency := kp

/-- The zero block is conjugate symmetric. -/
theorem zeroBlock_symmetric {D : Type} (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ)
    (a : MeanVector D) (n : ℕ) (i : Fin 3) :
    ConjugateSymmetric ((zeroBlock k Φ kp a).velocity n i) := by
  intro j x
  classical
  by_cases hj : j = 0 <;> simp [zeroBlock, constantCoefficient, hj]

section GaussianErrors

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Independence of the explicit angular coordinate. -/
def AngleIndependent (f : ℕ → D × ℝ → E) : Prop :=
  ∀ n x θ, f n (x, θ) = f n (x, 0)

/-- The retained Gaussian term as the real part of its carrier field. -/
noncomputable def gaussianField (d : LinearWaveBounds.GraphDirections (D × ℝ))
    (ψ : ℕ → D × ℝ → ℝ) (a source : ℕ → D × ℝ → HarmonicCalculus.ComplexVector)
    (j : ℤ) (k : ℕ → ℝ) (Ψ : ℕ → D × ℝ → ℝ) : Oscillation D :=
  fun n p i ↦ (HarmonicCalculus.vectorMode (k n * (j : ℝ)) (Ψ n)
    (LinearWaveBounds.excludedSlotError d ψ a source n) p i).re

/-- The paired block of the excluded-slot error at angle zero. -/
noncomputable def gaussianBlock (d : LinearWaveBounds.GraphDirections (D × ℝ))
    (ψ : ℕ → D × ℝ → ℝ) (a source : ℕ → D × ℝ → HarmonicCalculus.ComplexVector)
    (j : ℤ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) : HarmonicBlock D :=
  pairedBlock j k Φ kp (fun n x ↦ LinearWaveBounds.excludedSlotError d ψ a source n (x, 0))

/-- The Gaussian block has band limit `|j|`. -/
theorem gaussianBlock_band (d : LinearWaveBounds.GraphDirections (D × ℝ))
    (ψ : ℕ → D × ℝ → ℝ) (a source : ℕ → D × ℝ → HarmonicCalculus.ComplexVector)
    (j : ℤ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) :
    HarmonicBlock.BandLimited (gaussianBlock d ψ a source j k Φ kp) j.natAbs := by
  refine ⟨fun n i ↦ band_conjugatePair j _, ?_⟩
  intro n l hl
  simp [gaussianBlock, pairedBlock] at hl

/-- The Gaussian block evaluates to the Gaussian error field. The proof uses only the angular
independence of the data, which passes to the fast derivative and so to the excluded-slot error,
and the phase identity `kΨ = kΦ + kp θ`. -/
theorem gaussianBlock_represents (d : LinearWaveBounds.GraphDirections (D × ℝ))
    {ψ : ℕ → D × ℝ → ℝ} {a source : ℕ → D × ℝ → HarmonicCalculus.ComplexVector}
    (j : ℤ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (Ψ : ℕ → D × ℝ → ℝ) (kp : ℕ → ℤ)
    (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψa : AngleIndependent ψ)
    (ha : AngleIndependent a) (hs : AngleIndependent source)
    (hphase : ∀ n x θ, k n * Ψ n (x, θ) = k n * Φ n x + (kp n : ℝ) * θ) :
    (gaussianBlock d ψ a source j k Φ kp).oscillation = gaussianField d ψ a source j k Ψ := by
  funext n p i
  change (pairedBlock j k Φ kp _).oscillation n p i = _
  rw [pairedBlock_evaluation]
  change (LinearWaveBounds.excludedSlotError d ψ a source n (p.1, 0) i *
    character j (k n * Φ n p.1 + (kp n : ℝ) * p.2)).re =
      (LinearWaveBounds.excludedSlotError d ψ a source n p i * HarmonicCalculus.carrier
        (k n * (j : ℝ)) (Ψ n) p).re
  have hD : AngleIndependent (d.fastDerivative ψ) := by
    intro n x θ
    let q : D → ℝ := fun y ↦ ψ n (y, 0)
    let L : D × ℝ →L[ℝ] D := ContinuousLinearMap.fst ℝ D ℝ
    have hq : ContDiff ℝ ∞ q := (hψ n).comp (contDiff_id.prodMk contDiff_const)
    have he : ψ n = q ∘ L := funext (fun p ↦ hψa n p.1 p.2)
    have hd (t : ℝ) := (((hq.differentiable (by simp)) x).hasFDerivAt).comp (x, t) L.hasFDerivAt
    simp only [LinearWaveBounds.GraphDirections.fastDerivative,
        LinearWaveBounds.GraphDirections.fastField,
      HarmonicCalculus.along, he, (hd θ).fderiv, (hd 0).fderiv]
  rw [← character_eq_carrier j (k n) (Ψ n) p, hphase n p.1 p.2]
  simp only [LinearWaveBounds.excludedSlotError, hD n p.1 p.2, hψa n p.1 p.2, ha n p.1 p.2,
    hs n p.1 p.2]

end GaussianErrors

/-- Conjugacy is kept for both velocity and pressure coefficients. -/
def RealBlock {D : Type} (b : HarmonicBlock D) : Prop :=
  (∀ n i, ConjugateSymmetric (b.velocity n i)) ∧ ∀ n, ConjugateSymmetric (b.pressure n)

/-- Accumulation is coefficient addition within one fixed label. Distinct
labels are left distinct even if their numerical carriers coincide. -/
noncomputable def sumBlock {D ι : Type} (s : Finset ι)
    (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) (b : ι → HarmonicBlock D) :
    HarmonicBlock D where
  velocity n i := ∑ l ∈ s, (b l).velocity n i
  pressure n := ∑ l ∈ s, (b l).pressure n
  frequency := k
  phase := Φ
  angularFrequency := kp

/-- The sum block keeps a common band limit. -/
theorem sumBlock_band {D ι : Type} (s : Finset ι)
    (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) (b : ι → HarmonicBlock D)
    (N : ℕ) (hb : ∀ l ∈ s, HarmonicBlock.BandLimited (b l) N) :
    HarmonicBlock.BandLimited (sumBlock s k Φ kp b) N := by
  have h (a : ι → Coefficients D) (ha : ∀ l ∈ s, HarmonicFields.BandLimited (a l) N) :
      HarmonicFields.BandLimited (∑ l ∈ s, a l) N :=
    Finset.sum_induction _ (HarmonicFields.BandLimited · N) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      (by simp [HarmonicFields.BandLimited]) ha
  exact ⟨fun n i ↦ h _ fun l hl ↦ (hb l hl).1 n i, fun n ↦ h _ fun l hl ↦ (hb l hl).2 n⟩

/-- The sum of real blocks is real. -/
theorem sumBlock_real {D ι : Type} (s : Finset ι)
    (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) (b : ι → HarmonicBlock D)
    (hb : ∀ l ∈ s, RealBlock (b l)) : RealBlock (sumBlock s k Φ kp b) := by
  have h (a : ι → Coefficients D) (ha : ∀ l ∈ s, ConjugateSymmetric (a l)) :
      ConjugateSymmetric (∑ l ∈ s, a l) := by
    refine Finset.sum_induction _ ConjugateSymmetric (fun a b ha hb j x ↦ ?_)
      (fun j x ↦ by simp) ha
    change a (-j) x + b (-j) x = conj (a j x + b j x)
    rw [map_add, ha j x, hb j x]
  exact ⟨fun n i ↦ h _ fun l hl ↦ (hb l hl).1 n i, fun n ↦ h _ fun l hl ↦ (hb l hl).2 n⟩

/-- The sum block evaluates to the sum of the oscillations when all blocks share the label data. -/
theorem sumBlock_represents {D ι : Type} (s : Finset ι)
    (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ) (b : ι → HarmonicBlock D)
    (hk : ∀ l ∈ s, (b l).frequency = k) (hΦ : ∀ l ∈ s, (b l).phase = Φ)
    (hkp : ∀ l ∈ s, (b l).angularFrequency = kp) :
    (sumBlock s k Φ kp b).oscillation = ∑ l ∈ s, (b l).oscillation := by
  classical
  funext n p i
  simp only [HarmonicBlock.oscillation, sumBlock, field, evaluate_eq_hom, map_sum,
    Finset.sum_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [hk l hl, hΦ l hl, hkp l hl]

end NavierStokes.ErrorHarmonics
