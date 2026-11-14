/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

public import Euler.Analysis.Transport.Flow.L2Transport
public import Euler.Analysis.Lp.PointwiseMultiplier

/-!
# Continuity of composition along a family of volume-preserving maps

Let `Y t` be a continuous family of smooth volume-preserving maps with jointly continuous and
uniformly bounded derivatives, and let `u i t` be continuous paths of `L²` derivative tensors of
fields `g t`. Faà di Bruno writes `Dⁿ (g t ∘ Y t)` as a sum over ordered partitions of `n`, each
term being a bounded pointwise continuous coefficient applied to a pulled-back jet. Dominated
convergence makes each term a continuous path in `L²`, so the derivative tensors of the composition
form a continuous path `tensorPath`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.VolumeSobolevPath

open MeasureTheory Filter Euler.LpPointwiseMultiplier
open scoped Topology ContDiff

/-- The space of `n`-linear maps `(ℝ³)ⁿ → ℝ³`, where `n`-th derivative tensors live. -/
abbrev Tensor (n : ℕ) := ℝ^3 [×n]→L[ℝ] ℝ^3

private local instance (n : ℕ) : NormedAddCommGroup (Tensor n) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (Tensor n) := inferInstance
private local instance (a b : ℕ) : NormedAddCommGroup (Tensor a →L[ℝ] Tensor b) := inferInstance
private local instance (a b : ℕ) : NormedSpace ℝ (Tensor a →L[ℝ] Tensor b) := inferInstance
private local instance (a b : ℕ) : SecondCountableTopologyEither (ℝ^3)
    (Tensor a →L[ℝ] Tensor b) :=
  ⟨Or.inl inferInstance⟩

variable {K : Type*} [TopologicalSpace K]
  (Y : C(K, C(ℝ^3, ℝ^3))) (hmp : ∀ t, MeasurePreserving (Y t) volume volume)
  (u : ∀ i : ℕ, C(K, Lp (Tensor i) 2 (volume : Measure (ℝ^3))))

/-- The `L²` path `t ↦ (u i t) ∘ Y t` of an `i`-th jet pulled back by the maps `Y t`. -/
def pulledJetPath (i : ℕ) : C(K,Lp (Tensor i) 2 (volume : Measure (ℝ^3))) where
  toFun t := Lp.compMeasurePreserving (Y t) (hmp t) (u i t)
  continuous_toFun := (u i).continuous.compMeasurePreservingLp Y.continuous hmp (by norm_num)

/-- The pulled-back jet path is a.e. the `i`-th derivative of `g t` evaluated at `Y t x`. -/
private theorem pulledJetPath_ae (g : K → ℝ^3 → ℝ^3)
    (hu : ∀ i t, (u i t : ℝ^3 → Tensor i) =ᵐ[volume] iteratedFDeriv ℝ i (g t))
    (i : ℕ) (t : K) :
    (pulledJetPath Y hmp u i t : ℝ^3 → Tensor i) =ᵐ[volume]
      fun x ↦ iteratedFDeriv ℝ i (g t) (Y t x) :=
  (Lp.coeFn_compMeasurePreserving (u i t) (hmp t)).trans
    ((hmp t).quasiMeasurePreserving.ae_eq_comp (hu i t))

variable {n : ℕ}

/-- The Faà di Bruno coefficient of an ordered partition `c` of `n`: it feeds the derivatives
of `Y t` at `x` of the part sizes of `c` into a `c.length`-linear map. -/
def partitionCoefficient (c : OrderedFinpartition n) (t : K) (x : ℝ^3) :
    Tensor c.length →L[ℝ] Tensor n :=
  (c.compAlongOrderedFinpartitionL ℝ (ℝ^3) (ℝ^3) (ℝ^3)).flipMultilinear
    (fun i ↦ iteratedFDeriv ℝ (c.partSize i) (Y t) x)

/-- Unfolding `partitionCoefficient`. -/
private theorem partitionCoefficient_apply (c : OrderedFinpartition n) (t : K) (x : ℝ^3)
    (v : Tensor c.length) :
    partitionCoefficient Y c t x v = c.compAlongOrderedFinpartition v
      (fun i ↦ iteratedFDeriv ℝ (c.partSize i) (Y t) x) := rfl

/-- The bound `∏ᵢ D^{|cᵢ|}` for the coefficient of an ordered partition `c`. -/
def partitionBound (D : ℝ) (c : OrderedFinpartition n) : ℝ :=
  ∏ i : Fin c.length, D^(c.partSize i)

variable (D : ℝ) (hD : 0 ≤ D)
  (hJ : ∀ i, 1 ≤ i → i ≤ n →
    Continuous (fun z : K × ℝ^3 ↦ iteratedFDeriv ℝ i (Y z.1) z.2))
  (hB : ∀ i, 1 ≤ i → i ≤ n → ∀ t x, ‖iteratedFDeriv ℝ i (Y t) x‖ ≤ D ^ i)

include hJ in
/-- The partition coefficient is jointly continuous in time and space. -/
private theorem partitionCoefficient_continuous (c : OrderedFinpartition n) :
    Continuous (Function.uncurry (partitionCoefficient Y c)) := by
  exact (c.compAlongOrderedFinpartitionL ℝ (ℝ^3) (ℝ^3) (ℝ^3)).flipMultilinear.cont.comp
    (continuous_pi (fun i ↦ hJ (c.partSize i) (c.partSize_pos i) (c.partSize_le i)))

include hD hB in
/-- The partition coefficient has operator norm at most `partitionBound D c`. -/
theorem partitionCoefficient_bound (c : OrderedFinpartition n) (t : K) (x : ℝ^3) :
    ‖partitionCoefficient Y c t x‖ ≤ partitionBound D c := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.prod_nonneg (fun i _ ↦ pow_nonneg hD _))
  intro v
  rw [partitionCoefficient_apply]
  calc
    _ ≤ ‖v‖ * ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (Y t) x‖ :=
      c.norm_compAlongOrderedFinpartition_le _ _
    _ ≤ ‖v‖ * partitionBound D c := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun i _ ↦ hB (c.partSize i) (c.partSize_pos i) (c.partSize_le i) t x)) (norm_nonneg _)
    _ = _ := mul_comm _ _

variable [FirstCountableTopology K]

/-- The continuous `L²` path of the Faà di Bruno term for one ordered partition. -/
def partitionPath (c : OrderedFinpartition n) :
    C(K,Lp (Tensor n) 2 (volume : Measure (ℝ^3))) where
  toFun t := operator volume (partitionCoefficient Y c t)
    ((partitionCoefficient_continuous Y hJ c).uncurry_left t).aestronglyMeasurable
    (partitionBound D c) (partitionCoefficient_bound Y D hD hB c t)
        (pulledJetPath Y hmp u c.length t)
  continuous_toFun :=
      operator_path_continuous volume (partitionBound D c) (partitionCoefficient Y c)
    (fun t ↦ ((partitionCoefficient_continuous Y hJ c).uncurry_left t).aestronglyMeasurable)
    (fun _ ↦ (partitionCoefficient_continuous Y hJ c).comp (continuous_id.prodMk continuous_const))
    (partitionCoefficient_bound Y D hD hB c) _ (pulledJetPath Y hmp u c.length).continuous

/-- The partition path is a.e. the Faà di Bruno term of the composition. -/
private theorem partitionPath_ae (g : K → ℝ^3 → ℝ^3)
    (hu : ∀ i t, (u i t : ℝ^3 → Tensor i) =ᵐ[volume] iteratedFDeriv ℝ i (g t))
    (c : OrderedFinpartition n) (t : K) :
    (partitionPath Y hmp u D hD hJ hB c t : ℝ^3 → Tensor n) =ᵐ[volume]
      fun x ↦ c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length (g t) (Y t x))
        (fun i ↦ iteratedFDeriv ℝ (c.partSize i) (Y t) x) := by
  have h := operator_ae volume (partitionCoefficient Y c t)
    ((partitionCoefficient_continuous Y hJ c).uncurry_left t).aestronglyMeasurable
    (partitionBound D c) (partitionCoefficient_bound Y D hD hB c t)
        (pulledJetPath Y hmp u c.length t)
  filter_upwards [h,pulledJetPath_ae Y hmp u g hu c.length t] with x hx hy
  exact hx.trans (by rw [hy,partitionCoefficient_apply])

/-- The continuous `L²` path of `n`-th derivative tensors of `g t ∘ Y t`, as a sum over ordered
partitions. -/
@[expose] def tensorPath : C(K,Lp (Tensor n) 2 (volume : Measure (ℝ^3))) :=
  ∑ c : OrderedFinpartition n, partitionPath Y hmp u D hD hJ hB c

/-- `tensorPath` is a.e. the `n`-th derivative of `g t ∘ Y t`. -/
theorem tensorPath_ae (g : K → ℝ^3 → ℝ^3)
    (hg : ∀ t, ContDiff ℝ ∞ (g t)) (hY : ∀ t, ContDiff ℝ ∞ (Y t))
    (hu : ∀ i t, (u i t : ℝ^3 → Tensor i) =ᵐ[volume] iteratedFDeriv ℝ i (g t)) (t : K) :
    (tensorPath Y hmp u D hD hJ hB t : ℝ^3 → Tensor n) =ᵐ[volume]
      iteratedFDeriv ℝ n (g t ∘ Y t) := by
  have hterms : ∀ᵐ x ∂volume, ∀ c : OrderedFinpartition n,
      (partitionPath Y hmp u D hD hJ hB c t) x =
      c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length (g t) (Y t x))
        (fun i ↦ iteratedFDeriv ℝ (c.partSize i) (Y t) x) :=
    ae_all_iff.mpr (fun c ↦ partitionPath_ae Y hmp u D hD hJ hB g hu c t)
  have hsum := Lp.coeFn_finsetSum Finset.univ (fun c : OrderedFinpartition n ↦
    partitionPath Y hmp u D hD hJ hB c t)
  filter_upwards [hterms,hsum] with x hx hs
  simp only [tensorPath,ContinuousMap.sum_apply]
  rw [hs]
  simp only [Finset.sum_apply]
  rw [iteratedFDeriv_comp (i := n) ((hg t).contDiffAt.of_le (show (n : ℕ∞ω) ≤ ∞ by simp))
    ((hY t).contDiffAt.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)) le_rfl]
  simp only [FormalMultilinearSeries.taylorComp,
        FormalMultilinearSeries.compAlongOrderedFinpartition,
    ftaylorSeries]
  exact Finset.sum_congr rfl (fun c _ ↦ hx c)

end Euler.VolumeSobolevPath
