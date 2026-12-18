/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import AffineCore.Gauge.Statement.TimeRegularity.Transfer
import AffineCore.Design.Statement.Protocol.Mat2
import AffineCore.Gauge.Framework.Ladder.Planar
public import AffineCore.Framework.ODE.Stage1Basics
import CAS.CEGA
import PDE.Analysis.Normed.PiLp.CoordinateProjection

/-!
# Rules for `Π`-control

`IsPiControlled C n t₁ T f S P` (in `AffineCore.Gauge.Statement.Ladders`) says that `f` is smooth on
`[t₁, T)`, bounded by `S`, and that its derivatives of order `k ≤ n` are at most `C_k P^k S`: each
time derivative costs a factor `P`, the gauge of Theorem A. The control is monotone in the envelope
`C_k P^k S` and is preserved by sums, negation, scalar multiples, finite sums, contractive linear
maps, contractive bilinear maps with the Leibniz convolution `convSeq` of the constants (`piBilin`,
and its instances for outer products, scalar products and products) and coordinates, and the
derivative of a controlled function is controlled with the shifted constants (`piOfDerivShift`).
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace AffineCore.Ladders

open BoussinesqBlowup TimeRegularity

/-- A `Π`-controlled function is `C^m` within `[t₁, T)` for every `m`. -/
private theorem IsPiControlled.piContDiffWithinAt {C : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {S P : ℝ}
    (hf : IsPiControlled C n t₁ T f S P) (m : ℕ) {t : ℝ} (ht : t ∈ Ico t₁ T) :
    ContDiffWithinAt ℝ m f (Ico t₁ T) t :=
  (hf.1 t ht).of_le (by exact_mod_cast le_top)

/-- Control passes to a larger envelope `C'_k P'^k S'`. -/
theorem IsPiControlled.piMonoEnvelope {C C' : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {S S' P P' : ℝ} (hf : IsPiControlled C n t₁ T f S P)
    (h : ∀ k : ℕ, k ≤ n → C k * P ^ k * S ≤ C' k * P' ^ k * S') :
    IsPiControlled C' n t₁ T f S' P' :=
  ⟨hf.1, fun k hk t ht ↦ (hf.2 k hk t ht).trans (h k hk)⟩

/-- Control passes to a lower order. -/
theorem IsPiControlled.piOfLe {C : ℕ → ℝ} {n n' : ℕ} {t₁ T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {S P : ℝ} (hf : IsPiControlled C n t₁ T f S P)
    (hn : n' ≤ n) : IsPiControlled C n' t₁ T f S P :=
  ⟨hf.1, fun k hk t ht ↦ hf.2 k (hk.trans hn) t ht⟩

/-- Control transfers along functions equal on `[t₁, T)`. -/
theorem IsPiControlled.piCongr {C : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} {S P : ℝ} (hf : IsPiControlled C n t₁ T f S P)
    (hfg : EqOn g f (Ico t₁ T)) : IsPiControlled C n t₁ T g S P := by
  refine ⟨hf.1.congr hfg, fun k hk t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr hfg ht]
  exact hf.2 k hk t ht

/-- Sums: if `C₁_k S₁ + C₂_k S₂ ≤ C_k S`, the sum is controlled with constants `C` and size `S`. -/
theorem IsPiControlled.piAdd {C₁ C₂ C : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} {S₁ S₂ S P : ℝ} (hP : 0 ≤ P)
    (hf : IsPiControlled C₁ n t₁ T f S₁ P) (hg : IsPiControlled C₂ n t₁ T g S₂ P)
    (h : ∀ k : ℕ, k ≤ n → C₁ k * S₁ + C₂ k * S₂ ≤ C k * S) :
    IsPiControlled C n t₁ T (fun t ↦ f t + g t) S P := by
  refine ⟨hf.1.add hg.1, fun k hk t ht ↦ ?_⟩
  rw [iteratedDerivWithin_fun_add ht (uniqueDiffOn_Ico t₁ T)
      (IsPiControlled.piContDiffWithinAt hf k ht)
    (IsPiControlled.piContDiffWithinAt hg k ht)]
  have h1 := hf.2 k hk t ht
  have h2 := hg.2 k hk t ht
  have hPk : 0 ≤ P ^ k := pow_nonneg hP k
  calc ‖iteratedDerivWithin k f (Ico t₁ T) t + iteratedDerivWithin k g (Ico t₁ T) t‖
      ≤ C₁ k * P ^ k * S₁ + C₂ k * P ^ k * S₂ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = (C₁ k * S₁ + C₂ k * S₂) * P ^ k := by ring
    _ ≤ (C k * S) * P ^ k := mul_le_mul_of_nonneg_right (h k hk) hPk
    _ = C k * P ^ k * S := by ring

/-- Negatives are controlled with the same constants. -/
theorem IsPiControlled.piNeg {C : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {S P : ℝ} (hf : IsPiControlled C n t₁ T f S P) :
    IsPiControlled C n t₁ T (fun t ↦ -f t) S P := by
  refine ⟨hf.1.neg, fun k hk t ht ↦ ?_⟩
  rw [iteratedDerivWithin_fun_neg, norm_neg]
  exact hf.2 k hk t ht

/-- Scalar multiples are controlled with size `|c| S`. -/
theorem IsPiControlled.piConstSmul {C : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {S P : ℝ}
    (hf : IsPiControlled C n t₁ T f S P) (c : ℝ) :
    IsPiControlled C n t₁ T (fun t ↦ c • f t) (|c| * S) P := by
  refine ⟨hf.1.const_smul c, fun k hk t ht ↦ ?_⟩
  rw [iteratedDerivWithin_fun_const_smul_field, norm_smul, Real.norm_eq_abs]
  calc |c| * ‖iteratedDerivWithin k f (Ico t₁ T) t‖ ≤ |c| * (C k * P ^ k * S) :=
        mul_le_mul_of_nonneg_left (hf.2 k hk t ht) (abs_nonneg c)
    _ = C k * P ^ k * (|c| * S) := by ring

/-- Finite sums with common constants are controlled with the summed sizes. -/
theorem IsPiControlled.piSum {C : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) {fs : ι → ℝ → E} {Ss : ι → ℝ} {P : ℝ}
    (hP : 0 ≤ P) (h : ∀ i ∈ s, IsPiControlled C n t₁ T (fs i) (Ss i) P) :
    IsPiControlled C n t₁ T (fun t ↦ ∑ i ∈ s, fs i t) (∑ i ∈ s, Ss i) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, fun k _ t _ ↦ ?_⟩
    · simp only [Finset.sum_empty]
      exact contDiffOn_const
    · simp only [Finset.sum_empty]
      rw [iteratedDerivWithin_const]
      split_ifs <;> simp
  | insert a s ha ih =>
    have hrest := ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    have hfirst := h a (Finset.mem_insert_self a s)
    have := IsPiControlled.piAdd (C := C) (S := Ss a + ∑ i ∈ s, Ss i) hP hfirst hrest
      (fun k _ ↦ by ring_nf; exact le_rfl)
    simpa only [Finset.sum_insert ha] using this

/-- Control passes to larger nonnegative constants, a lower order and a larger size. -/
theorem IsPiControlled.piMono {C C' : ℕ → ℝ} {n n' : ℕ} {t₁ T : ℝ} {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {S S' P : ℝ} (h : IsPiControlled C n t₁ T f S P)
    (hn : n' ≤ n) (hC : ∀ k, k ≤ n' → C k ≤ C' k) (hC' : ∀ k, k ≤ n' → 0 ≤ C' k) (hP : 0 ≤ P)
    (hS : 0 ≤ S) (hSS : S ≤ S') : IsPiControlled C' n' t₁ T f S' P :=
  IsPiControlled.piMonoEnvelope (IsPiControlled.piOfLe h hn) fun k hk ↦
    mul_le_mul (mul_le_mul_of_nonneg_right (hC k hk) (pow_nonneg hP k)) hSS hS
      (mul_nonneg (hC' k hk) (pow_nonneg hP k))

/-- Sums with common constants are controlled with the added sizes. -/
theorem IsPiControlled.piAddSame {C : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} {Sf Sg P : ℝ} (hP : 0 ≤ P)
    (hf : IsPiControlled C n t₁ T f Sf P) (hg : IsPiControlled C n t₁ T g Sg P) :
    IsPiControlled C n t₁ T (fun t ↦ f t + g t) (Sf + Sg) P :=
  IsPiControlled.piAdd hP hf hg fun k _ ↦ by rw [mul_add]

/-- Derivatives within `[t₁, T)` commute with continuous linear maps. -/
private theorem PiControlAux.iteratedDerivWithin_clm {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {t₁ T : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ico t₁ T)) (k : ℕ) {t : ℝ} (ht : t ∈ Ico t₁ T) :
    iteratedDerivWithin k (fun s ↦ L (f s)) (Ico t₁ T) t =
      L (iteratedDerivWithin k f (Ico t₁ T) t) := by
  have hcomp : (fun s ↦ L (f s)) = L ∘ f := rfl
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedDerivWithin_eq_iteratedFDerivWithin, hcomp,
    L.iteratedFDerivWithin_comp_left (hf t ht) (uniqueDiffOn_Ico t₁ T) ht
      (by exact_mod_cast le_top)]
  rfl

/-- Images under linear maps of norm at most one are controlled with the same constants and size. -/
theorem IsPiControlled.piClm {C : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    {f : ℝ → E} {S P : ℝ} (h : IsPiControlled C n t₁ T f S P) :
    IsPiControlled C n t₁ T (fun t ↦ L (f t)) S P := by
  refine ⟨L.contDiff.comp_contDiffOn h.1, fun k hk t ht ↦ ?_⟩
  rw [PiControlAux.iteratedDerivWithin_clm L h.1 k ht]
  exact (L.le_of_opNorm_le_of_le hL le_rfl).trans (by rw [one_mul]; exact h.2 k hk t ht)

/-- A controlled real function times a vector of length at most one is controlled. -/
theorem IsPiControlled.piSmulConst {C : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : E) (hv : ‖v‖ ≤ 1) {f : ℝ → ℝ} {S P : ℝ}
    (h : IsPiControlled C n t₁ T f S P) : IsPiControlled C n t₁ T (fun t ↦ f t • v) S P := by
  have hL : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight v‖ ≤ 1 := by cas
  exact IsPiControlled.piClm ((ContinuousLinearMap.id ℝ ℝ).smulRight v) hL h

/-- Bilinear maps of norm at most one: the image of two controlled functions is controlled with the
convolution constants `convSeq C C'` and size `S_f S_g`. -/
theorem IsPiControlled.piBilin {C C' : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {E F G : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G) (hB : ‖B‖ ≤ 1) {f : ℝ → E} {g : ℝ → F}
    {Sf Sg P : ℝ} (hf : IsPiControlled C n t₁ T f Sf P) (hg : IsPiControlled C' n t₁ T g Sg P) :
    IsPiControlled (convSeq C C') n t₁ T (fun t ↦ B (f t) (g t)) (Sf * Sg) P := by
  obtain ⟨hfs, hfb⟩ := hf
  obtain ⟨hgs, hgb⟩ := hg
  refine ⟨B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hfs.prodMk hgs), fun k hk t ht ↦ ?_⟩
  have hLeib :
      ‖iteratedDerivWithin k (fun t ↦ B (f t) (g t)) (Ico t₁ T) t‖ ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedDerivWithin i f (Ico t₁ T) t‖ * ‖iteratedDerivWithin (k - i) g
            (Ico t₁ T) t‖ := by
    have h := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one (n := k) hfs hgs
      (uniqueDiffOn_Ico t₁ T) ht (by exact_mod_cast le_top) hB
    simpa only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] using h
  refine hLeib.trans ?_
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedDerivWithin i f (Ico t₁ T) t‖ * ‖iteratedDerivWithin (k - i) g (Ico t₁ T) t‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          (C i * P ^ i * Sf) * (C' (k - i) * P ^ (k - i) * Sg) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := Finset.mem_range_succ_iff.mp hi
        have hf' := hfb i (hik.trans hk) t ht
        have hg' := hgb (k - i) ((Nat.sub_le k i).trans hk) t ht
        have hfg := mul_le_mul hf' hg' (norm_nonneg _) ((norm_nonneg _).trans hf')
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left hfg (Nat.cast_nonneg _)
    _ = convSeq C C' k * P ^ k * (Sf * Sg) := by
        unfold convSeq
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Finset.mem_range_succ_iff.mp hi
        have hP : P ^ i * P ^ (k - i) = P ^ k := by
          rw [← pow_add, Nat.add_sub_cancel' hik]
        rw [← hP]
        ring

/-- Derivatives of controlled functions: if `ψ' = ψd` and `‖ψ^(k)‖ ≤ C_k P^k` for `1 ≤ k ≤ n + 1`,
then `ψd` is controlled with the shifted constants and size `P`. -/
theorem IsPiControlled.piOfDerivShift {C : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {ψ ψd : ℝ → ℝ} {P : ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ico t₁ T))
    (hd : ∀ t ∈ Ico t₁ T, HasDerivWithinAt ψ (ψd t) (Ico t₁ T) t)
    (hb : ∀ k, 1 ≤ k → k ≤ n + 1 →
      ∀ t ∈ Ico t₁ T, ‖iteratedDerivWithin k ψ (Ico t₁ T) t‖ ≤ C k * P ^ k) :
    IsPiControlled (fun k ↦ C (k + 1)) n t₁ T ψd P P := by
  have heq : EqOn ψd (derivWithin ψ (Ico t₁ T)) (Ico t₁ T) := fun t ht ↦
    ((hd t ht).derivWithin (uniqueDiffOn_Ico t₁ T t ht)).symm
  have hsm : ContDiffOn ℝ ∞ ψd (Ico t₁ T) :=
    (hψ.derivWithin (uniqueDiffOn_Ico t₁ T) (by exact_mod_cast le_top)).congr heq
  refine ⟨hsm, fun k hk t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr heq ht, ← iteratedDerivWithin_succ']
  calc ‖iteratedDerivWithin (k + 1) ψ (Ico t₁ T) t‖ ≤ C (k + 1) * P ^ (k + 1) :=
        hb (k + 1) (Nat.succ_pos k) (Nat.succ_le_succ hk) t ht
    _ = C (k + 1) * P ^ k * P := by ring

/-- Continuous linear maps from the plane to `Mat2` form a normed group. -/
instance PiControlAux.instNormedAddCommGroupPlaneToMat2 : NormedAddCommGroup (R2 →L[ℝ] Mat2) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Continuous linear maps from the plane to `Mat2` form a normed space. -/
instance PiControlAux.instNormedSpacePlaneToMat2 : NormedSpace ℝ (R2 →L[ℝ] Mat2) :=
  ContinuousLinearMap.toNormedSpace

/-- The outer product as a continuous bilinear map. -/
def PiControlAux.outerCLM : R2 →L[ℝ] R2 →L[ℝ] Mat2 :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ R2 R2).comp (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)).flip

/-- `outerCLM u v = u ⊗ v`. -/
private theorem PiControlAux.outerCLM_apply (u v : R2) :
    PiControlAux.outerCLM u v = Mat2.outer u v := by
  rfl

/-- The outer product map has norm at most one. -/
private theorem PiControlAux.norm_outerCLM_le : ‖PiControlAux.outerCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [PiControlAux.outerCLM_apply, Planar.norm_outer, one_mul]

/-- Outer products of controlled vectors are controlled with the convolution constants. -/
theorem IsPiControlled.piOuter {C C' : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {u v : ℝ → R2} {Su Sv P : ℝ}
    (hu : IsPiControlled C n t₁ T u Su P) (hv : IsPiControlled C' n t₁ T v Sv P) :
    IsPiControlled (convSeq C C') n t₁ T (fun t ↦ Mat2.outer (u t) (v t)) (Su * Sv) P := by
  have h := IsPiControlled.piBilin PiControlAux.outerCLM PiControlAux.norm_outerCLM_le hu hv
  simpa only [PiControlAux.outerCLM_apply] using h

/-- Scalar products of controlled functions are controlled with the convolution constants. -/
theorem IsPiControlled.piSmul {C C' : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ℝ} {g : ℝ → E} {Sf Sg P : ℝ}
    (hf : IsPiControlled C n t₁ T f Sf P) (hg : IsPiControlled C' n t₁ T g Sg P) :
    IsPiControlled (convSeq C C') n t₁ T (fun t ↦ f t • g t) (Sf * Sg) P := by
  have h := IsPiControlled.piBilin (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
    ContinuousLinearMap.opNorm_lsmul_le hf hg
  simpa only [ContinuousLinearMap.lsmul_apply] using h

/-- Products of controlled real functions are controlled with the convolution constants. -/
theorem IsPiControlled.piMul {C C' : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {f g : ℝ → ℝ} {Sf Sg P : ℝ}
    (hf : IsPiControlled C n t₁ T f Sf P) (hg : IsPiControlled C' n t₁ T g Sg P) :
    IsPiControlled (convSeq C C') n t₁ T (fun t ↦ f t * g t) (Sf * Sg) P := by
  have h := IsPiControlled.piBilin (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hf hg
  simpa only [ContinuousLinearMap.mul_apply'] using h

/-- Coordinates of a controlled plane vector are controlled. -/
theorem IsPiControlled.piCoord {C : ℕ → ℝ} {n : ℕ} {t₁ T : ℝ} {f : ℝ → R2} {S P : ℝ} (i : Fin 2)
    (h : IsPiControlled C n t₁ T f S P) : IsPiControlled C n t₁ T (fun t ↦ (f t) i) S P :=
  IsPiControlled.piClm (EuclideanSpace.proj i : R2 →L[ℝ] ℝ)
    (PiLp.norm_proj_le i : ‖(EuclideanSpace.proj i : R2 →L[ℝ] ℝ)‖ ≤ 1) h

end AffineCore.Ladders
