/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Uniqueness.ClassicalWeak
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PDE.FDeriv.PartialDeriv.Support

import AffineCore.Assembly.Proofs.LipschitzFieldFacts
public import AffineCore.Assembly.Statement.Uniqueness
import BoussinesqBlowup.Uniqueness.LipschitzSolutions.LipschitzFields

/-!
# Solutions in `InXClass` are in the Lipschitz class

A pair `(ϑ, v)` in `InXClass τ` that solves the weak formulation `SolvesX` with a continuous
velocity force lies in `InLipschitzClass 1 τ`, and it takes its initial data whenever these are
continuous (`XClassSubLipschitzClass.proof`). The proof turns the almost everywhere gradient
bounds into Lipschitz bounds (Lemma 7.4 (a)), the weak divergence into `div v = 0` almost
everywhere, the `L²` convergence at `t = 0` into equality of the traces, and the weak momentum
equation with a pressure into its divergence-free test form.
-/

public section

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace Assembly

namespace XClassSubLipschitzClass

open PDE

/-- The first component of a locally Lipschitz map is locally Lipschitz. -/
private theorem locLipFst {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β]
    [PseudoEMetricSpace γ] {s : Set α} {f : α → β × γ} (hf : LocallyLipschitzOn s f) :
    LocallyLipschitzOn s (fun a ↦ (f a).1) :=
  locallyLipschitzOn_iff_restrict.2
    (LipschitzWith.prod_fst.locallyLipschitz.comp (locallyLipschitzOn_iff_restrict.1 hf))

/-- The second component of a locally Lipschitz map is locally Lipschitz. -/
private theorem locLipSnd {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β]
    [PseudoEMetricSpace γ] {s : Set α} {f : α → β × γ} (hf : LocallyLipschitzOn s f) :
    LocallyLipschitzOn s (fun a ↦ (f a).2) :=
  locallyLipschitzOn_iff_restrict.2
    (LipschitzWith.prod_snd.locallyLipschitz.comp (locallyLipschitzOn_iff_restrict.1 hf))

/-- A joint almost everywhere bound on the gradients of `ϑ` and `v` gives a nonnegative `L` bounding
each. -/
private theorem gradSplit {τ : ℝ} {ϑ : ℝ → R2 → ℝ} {v : ℝ → R2 → R2}
    (h : ∃ L : ℝ, ∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 τ ×ˢ univ)),
      ‖fderiv ℝ (ϑ z.1) z.2‖ ≤ L ∧ ‖fderiv ℝ (v z.1) z.2‖ ≤ L) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 τ ×ˢ univ)), ‖fderiv ℝ (ϑ z.1) z.2‖ ≤ L) ∧
      (∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 τ ×ˢ univ)), ‖fderiv ℝ (v z.1) z.2‖ ≤ L) := by
  obtain ⟨L, hL⟩ := h
  exact ⟨max L 0, le_max_right _ _, hL.mono fun z hz ↦ hz.1.trans (le_max_left _ _),
    hL.mono fun z hz ↦ hz.2.trans (le_max_left _ _)⟩

/-- A joint energy bound on `ϑ` and `v` gives separate `L²` bounds for almost every time. -/
private theorem energySplit {τ : ℝ} {ϑ : ℝ → R2 → ℝ} {v : ℝ → R2 → R2}
    (h : ∃ M : ℝ, ∀ᵐ t : ℝ ∂(volume.restrict (Icc 0 τ)),
      MemLp (ϑ t) 2 (volume : Measure R2) ∧ MemLp (v t) 2 (volume : Measure R2) ∧
        (eLpNorm (ϑ t) 2 (volume : Measure R2)).toReal
          + (eLpNorm (v t) 2 (volume : Measure R2)).toReal ≤ M) :
    ∃ M : ℝ,
      (∀ᵐ t : ℝ ∂(volume.restrict (Icc 0 τ)),
        MemLp (ϑ t) 2 (volume : Measure R2) ∧ (eLpNorm (ϑ t) 2 (volume : Measure R2)).toReal ≤ M) ∧
      (∀ᵐ t : ℝ ∂(volume.restrict (Icc 0 τ)),
        MemLp (v t) 2 (volume : Measure R2) ∧
        (eLpNorm (v t) 2 (volume : Measure R2)).toReal ≤ M) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, hM.mono fun t ht ↦ ⟨ht.1, ?_⟩, hM.mono fun t ht ↦ ⟨ht.2.1, ?_⟩⟩
  · linarith [ht.2.2, ENNReal.toReal_nonneg (a := eLpNorm (v t) 2 (volume : Measure R2))]
  · linarith [ht.2.2, ENNReal.toReal_nonneg (a := eLpNorm (ϑ t) 2 (volume : Measure R2))]

/-- A Lipschitz field that is weakly divergence free has `div V = 0` almost everywhere. -/
private theorem divFreeOfWeak {V : R2 → R2} {K : NNReal} (hV : LipschitzWith K V)
    (hweak : ∀ φ : R2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ((V x) 0 * pd 0 φ x + (V x) 1 * pd 1 φ x) = 0) :
    ∀ᵐ x ∂(volume : Measure R2), div2 V x = 0 := by
  have hVi : ∀ i : Fin 2, LipschitzWith K (fun y ↦ (V y) i) :=
    fun i ↦ SolutionConstruction.uniqueness_lipschitz_auxCompLip V hV i
  have hVc : ∀ i : Fin 2, Continuous (fun y ↦ (V y) i) := fun i ↦ (hVi i).continuous
  have hmeas : ∀ i : Fin 2, Measurable (fun x ↦ pd i (fun y ↦ (V y) i) x) := fun i ↦ by
    unfold pd; exact measurable_fderiv_apply_const ℝ (fun y ↦ (V y) i) (e i)
  have hbd : ∀ i : Fin 2, ∀ x, ‖pd i (fun y ↦ (V y) i) x‖ ≤ K := fun i x ↦ by
    rw [Real.norm_eq_abs]; exact SolutionConstruction.uniqueness_lipschitz_auxPdBoundV V hV x i i
  have hdm : Measurable (div2 V) := by unfold div2; exact (hmeas 0).add (hmeas 1)
  have hdb : ∀ x, ‖div2 V x‖ ≤ (K : ℝ) + K := fun x ↦
    (norm_add_le _ _).trans (add_le_add (hbd 0 x) (hbd 1 x))
  have hli : LocallyIntegrable (div2 V) (volume : Measure R2) :=
    (memLp_top_of_bound hdm.aestronglyMeasurable ((K : ℝ) + K)
      (Eventually.of_forall hdb)).locallyIntegrable le_top
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hli fun φ hφ hcφ ↦ ?_
  obtain ⟨D, hD⟩ := hφ.lipschitzWith_of_hasCompactSupport hcφ (by simp)
  have hpdφ : ∀ i : Fin 2, Continuous (pd i φ) ∧ HasCompactSupport (pd i φ) := fun i ↦
    ⟨(contDiff_top_partialDeriv (i := i) hφ).continuous, (HasCompactSupport.partialDeriv hcφ i)⟩
  have hibp : ∀ i : Fin 2, ∫ x, pd i (fun y ↦ (V y) i) x * φ x = -∫ x, (V x) i * pd i φ x :=
    fun i ↦ SolutionConstruction.uniq_transport_zero_aux3 _ _ _ _ (hVi i) hD hcφ i
  have hint1 : ∀ i : Fin 2, Integrable (fun x ↦ pd i (fun y ↦ (V y) i) x * φ x) := fun i ↦
    Integrable.bdd_mul (hφ.continuous.integrable_of_hasCompactSupport hcφ)
      (hmeas i).aestronglyMeasurable (Eventually.of_forall (hbd i))
  have hint2 : ∀ i : Fin 2, Integrable (fun x ↦ (V x) i * pd i φ x) := fun i ↦
    ((hVc i).mul (hpdφ i).1).integrable_of_hasCompactSupport (hpdφ i).2.mul_left
  calc ∫ x, φ x • div2 V x
      = ∫ x, (pd 0 (fun y ↦ (V y) 0) x * φ x + pd 1 (fun y ↦ (V y) 1) x * φ x) := by
        congr 1; funext x; simp only [div2, smul_eq_mul]; ring
    _ = -∫ x, ((V x) 0 * pd 0 φ x + (V x) 1 * pd 1 φ x) := by
        rw [integral_add (hint1 0) (hint1 1), hibp 0, hibp 1, integral_add (hint2 0) (hint2 1)]
        ring
    _ = 0 := by rw [hweak φ hφ hcφ, neg_zero]

/-- A continuous family that converges in `L²` to a continuous `g₀` as `t → 0⁺` has `g 0 = g₀`. -/
private theorem traceEq {E : Type*} [NormedAddCommGroup E] {τ : ℝ} (hτ : 0 < τ)
    {g : ℝ → R2 → E}
    {g₀ : R2 → E} (hg : ContinuousOn (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc 0 τ ×ˢ univ))
    (hg₀ : Continuous g₀)
    (hlim : Tendsto (fun t : ℝ ↦ eLpNorm (g t - g₀) 2 (volume : Measure R2)) (𝓝[>] 0) (𝓝 0)) :
    g 0 = g₀ := by
  obtain ⟨s, hs⟩ := Filter.exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs (Ioo_mem_nhdsGT hτ))
  set s' : ℕ → ℝ := fun n ↦ s (n + N)
  have hs' : Tendsto s' atTop (𝓝[>] 0) := hs.comp (tendsto_add_atTop_nat N)
  have hs'mem : ∀ n, s' n ∈ Icc 0 τ := fun n ↦
    Ioo_subset_Icc_self (hN (n + N) (Nat.le_add_left N n))
  have hsec : ∀ t ∈ Icc 0 τ, Continuous (g t) := fun t ht ↦
    hg.comp_continuous (Continuous.prodMk_right t) fun x ↦ ⟨ht, mem_univ x⟩
  have hinm : TendstoInMeasure (volume : Measure R2) (fun n ↦ g (s' n)) atTop g₀ :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hlim.comp hs')
  obtain ⟨ns, hns, hae⟩ := hinm.exists_seq_tendsto_ae
  have h0τ : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.le⟩
  have hpt : ∀ x : R2, Tendsto (fun i ↦ g (s' (ns i)) x) atTop (𝓝 (g 0 x)) := by
    intro x
    have hcw : ContinuousWithinAt (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc 0 τ ×ˢ univ) (0, x) :=
      hg (0, x) ⟨h0τ, mem_univ x⟩
    have hseq : Tendsto (fun i ↦ ((s' (ns i), x) : ℝ × R2)) atTop
        (𝓝[Icc 0 τ ×ˢ univ] ((0 : ℝ), x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun i ↦ ⟨hs'mem _, mem_univ x⟩⟩
      have h1 : Tendsto (fun i ↦ s' (ns i)) atTop (𝓝 0) :=
        (hs'.comp hns.tendsto_atTop).mono_right nhdsWithin_le_nhds
      exact h1.prodMk_nhds tendsto_const_nhds
    exact hcw.tendsto.comp hseq
  have hae' : ∀ᵐ x ∂(volume : Measure R2), g 0 x = g₀ x :=
    hae.mono fun x hx ↦ tendsto_nhds_unique (hpt x) hx
  exact ((hsec 0 h0τ).ae_eq_iff_eq volume hg₀).1 hae'

/-- The weak momentum equation of `InXClassX2` against divergence-free test fields, where the
pressure term drops out. -/
private theorem weakMomentum {τ : ℝ} (hτ : 0 < τ) {ϑ : ℝ → R2 → ℝ}
    {v fu : ℝ → R2 → R2} {K : NNReal}
    (hcϑ : ContinuousOn (fun z : ℝ × R2 ↦ ϑ z.1 z.2) (Icc 0 τ ×ˢ univ))
    (hcv : ContinuousOn (fun z : ℝ × R2 ↦ v z.1 z.2) (Icc 0 τ ×ˢ univ))
    (hfu : ContinuousOn (fun z : ℝ × R2 ↦ fu z.1 z.2) (Icc 0 τ ×ˢ univ))
    (hLip : ∀ t ∈ Icc 0 τ, LipschitzWith K (v t))
    (hL2 : ∀ t ∈ Icc 0 τ, MemLp (v t) 2 (volume : Measure R2))
    (hdiv : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂(volume : Measure R2), div2 (v t) x = 0)
    (hX2 : InXClassX2 τ ϑ v fu) :
    ∀ φ : ℝ × R2 → R2, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 τ ×ˢ univ → (∀ z : ℝ × R2, div2 (fun y ↦ φ (z.1, y)) z.2 = 0) →
      ∫ z : ℝ × R2, ∑ i : Fin 2,
        ( (v z.1 z.2) i * deriv (fun s ↦ (φ (s, z.2)) i) z.1
          + ∑ j : Fin 2, (v z.1 z.2) i * (v z.1 z.2) j * pd j (fun y ↦ (φ (z.1, y)) i) z.2
          + (1 * ϑ z.1 z.2 * (if i = 1 then 1 else 0) + (fu z.1 z.2) i) * (φ z) i ) = 0 := by
  classical
  intro φ hφ hφc hφs hφdiv
  have hX2' := hX2
  unfold InXClassX2 at hX2'
  obtain ⟨pres, hP⟩ := hX2'
  have hP' := hP
  unfold InXClassX2With at hP'
  have hXeq := hP' φ hφ hφc hφs 0 (fun z ↦ by rw [hφdiv z]; simp)
  rw [map_zero] at hXeq
  set U : Set (ℝ × R2) := Ioo 0 τ ×ˢ univ
  have hUo : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hUsub : U ⊆ Icc 0 τ ×ˢ univ := prod_mono Ioo_subset_Icc_self subset_rfl
  set vi : Fin 2 → ℝ × R2 → ℝ := fun i z ↦ (v z.1 z.2) i
  set φi : Fin 2 → ℝ × R2 → ℝ := fun i z ↦ (φ z) i with hφidef
  set v0 : ℝ × R2 := ((1 : ℝ), (0 : R2))
  set vx : Fin 2 → ℝ × R2 := fun j ↦ ((0 : ℝ), e j)
  have hvi_c : ∀ i, ContinuousOn (vi i) U := fun i ↦
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).continuous.comp_continuousOn (hcv.mono hUsub)
  have hth_c : ContinuousOn (fun z : ℝ × R2 ↦ ϑ z.1 z.2) U := hcϑ.mono hUsub
  have hfui_c : ∀ i, ContinuousOn (fun z : ℝ × R2 ↦ (fu z.1 z.2) i) U := fun i ↦
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).continuous.comp_continuousOn (hfu.mono hUsub)
  have hφi_sm : ∀ i, ContDiff ℝ ∞ (φi i) := fun i ↦ contDiff_euclidean.1 hφ i
  have hφi_s : ∀ i, tsupport (φi i) ⊆ U ∧ HasCompactSupport (φi i) := fun i ↦ by
    have h := SolutionConstruction.uniq_classical_supp φ (φi i) (fun z hz ↦ by simp [hφidef, hz])
    exact ⟨h.1.trans hφs, h.2 hφc⟩
  have hDφi : ∀ i (w : ℝ × R2), Continuous (fun z ↦ fderiv ℝ (φi i) z w) ∧
      tsupport (fun z ↦ fderiv ℝ (φi i) z w) ⊆ U ∧
      HasCompactSupport (fun z ↦ fderiv ℝ (φi i) z w) := by
    intro i w
    have hc : Continuous (fun z ↦ fderiv ℝ (φi i) z w) :=
      ((hφi_sm i).continuous_fderiv (by norm_cast)).clm_apply continuous_const
    have h := SolutionConstruction.uniq_classical_supp (fderiv ℝ (φi i))
        (fun z ↦ fderiv ℝ (φi i) z w)
      (fun z hz ↦ by simp [hz])
    have h2 : tsupport (fun z ↦ fderiv ℝ (φi i) z w) ⊆ tsupport (φi i) :=
      tsupport_fderiv_apply_subset ℝ w
    exact ⟨hc, h2.trans (hφi_s i).1, h.2 ((hφi_s i).2.fderiv ℝ)⟩
  have htest : ∀ i (z : ℝ × R2) (j : Fin 2),
      deriv (fun s ↦ (φ (s, z.2)) i) z.1 = fderiv ℝ (φi i) z v0 ∧
        pd j (fun y ↦ (φ (z.1, y)) i) z.2 = fderiv ℝ (φi i) z (vx j) :=
    fun i z j ↦ SolutionConstruction.uniq_classical_test (φi i) (hφi_sm i) z.1 z.2 j
  set vc : ℝ → R2 → R2 := fun t ↦ v (max 0 (min t τ)) with hvcdef
  have hclamp := fun t ↦ SolutionConstruction.uniqueness_lipschitz_auxClamp τ hτ.le t
  have hvc_c : Continuous (fun z : ℝ × R2 ↦ vc z.1 z.2) :=
    SolutionConstruction.uniqueness_lipschitz_auxClampCont τ hτ.le v hcv
  have hvci_c : ∀ i, Continuous (fun z : ℝ × R2 ↦ (vc z.1 z.2) i) := fun i ↦
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).continuous.comp hvc_c
  have hvcLip : ∀ t, LipschitzWith K (vc t) := fun t ↦ hLip _ (hclamp t).1
  have hvc_eq : ∀ z ∈ U, vc z.1 = v z.1 := fun z hz ↦ by
    simp only [hvcdef]; rw [(hclamp z.1).2 (Ioo_subset_Icc_self hz.1)]
  have hpd_meas : ∀ i j, Measurable (fun z : ℝ × R2 ↦ pd j (fun y ↦ (vc z.1 y) i) z.2) :=
    fun i j ↦ SolutionConstruction.uniqueness_lipschitz_auxMeasPdV vc hvc_c i j
  have hpd_bd : ∀ i j (z : ℝ × R2), ‖pd j (fun y ↦ (vc z.1 y) i) z.2‖ ≤ K := fun i j z ↦ by
    rw [Real.norm_eq_abs]; exact SolutionConstruction.uniqueness_lipschitz_auxPdBoundV (vc z.1)
        (hvcLip z.1) z.2 i j
  have hinU : ∀ i z, φi i z ≠ 0 → z ∈ U := fun i z hz ↦ (hφi_s i).1 (subset_tsupport _ hz)
  have hDφi_zero : ∀ i (w : ℝ × R2) (z : ℝ × R2), z ∉ U → fderiv ℝ (φi i) z w = 0 :=
    fun i w z hz ↦ image_eq_zero_of_notMem_tsupport (f := fun z' ↦ fderiv ℝ (φi i) z' w)
      (fun h ↦ hz ((hDφi i w).2.1 h))
  have hI1 : ∀ i, Integrable (fun z ↦ vi i z * fderiv ℝ (φi i) z v0) := fun i ↦
    SolutionConstruction.uniq_classical_integrable hUo _ _ (hvi_c i) (hDφi i v0).1 (hDφi i v0).2.2
      (hDφi i v0).2.1
  have hI2 : ∀ i j, Integrable (fun z ↦
      (vc z.1 z.2) i * (vc z.1 z.2) j * fderiv ℝ (φi i) z (vx j)) :=
    fun i j ↦ (((hvci_c i).mul (hvci_c j)).mul (hDφi i (vx j)).1).integrable_of_hasCompactSupport
      (hDφi i (vx j)).2.2.mul_left
  have hI3 : ∀ i, Integrable
      (fun z ↦ (ϑ z.1 z.2 * (if i = 1 then 1 else 0) + (fu z.1 z.2) i) * φi i z) := fun i ↦
    SolutionConstruction.uniq_classical_integrable hUo _ _
      ((hth_c.mul continuousOn_const).add (hfui_c i))
      (hφi_sm i).continuous (hφi_s i).2 (hφi_s i).1
  have hI4 : ∀ i j, Integrable
      (fun z ↦ pd j (fun y ↦ (vc z.1 y) i) z.2 * ((vc z.1 z.2) j * φi i z)) := fun i j ↦
    Integrable.bdd_mul (((hvci_c j).mul (hφi_sm i).continuous).integrable_of_hasCompactSupport
      (hφi_s i).2.mul_left) (hpd_meas i j).aestronglyMeasurable (Eventually.of_forall (hpd_bd i j))
  set F1 : ℝ × R2 → ℝ := fun z ↦ ∑ i : Fin 2, vi i z * fderiv ℝ (φi i) z v0 with hF1
  set F2 : ℝ × R2 → ℝ := fun z ↦ ∑ i : Fin 2, ∑ j : Fin 2,
    (vc z.1 z.2) i * (vc z.1 z.2) j * fderiv ℝ (φi i) z (vx j) with hF2
  set F3 : ℝ × R2 → ℝ := fun z ↦ ∑ i : Fin 2,
    (ϑ z.1 z.2 * (if i = 1 then 1 else 0) + (fu z.1 z.2) i) * φi i z with hF3
  set F4 : ℝ × R2 → ℝ := fun z ↦ ∑ i : Fin 2, ∑ j : Fin 2,
    pd j (fun y ↦ (vc z.1 y) i) z.2 * ((vc z.1 z.2) j * φi i z) with hF4
  have hF1i : Integrable F1 := integrable_finsetSum _ fun i _ ↦ hI1 i
  have hF2i : Integrable F2 :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI2 i j
  have hF3i : Integrable F3 := integrable_finsetSum _ fun i _ ↦ hI3 i
  have hF4i : Integrable F4 :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI4 i j
  have hT2 : ∀ i j (z : ℝ × R2), (v z.1 z.2) i * (v z.1 z.2) j * pd j (fun y ↦ (φ (z.1, y)) i) z.2
      = (vc z.1 z.2) i * (vc z.1 z.2) j * fderiv ℝ (φi i) z (vx j) := by
    intro i j z
    rw [(htest i z j).2]
    by_cases hz : z ∈ U
    · rw [hvc_eq z hz]
    · rw [hDφi_zero i (vx j) z hz, mul_zero, mul_zero]
  have hT4 : ∀ i (z : ℝ × R2), advect (v z.1) (fun y ↦ (v z.1 y) i) z.2 * (φ z) i
      = ∑ j : Fin 2, pd j (fun y ↦ (vc z.1 y) i) z.2 * ((vc z.1 z.2) j * φi i z) := by
    intro i z
    by_cases hz : φi i z = 0
    · have hz' : (φ z) i = 0 := hz
      simp [hz, hz']
    · rw [hvc_eq z (hinU i z hz)]
      simp only [advect, Fin.sum_univ_two, hφidef]
      ring
  have htarget : ∀ z : ℝ × R2, (∑ i : Fin 2,
      ( (v z.1 z.2) i * deriv (fun s ↦ (φ (s, z.2)) i) z.1
        + ∑ j : Fin 2, (v z.1 z.2) i * (v z.1 z.2) j * pd j (fun y ↦ (φ (z.1, y)) i) z.2
        + (1 * ϑ z.1 z.2 * (if i = 1 then 1 else 0) + (fu z.1 z.2) i) * (φ z) i ))
      = F1 z + F2 z + F3 z := by
    intro z
    simp only [hF1, hF2, hF3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(htest i z 0).1, one_mul, Finset.sum_congr rfl fun j _ ↦ hT2 i j z]
  have hsource : ∀ z : ℝ × R2, (∑ i : Fin 2,
      ( -((v z.1 z.2) i * deriv (fun s ↦ (φ (s, z.2)) i) z.1)
        + (advect (v z.1) (fun y ↦ (v z.1 y) i) z.2
            - ϑ z.1 z.2 * (if i = 1 then 1 else 0) - (fu z.1 z.2) i) * (φ z) i ))
      = -F1 z + F4 z - F3 z := by
    intro z
    simp only [hF1, hF4, hF3, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(htest i z 0).1, ← hT4 i z]
    ring
  have hkey : ∫ z, F4 z = -∫ z, F2 z := by
    have hsliceA : ∀ t, ∫ x, F4 (t, x) = -∫ x, F2 (t, x) := by
      intro t
      have hw : ContDiff ℝ ∞ (fun x : R2 ↦ φ (t, x)) :=
        hφ.comp (contDiff_const.prodMk contDiff_id)
      have hcw : HasCompactSupport (fun x : R2 ↦ φ (t, x)) :=
        HasCompactSupport.intro (hφc.image continuous_snd) fun x hx ↦
          image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(t, x), h, rfl⟩
      have hibp := SolutionConstruction.uniqueness_lipschitz_auxIBP (vc t) K (hvcLip t)
          (hL2 _ (hclamp t).1)
        (hdiv _ (hclamp t).1) (fun x ↦ φ (t, x)) hw hcw
      have hA : ∀ x, F4 (t, x) = ∑ i : Fin 2,
          (∑ j : Fin 2, (vc t x) j * pd j (fun y ↦ (vc t y) i) x) * (φ (t, x)) i := by
        intro x
        simp only [hF4, hφidef, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hB : ∀ x, F2 (t, x) = ∑ i : Fin 2, ∑ j : Fin 2,
          (vc t x) i * (vc t x) j * pd j (fun y ↦ (φ (t, y)) i) x := by
        intro x
        simp only [hF2]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(htest i (t, x) j).2]
      rw [integral_congr_ae (Eventually.of_forall hA), integral_congr_ae (Eventually.of_forall hB),
        hibp, neg_neg]
    rw [Measure.volume_eq_prod, integral_prod _ hF4i, integral_prod _ hF2i, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall hsliceA)
  have hXval : ∫ z, (-F1 z + F4 z - F3 z) = 0 := by
    rw [← hXeq]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ (hsource z).symm)
  have hF1n : Integrable (fun z ↦ -F1 z) := hF1i.neg
  have hF14 : Integrable (fun z ↦ -F1 z + F4 z) := hF1n.add hF4i
  have hF12 : Integrable (fun z ↦ F1 z + F2 z) := hF1i.add hF2i
  rw [integral_sub hF14 hF3i, integral_add hF1n hF4i, integral_neg, hkey] at hXval
  rw [integral_congr_ae (Eventually.of_forall htarget), integral_add hF12 hF3i,
    integral_add hF1i hF2i]
  linarith

end XClassSubLipschitzClass

open Assembly.XClassSubLipschitzClass in
/-- A pair in `InXClass τ` that solves `SolvesX` with a continuous velocity force lies in
`InLipschitzClass 1 τ` and takes its initial data whenever these are continuous. -/
theorem XClassSubLipschitzClass.proof : XClassSubLipschitzClass := by
  intro τ hτ ϑ fθ v fu ϑ₀ v₀ hfu hX hS
  have hl := LipschitzFieldFactsStatement.proof
  unfold LipschitzFieldFactsStatement at hl
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := hl
  have hS' := hS
  unfold SolvesX at hS'
  obtain ⟨hX1, hX2, hX3⟩ := hS'
  have hX3' := hX3
  unfold InXClassX3 at hX3'
  have hlipϑ : LocallyLipschitzOn (Icc 0 τ ×ˢ univ) (fun z : ℝ × R2 ↦ ϑ z.1 z.2) :=
    locLipFst hX.lip
  have hlipv : LocallyLipschitzOn (Icc 0 τ ×ˢ univ) (fun z : ℝ × R2 ↦ v z.1 z.2) :=
    locLipSnd hX.lip
  obtain ⟨L, hL0, hLϑ, hLv⟩ := gradSplit hX.gradBounded
  have hLipϑ : ∀ t ∈ Icc 0 τ, LipschitzWith (Real.toNNReal L) (ϑ t) := h2 τ L ϑ hτ hL0 hlipϑ hLϑ
  have hLipv : ∀ t ∈ Icc 0 τ, LipschitzWith (Real.toNNReal L) (v t) := h3 τ L v hτ hL0 hlipv hLv
  obtain ⟨M, hMϑ, hMv⟩ := energySplit hX.energy
  have hEϑ := h5 τ M ϑ hτ hlipϑ hMϑ
  have hEv := h6 τ M v hτ hlipv hMv
  have hdiv : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂(volume : Measure R2), div2 (v t) x = 0 := fun t ht ↦
    divFreeOfWeak (hLipv t ht) (h4 τ v hτ hlipv hX.divFree t ht)
  have hcont : ContinuousOn (fun z : ℝ × R2 ↦ (ϑ z.1 z.2, v z.1 z.2)) (Icc 0 τ ×ˢ univ) :=
    hX.lip.continuousOn
  have hcϑ : ContinuousOn (fun z : ℝ × R2 ↦ ϑ z.1 z.2) (Icc 0 τ ×ˢ univ) :=
    continuous_fst.comp_continuousOn hcont
  have hcv : ContinuousOn (fun z : ℝ × R2 ↦ v z.1 z.2) (Icc 0 τ ×ˢ univ) :=
    continuous_snd.comp_continuousOn hcont
  refine ⟨⟨hX.lip, ⟨M, fun t ht ↦ ⟨(hEv t ht).1, (hEϑ t ht).1, (hEv t ht).2, (hEϑ t ht).2⟩⟩,
    ⟨(Real.toNNReal L : ℝ), fun t ht x ↦ ⟨norm_fderiv_le_of_lipschitz ℝ (hLipϑ t ht),
      norm_fderiv_le_of_lipschitz ℝ (hLipv t ht)⟩⟩, hdiv, hX1, ?_⟩,
    fun h0 ↦ traceEq hτ hcϑ h0 hX3'.1, fun h0 ↦
      traceEq hτ hcv h0 hX3'.2⟩
  exact weakMomentum hτ hcϑ hcv hfu hLipv
      (fun t ht ↦ (hEv t ht).1) hdiv hX2

end Assembly

end AffineCore
