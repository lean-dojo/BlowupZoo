/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.BackFrame
public import AffineCore.Cascade.Statement.Hypotheses
public import AffineCore.Skeleton.Framework.StageAnalysis.Facets

/-!
# The hatted flow map of a layer

The readout gives the flow map `M m` of layer `m` and its inverse only on the window `Iwin m`. The
cascade needs them on the whole time domain `(0, T*)`. `Mhat` and `MhatInv` extend them there by
solving `M' = Dbelow M` from the planting time with the framework propagator of `BackFrame`, and
`package` collects what the cascade uses: smoothness, the inverse relation, the two derivative laws,
and agreement with the readout on the window (`Mhat_eq_readout`, `MhatInv_eq_readout`).
`FrameInputs.of_layer` supplies the inputs from the layer scales and the facts of Lemma S.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.HattedFrame

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The inputs for the hatted frame of layer `m`: the frame `D` starts at time 0, plants at
`S.tIn m`, ends at `S.Tstar`, and the strain below `Dbelow` is smooth on `(0, T*)`. -/
structure FrameInputs (D : Frame) (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (m : ℕ) : Prop where
  /-- The frame starts at time zero. -/
  t0_eq : D.t0 = 0
  /-- The planting time is the readout entry time of layer m. -/
  tin_eq : D.tin = S.tIn m
  /-- The frame ends at the readout accumulation time Tstar. -/
  Tstar_eq : D.Tstar = S.Tstar
  /-- The strain below layer m is smooth on the open lifetime (0, Tstar). -/
  Dbelow_smooth : ContDiffOn ℝ ∞ (fun t ↦ S.Dbelow P N1 k m t) (Ioo 0 S.Tstar)

/-- Under the frame inputs, the time domain `D.cdom` is `(0, T*)`. -/
private theorem FrameInputs.cdom_eq {D : Frame} {S : SkeletonReadout} {P : DesignParams}
    {N1 : ℝ} {k : ℕ → ℕ}
    {m : ℕ} (h : FrameInputs D S P N1 k m) : D.cdom = Ioo 0 S.Tstar := by
  rw [Frame.cdom, h.t0_eq, h.Tstar_eq]

/-- Under the frame inputs, the time window `D.I` is the stage window `S.Iwin m`. -/
private theorem FrameInputs.I_eq {D : Frame} {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {m : ℕ} (h : FrameInputs D S P N1 k m) : D.I = S.Iwin m := by
  rw [Frame.I, SkeletonReadout.Iwin, h.tin_eq, h.Tstar_eq]

/-- The strain below is smooth on the time domain of the frame. -/
theorem FrameInputs.smooth {D : Frame} {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {m : ℕ} (h : FrameInputs D S P N1 k m) :
      ContDiffOn ℝ ∞ (fun t ↦ S.Dbelow P N1 k m t) D.cdom := by
  rw [h.cdom_eq]; exact h.Dbelow_smooth

/-- The hatted flow map: the propagator of `M' = Dbelow M` from the planting time, applied to the
readout's flow map at planting. -/
def Mhat {D : Frame} {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FrameInputs D S P N1 k m) : ℝ → Mat2 :=
  BackFrame.Mhat D h.smooth (S.M m (S.tIn m))

/-- The hatted inverse flow map: the readout's inverse at planting composed with the backward
propagator. -/
@[expose]
def MhatInv {D : Frame} {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {m : ℕ}
    (h : FrameInputs D S P N1 k m) : ℝ → Mat2 :=
  BackFrame.MhatInv D h.smooth (S.Minv m (S.tIn m))

/-- `Mhat` is smooth on `(0, T*)`. -/
private theorem contDiffOn_Mhat {D : Frame} {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ}
    {m : ℕ} (h : FrameInputs D S P N1 k m) : ContDiffOn ℝ ∞ (Mhat h) (Ioo 0 S.Tstar) := by
  rw [← h.cdom_eq]; exact BackFrame.contDiffOn_Mhat D h.smooth _

/-- `MhatInv` is smooth on `(0, T*)`. -/
private theorem contDiffOn_MhatInv {D : Frame} {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ}
    {m : ℕ} (h : FrameInputs D S P N1 k m) : ContDiffOn ℝ ∞ (MhatInv h) (Ioo 0 S.Tstar) := by
  rw [← h.cdom_eq]; exact BackFrame.contDiffOn_MhatInv D h.smooth _

/-- `Mhat` solves `M' = Dbelow M` at every time of `(0, T*)`. -/
private theorem hasDerivAt_Mhat {D : Frame} {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {m : ℕ} (h : FrameInputs D S P N1 k m) {t : ℝ} (ht : t ∈ Ioo 0 S.Tstar) :
    HasDerivAt (Mhat h) ((S.Dbelow P N1 k m t).comp (Mhat h t)) t :=
  BackFrame.hasDerivAt_Mhat D h.smooth _ (by rw [h.cdom_eq]; exact ht)

/-- `Mhat` equals the readout's flow map on the stage window, when the latter is continuous there
and solves the same equation. -/
private theorem Mhat_eq_readout {D : Frame} {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {m : ℕ} (h : FrameInputs D S P N1 k m) (hMc : ContinuousOn (S.M m) (S.Iwin m))
    (hMd : ∀ t ∈ S.Iwin m, HasDerivWithinAt (S.M m)
      ((S.Dbelow P N1 k m t).comp (S.M m t)) (S.Iwin m) t) :
    EqOn (Mhat h) (S.M m) (S.Iwin m) := by
  have hI := h.I_eq
  have h1 : ContinuousOn (S.M m) D.I := by rw [hI]; exact hMc
  have h2 : ∀ t ∈ D.I, HasDerivWithinAt (S.M m) ((S.Dbelow P N1 k m t).comp (S.M m t)) D.I t := by
    rw [hI]; exact hMd
  have := BackFrame.Mhat_eq_on_lifetime D h.smooth h1 h2
  rw [hI, h.tin_eq] at this
  exact this

/-- `Mhat t ∘ MhatInv t` is the identity, when the readout's maps are inverse at planting (outside
`(0, T*)` the propagator is the identity, so both maps keep their planting values). -/
private theorem Mhat_comp_MhatInv {D : Frame} {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {m : ℕ} (h : FrameInputs D S P N1 k m)
    (h0 : (S.M m (S.tIn m)).comp (S.Minv m (S.tIn m)) = ContinuousLinearMap.id ℝ R2) (t : ℝ) :
    (Mhat h t).comp (MhatInv h t) = ContinuousLinearMap.id ℝ R2 :=
  BackFrame.Mhat_comp_MhatInv D h.smooth h0 t

/-- `MhatInv t ∘ Mhat t` is the identity, when the readout's maps are inverse at planting (outside
`(0, T*)` the propagator is the identity, so both maps keep their planting values). -/
private theorem MhatInv_comp_Mhat {D : Frame} {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {m : ℕ} (h : FrameInputs D S P N1 k m)
    (h0 : (S.Minv m (S.tIn m)).comp (S.M m (S.tIn m)) = ContinuousLinearMap.id ℝ R2) (t : ℝ) :
    (MhatInv h t).comp (Mhat h t) = ContinuousLinearMap.id ℝ R2 :=
  BackFrame.MhatInv_comp_Mhat D h.smooth h0 t

/-- `MhatInv` equals the readout's inverse flow map on the stage window, when the readout's maps are
inverse to each other and the flow map solves `M' = Dbelow M` there. -/
private theorem MhatInv_eq_readout {D : Frame} {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {m : ℕ} (h : FrameInputs D S P N1 k m) (hMc : ContinuousOn (S.M m) (S.Iwin m))
    (hMd : ∀ t ∈ S.Iwin m, HasDerivWithinAt (S.M m)
      ((S.Dbelow P N1 k m t).comp (S.M m t)) (S.Iwin m) t)
    (hinv : ∀ t ∈ S.Iwin m, (S.M m t).comp (S.Minv m t) = ContinuousLinearMap.id ℝ R2 ∧
      (S.Minv m t).comp (S.M m t) = ContinuousLinearMap.id ℝ R2) :
    EqOn (MhatInv h) (S.Minv m) (S.Iwin m) := by
  intro t ht
  have htin : S.tIn m ∈ S.Iwin m := by
    refine ⟨le_rfl, ?_⟩; have := h.Tstar_eq; have := h.tin_eq; have := D.tin_lt_Tstar; linarith
  have hM : Mhat h t = S.M m t := Mhat_eq_readout h hMc hMd ht
  calc MhatInv h t = (MhatInv h t).comp ((S.M m t).comp (S.Minv m t)) := by rw [(hinv t ht).1]; simp
    _ = ((MhatInv h t).comp (Mhat h t)).comp (S.Minv m t) := by
      rw [hM, ContinuousLinearMap.comp_assoc]
    _ = S.Minv m t := by rw [MhatInv_comp_Mhat h (hinv _ htin).2 t]; simp

/-- `MhatInv` solves `(M⁻¹)' = -M⁻¹ Dbelow` on `(0, T*)`. -/
private theorem hasDerivAt_MhatInv {D : Frame} {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {m : ℕ} (h : FrameInputs D S P N1 k m)
    (h0 : (S.M m (S.tIn m)).comp (S.Minv m (S.tIn m)) = ContinuousLinearMap.id ℝ R2)
    (h0' : (S.Minv m (S.tIn m)).comp (S.M m (S.tIn m)) = ContinuousLinearMap.id ℝ R2) {t : ℝ}
    (ht : t ∈ Ioo 0 S.Tstar) :
    HasDerivAt (MhatInv h) (-((MhatInv h t).comp (S.Dbelow P N1 k m t))) t :=
  BackFrame.hasDerivAt_MhatInv D h.smooth h0 h0' (by rw [h.cdom_eq]; exact ht)

/-- Everything the cascade uses about the hatted frame: `Mhat` and `MhatInv` are smooth on
`(0, T*)`, inverse to each other, solve their two derivative laws, and agree with the readout on the
stage window. -/
theorem package {D : Frame} {S : SkeletonReadout} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {m : ℕ} (h : FrameInputs D S P N1 k m) (hMc : ContinuousOn (S.M m) (S.Iwin m))
    (hMd : ∀ t ∈ S.Iwin m, HasDerivWithinAt (S.M m)
      ((S.Dbelow P N1 k m t).comp (S.M m t)) (S.Iwin m) t)
    (hinv : ∀ t ∈ S.Iwin m, (S.M m t).comp (S.Minv m t) = ContinuousLinearMap.id ℝ R2 ∧
      (S.Minv m t).comp (S.M m t) = ContinuousLinearMap.id ℝ R2) :
    ContDiffOn ℝ ∞ (Mhat h) (Ioo 0 S.Tstar) ∧ ContDiffOn ℝ ∞ (MhatInv h) (Ioo 0 S.Tstar) ∧
      (∀ t ∈ Ioo 0 S.Tstar, (Mhat h t).comp (MhatInv h t) = ContinuousLinearMap.id ℝ R2 ∧
        (MhatInv h t).comp (Mhat h t) = ContinuousLinearMap.id ℝ R2) ∧
      (∀ t ∈ Ioo 0 S.Tstar, HasDerivAt (Mhat h) ((S.Dbelow P N1 k m t).comp (Mhat h t)) t) ∧
      (∀ t ∈ Ioo 0 S.Tstar, HasDerivAt (MhatInv h)
        (-((MhatInv h t).comp (S.Dbelow P N1 k m t))) t) ∧
      ∀ t ∈ S.Iwin m, Mhat h t = S.M m t ∧ MhatInv h t = S.Minv m t := by
  have htin : S.tIn m ∈ S.Iwin m := by
    refine ⟨le_rfl, ?_⟩; have := h.Tstar_eq; have := h.tin_eq; have := D.tin_lt_Tstar; linarith
  have h0 := (hinv _ htin).1
  have h0' := (hinv _ htin).2
  exact ⟨contDiffOn_Mhat h, contDiffOn_MhatInv h,
    fun t _ ↦ ⟨Mhat_comp_MhatInv h h0 t, MhatInv_comp_Mhat h h0' t⟩,
    fun t ht ↦ hasDerivAt_Mhat h ht, fun t ht ↦ hasDerivAt_MhatInv h h0 h0' ht,
    fun t ht ↦ ⟨Mhat_eq_readout h hMc hMd ht, MhatInv_eq_readout h hMc hMd hinv ht⟩⟩

/-- The scales of layer `m ≥ 1`, together with the facts of Lemma S, give the frame inputs. -/
theorem FrameInputs.of_layer {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Sc : CascadeClasses.Scales}
    (hSc : Cascade.IsLayerScales P N1 S m Sc) (hL : StageAnalysis.ReadoutFacts W P ε N1 k S)
    (hm : 1 ≤ m) :
    FrameInputs Sc.toFrame S P N1 k m :=
  ⟨hSc.1.1, hSc.1.2.1, hSc.1.2.2.1, (hL.background_smooth hm).1⟩

end AffineCore.Construction.Cascade.HattedFrame
