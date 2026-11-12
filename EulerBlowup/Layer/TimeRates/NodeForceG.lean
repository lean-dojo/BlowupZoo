/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.TimeRates.NodesB.ErrorRows
import EulerBlowup.Layer.TimeRates.ModelVelocity

import EulerBlowup.Layer.TimeRates.NodeForceG.BackgroundSplit
public import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows

/-!
# Node rows of the swirl force

Node rows of the swirl part `FtG` of the force of a piece after `t₁` (`nodeRowsFt_G_ring`): past a
threshold in `N`, it has node time rows of order at most 1 with constant
`c ^ k₀ (log N) ^ (c ^ k₀) envScale n N ^ (-2β)`. The rows G5, G3, G4 and G1 of the swirl force get
their node time rows from the velocity slots, the Taylor remainders, the swirl gradient at the node
and the swirl envelopes (`nodeRowsFt_G_quad_aux`, `nodeRowsFt_G_taylor_aux`,
`nodeRowsFt_G_frozen_aux`, `nodeRowsFt_G_transport_aux`), and `nodeRowsFt_G_ring_aux_th` sums them.
The node rows of the split of the background are in
`EulerBlowup.Layer.TimeRates.NodeForceG.BackgroundSplit`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer
variable {g : RingGeom}

/-- Node time rows of row G5, the quadratic swirl term, from those of the velocity slots and the
swirl envelopes. -/
private theorem nodeRowsFt_G_quad_aux {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {κ : ℝ} {M : ℕ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) {N : ℝ} (hN : 0 ≤ N) (Z : ℕ → Layer.Pres2) (jp : ℕ)
    (V Vs : Analysis.Pres → Fin 2 → Analysis.Pres)
    (hVL : ∀ P m, (V P m).L = P.L) (hVsL : ∀ P m, (Vs P m).L = P.L)
    (hsplit : ∀ P m l' s' t x, (V P m).g l' s' t x = (Layer.uMpresLead R.X N P m).g l' s' t x +
      (Vs P m).g l' s' t x)
    (hquadG : Def46r.quadG B R N Z jp = Analysis.Pres.add
      (Analysis.Pres.dot (fun m ↦ V (Z jp).om m) (fun m ↦
        Layer.presGrad R.X N m (sumTo Z jp).th))
      (Analysis.Pres.dot (fun m ↦ V (sumTo Z (jp - 1)).om m) (fun m ↦
        Layer.presGrad R.X N m (Z jp).th)))
    {jm mt LB : ℕ} (hL1 : (Z jp).om.L ≤ LB) (hL2 : (sumTo Z jp).th.L ≤ LB)
    (hL3 : (sumTo Z (jp - 1)).om.L ≤ LB) (hL4 : (Z jp).th.L ≤ LB)
    {aL1 aS1 aL2 aS2 aQ1 aQ2 aX : ℝ → ℝ}
    (haL1 : ∀ t, 0 ≤ aL1 t) (haS1 : ∀ t, 0 ≤ aS1 t) (haL2 : ∀ t, 0 ≤ aL2 t) (haS2 : ∀ t, 0 ≤ aS2 t)
    (haQ1 : ∀ t, 0 ≤ aQ1 t)
    (haQ2 : ∀ t, 0 ≤ aQ2 t) (haX : ∀ t, 0 ≤ aX t) {Λa Λb Λq Λx Λ Rr : ℝ} (hΛa : 0 ≤ Λa)
    (hΛa' : Λa ≤ Λ) (hΛb : 0 ≤ Λb)
    (hΛb' : Λb ≤ Λ) (hΛq : 0 ≤ Λq) (hΛq' : Λq ≤ Λ) (hΛx : 0 ≤ Λx) (hΛx' : Λx ≤ Λ) (hRr : 0 ≤ Rr)
    (hLead1 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z jp).om.L →
      Layer.NodeTimeRows (Icc a b) ((Layer.uMpresLead R.X N (Z jp).om m).g l s) jm mt (fun j m t ↦
        aL1 t * Λa ^ m * (Layer.rowG c j * Rr ^ j)))
    (hSub1 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z jp).om.L →
      Layer.NodeTimeRows (Icc a b) ((Vs (Z jp).om m).g l s) jm mt (fun j m t ↦
        aS1 t * Λb ^ m * (Layer.rowG c j * Rr ^ j)))
    (hLead2 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (sumTo Z (jp - 1)).om.L →
      Layer.NodeTimeRows (Icc a b)
        ((Layer.uMpresLead R.X N (sumTo Z (jp - 1)).om m).g l s) jm mt
        (fun j m t ↦ aL2 t * Λa ^ m * (Layer.rowG c j * Rr ^ j)))
    (hSub2 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (sumTo Z (jp - 1)).om.L →
      Layer.NodeTimeRows (Icc a b) ((Vs (sumTo Z (jp - 1)).om m).g l s) jm mt (fun j m t ↦
        aS2 t * Λb ^ m * (Layer.rowG c j * Rr ^ j)))
    (hQ1 : ∀ (l : ℕ) (s : Fin 2), l ≤ (sumTo Z jp).th.L →
      Layer.NodeTimeRows (Icc a b) ((sumTo Z jp).th.g l s) jm (mt + 1) (fun j m t ↦
        aQ1 t * Λq ^ m * (Layer.rowG c j * Rr ^ j)))
    (hQ2 : ∀ (l : ℕ) (s : Fin 2), l ≤ (Z jp).th.L →
      Layer.NodeTimeRows (Icc a b) ((Z jp).th.g l s) jm (mt + 1) (fun j m t ↦
        aQ2 t * Λq ^ m * (Layer.rowG c j * Rr ^ j)))
    (hX : ∀ i : Fin 2, Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd i (R.X t) x) jm mt (fun j m t ↦
      aX t * Λx ^ m * (Layer.rowG c j * Rr ^ j)))
    (l : ℕ) (s : Fin 2) :
    Layer.NodeTimeRows (Icc a b) ((Def46r.FtG_quad B R N Z jp).g l s) jm mt
      (fun j m t ↦ (4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c ^ 6 *
          (aL1 t * (aQ1 t * Λq) + aS1 t * (aQ1 t * (Λq + 3 * c ^ 6 * N * LB * aX t)) +
            (aL2 t * (aQ2 t * Λq) + aS2 t * (aQ2 t * (Λq + 3 * c ^ 6 * N * LB * aX t)))))) * (4 *
              Λ) ^ m *
        (Layer.rowG c j * Rr ^ j)) := by
  have h1 := fun l' ↦ Layer.nodeRows_quadDot_of_split hab hc R.X hN (Z jp).om (sumTo Z jp).th
      (fun m ↦ V (Z jp).om m)
    (fun m ↦ Vs (Z jp).om m) (fun m ↦ hVL _ m) (fun m ↦ hVsL _ m) (fun m ↦ hsplit _ m)
      (LB := LB) hL1 hL2 haL1 haS1 haQ1 haX
    hΛa hΛa' hΛb hΛb' hΛq hΛq' hΛx hΛx' hRr le_rfl hRr le_rfl hRr le_rfl hRr le_rfl hLead1
      hSub1 hQ1 hX l' s
  have h2 := fun l' ↦ Layer.nodeRows_quadDot_of_split hab hc R.X hN
      (sumTo Z (jp - 1)).om (Z jp).th
    (fun m ↦ V (sumTo Z (jp - 1)).om m) (fun m ↦ Vs (sumTo Z (jp - 1)).om m)
      (fun m ↦ hVL _ m) (fun m ↦ hVsL _ m)
    (fun m ↦ hsplit _ m) (LB := LB) hL3 hL4 haL2 haS2 haQ2 haX hΛa hΛa' hΛb hΛb' hΛq hΛq' hΛx hΛx'
      hRr le_rfl hRr le_rfl hRr le_rfl
    hRr le_rfl hLead2 hSub2 hQ2 hX l' s
  unfold Def46r.FtG_quad
  rw [hquadG]
  refine Layer.nodeRows_Ppos _ l s
      (Layer.nodeRows_mono (Layer.nodeRows_presAdd_bands hab _ _ s (fun l' _ ↦ h1 l')
        (fun l' _ ↦ h2 l') l)
    le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_)
  ring

/-- Node time rows of row G3, from those of the model velocity and of the swirl Taylor remainder. -/
private theorem nodeRowsFt_G_taylor_aux {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {κ : ℝ} {M : ℕ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ) (s : Fin 2) {jm mt : ℕ}
    {aU : ℝ → ℝ} (haU : ∀ t, 0 ≤ aU t) {aB Pg Λ₂ Λ Θ₁ Θ₂ Θ : ℝ} (haB : 0 ≤ aB) (hPg : 0 ≤ Pg)
    (hPΛ : Pg ≤ Λ) (hΛpos : 0 < Λ)
    (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ) (hΘ1 : 0 ≤ Θ₁) (hΘ1' : Θ₁ ≤ Θ) (hΘ2 : 0 ≤ Θ₂) (hΘ2' : Θ₂ ≤ Θ)
    (hbg : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b) (fun t x ↦
      pd d (B.PMTh M t) x - pd d (B.PMTh 1 t) x) jm mt
      (fun n m _ ↦ if 1 ≤ m then aB * Pg ^ m * (Layer.rowG c n * Θ₁ ^ n) else 0))
    (hU : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b) ((vMpres g B.xc M R.X N (Z j).om d).g l s) jm mt
      (fun n m t ↦ aU t * Λ₂ ^ m * (Layer.rowG c n * Θ₂ ^ n))) :
    Layer.NodeTimeRows (Icc a b) ((Def46r.FtG_taylor B R N Z j).g l s) jm mt
      (fun n m t ↦ (2 * (3 * c ^ 6 * ((aB * (Pg / Λ) ^ 1) * aU t))) * (2 * Λ) ^ m *
        (Layer.rowG c n * Θ ^ n)) := by
  have hc1 : 1 ≤ c := by linarith
  have hterm : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b)
      ((Analysis.Pres.smulFun (fun t x ↦ pd d (B.PMTh M t) x - pd d (B.PMTh 1 t) x)
        (vMpres g B.xc M R.X N (Z j).om d)).g l s) jm mt
      (fun n m t ↦ (3 * c ^ 6 * ((aB * (Pg / Λ) ^ 1) * aU t)) * (2 * Λ) ^ m *
        (Layer.rowG c n * Θ ^ n)) := by
    intro d
    have hbg' := Layer.nodeRows_gain hc1 (a := fun _ ↦ aB) (fun _ ↦ haB) 1 hPg hPΛ hΛpos
        hΘ1 hΘ1' (hbg d)
    exact Layer.nodeRows_smulFun hab hc _ _ l s (fun _ ↦ by positivity) haU hΛpos.le le_rfl hΛ2 hΛ2'
        (hΘ1.trans hΘ1') le_rfl hΘ2 hΘ2'
      hbg' (hU d)
  exact Layer.nodeRows_mono (Layer.nodeRows_presAdd hab _ _ l s (hterm 0) (hterm 1)) le_rfl le_rfl
      fun n _ m _ t _ ↦ le_of_eq (by ring)

/-- Node time rows of row G1, from those of the velocity Taylor remainder, which vanish below order
2, and of the swirl envelopes. -/
private theorem nodeRowsFt_G_transport_aux {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c)
    {κ : ℝ} {M : ℕ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ) (s : Fin 2) {jm mt : ℕ}
    {aZ : ℝ → ℝ} (haZ : ∀ t, 0 ≤ aZ t) {aB Pg Λ₂ Λ Θ₁ Θ₂ Θ : ℝ} (haB : 0 ≤ aB) (hPg : 0 ≤ Pg)
    (hPΛ : Pg ≤ Λ) (hΛpos : 0 < Λ)
    (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ) (hΘ1 : 0 ≤ Θ₁) (hΘ1' : Θ₁ ≤ Θ) (hΘ2 : 0 ≤ Θ₂) (hΘ2' : Θ₂ ≤ Θ)
    (hbg : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b) (fun t x ↦ B.PMU M t x d - B.PMU 1 t x d) jm mt
      (fun n m _ ↦ if 2 ≤ m then aB * Pg ^ m * (Layer.rowG c n * Θ₁ ^ n) else 0))
    (hZ : Layer.NodeTimeRows (Icc a b) ((Z j).th.g l s) jm (mt + 1) (fun n m t ↦
      aZ t * Λ₂ ^ m * (Layer.rowG c n * Θ₂ ^ n))) :
    Layer.NodeTimeRows (Icc a b) ((Def46r.FtG_transport B R N Z j).g l s) jm mt
      (fun n m t ↦ (2 * (3 * c ^ 6 * ((aB * (Pg / Λ) ^ 2) * (aZ t * Λ₂)))) * (2 * Λ) ^ m *
        (Layer.rowG c n * Θ ^ n)) := by
  have hc1 : 1 ≤ c := by linarith
  have hgrad : ∀ d : Fin 2,
      Layer.NodeTimeRows (Icc a b) ((Layer.presGradCoeff d (Z j).th).g l s) jm mt
      (fun n m t ↦ (aZ t * Λ₂) * Λ₂ ^ m * (Layer.rowG c n * Θ₂ ^ n)) := fun d ↦
    Layer.nodeRows_mono (Layer.nodeRows_presGradCoeff hab d _ l s hZ) le_rfl le_rfl
      fun n _ m _ t _ ↦
      le_of_eq (by ring)
  have hterm : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b)
      ((Analysis.Pres.smulFun (fun t x ↦ B.PMU M t x d - B.PMU 1 t x d)
        (Layer.presGradCoeff d (Z j).th)).g l s) jm mt
      (fun n m t ↦ (3 * c ^ 6 * ((aB * (Pg / Λ) ^ 2) * (aZ t * Λ₂))) * (2 * Λ) ^ m *
        (Layer.rowG c n * Θ ^ n)) := by
    intro d
    have hbg' := Layer.nodeRows_gain hc1 (a := fun _ ↦ aB) (fun _ ↦ haB) 2 hPg hPΛ hΛpos
        hΘ1 hΘ1' (hbg d)
    exact Layer.nodeRows_smulFun hab hc _ _ l s (fun _ ↦ by positivity) (fun t ↦
        mul_nonneg (haZ t) hΛ2) hΛpos.le le_rfl hΛ2 hΛ2'
      (hΘ1.trans hΘ1') le_rfl hΘ2 hΘ2' hbg' (hgrad d)
  exact Layer.nodeRows_mono (Layer.nodeRows_presAdd hab _ _ l s (hterm 0) (hterm 1)) le_rfl le_rfl
      fun n _ m _ t _ ↦ le_of_eq (by ring)

/-- The node convolution vanishes when either of its row families vanishes. -/
private theorem nodeConv_zero_aux : ∀ (m : ℕ) (A B : ℕ → ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ),
    ((∀ j k t, B j k t = 0) → Layer.nodeConv m A B j t = 0) ∧
    ((∀ j k t, A j k t = 0) → Layer.nodeConv m A B j t = 0)
  | 0, A, B, j, t => by
      constructor <;> intro h <;> simp [Layer.nodeConv, h]
  | m + 1, A, B, j, t => by
      constructor
      · intro h
        change Layer.nodeConv m A (fun j k ↦ B j (k + 1)) j t +
            Layer.nodeConv m B (fun j k ↦ A j (k + 1)) j t = 0
        rw [(nodeConv_zero_aux m A _ j t).1 (fun j k t ↦ h j (k + 1) t),
            (nodeConv_zero_aux m B _ j t).2 h, add_zero]
      · intro h
        change Layer.nodeConv m A (fun j k ↦ B j (k + 1)) j t +
            Layer.nodeConv m B (fun j k ↦ A j (k + 1)) j t = 0
        rw [(nodeConv_zero_aux m A _ j t).2 h,
            (nodeConv_zero_aux m B _ j t).1 (fun j k t ↦ h j (k + 1) t), add_zero]

/-- When the first row family is constant in space, the node convolution is the binomial convolution
of its order-0 rows with the second family. -/
private theorem nodeConv_xconst_aux : ∀ (m : ℕ) (A B : ℕ → ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ),
    (∀ j k t, A j (k + 1) t = 0) →
    Layer.nodeConv m A B j t = ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * A i 0 t * B (j - i) m t
  | 0, A, B, j, t, _ => rfl
  | m + 1, A, B, j, t, hA => by
      change Layer.nodeConv m A (fun j k ↦ B j (k + 1)) j t +
          Layer.nodeConv m B (fun j k ↦ A j (k + 1)) j t = _
      rw [nodeConv_xconst_aux m A _ j t hA,
          (nodeConv_zero_aux m B _ j t).1 (fun j k t ↦ hA j k t), add_zero]

/-- Node time rows of a product of a field constant in space with another field: `3 c⁶ aF bG`. -/
private theorem nodeRows_xconst_mul_aux {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {f : ℝ → ℝ}
    {h : ℝ → R2 → ℝ} {jm mt : ℕ}
    {aF : ℝ → ℝ} {bG : ℕ → ℝ → ℝ} (haF : ∀ t, 0 ≤ aF t) (hbG : ∀ m t, 0 ≤ bG m t) {R₁ R₂ R : ℝ}
    (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R)
    (hR2 : 0 ≤ R₂) (hR2' : R₂ ≤ R)
    (hf : Layer.NodeTimeRows (Icc a b) (fun t _ ↦ f t) jm mt (fun j m t ↦
      if m = 0 then aF t * (Layer.rowG c j * R₁ ^ j) else 0))
    (hg : Layer.NodeTimeRows (Icc a b) h jm mt (fun j m t ↦ bG m t * (Layer.rowG c j * R₂ ^ j))) :
    Layer.NodeTimeRows (Icc a b) (fun t x ↦ f t * h t x) jm mt (fun j m t ↦
      (3 * c ^ 6 * (aF t * bG m t)) * (Layer.rowG c j * R ^ j)) := by
  refine Layer.nodeRows_mono (Layer.nodeRows_mul hab hf hg) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
  rw [nodeConv_xconst_aux m _ _ j t (fun j k t ↦ by simp)]
  calc ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (if (0 : ℕ) = 0 then aF t * (Layer.rowG c i * R₁ ^ i) else 0) *
        (bG m t * (Layer.rowG c (j - i) * R₂ ^ (j - i)))
      = (aF t * bG m t) * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Layer.rowG c i * R₁ ^ i) *
        (Layer.rowG c (j - i) * R₂ ^ (j - i)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [ite_true]; ring
    _ ≤ (aF t * bG m t) * (3 * c ^ 6 * (Layer.rowG c j * R ^ j)) :=
        mul_le_mul_of_nonneg_left (Layer.rowG_conv hc hR1 hR1' hR2 hR2' j)
          (mul_nonneg (haF t) (hbG m t))
    _ = _ := by ring

/-- Node time rows of row G4, from those of the swirl gradient at the node and of the beyond-frozen
velocity slots. -/
private theorem nodeRowsFt_G_frozen_aux {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {κ : ℝ} {M : ℕ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (jp l : ℕ) (s : Fin 2) {jm mt : ℕ}
    {aG : ℝ → ℝ} {bW : ℕ → ℝ → ℝ}
    (haG : ∀ t, 0 ≤ aG t) (hbW : ∀ m t, 0 ≤ bW m t) {R₁ R₂ Rr : ℝ} (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ Rr)
    (hR2 : 0 ≤ R₂) (hR2' : R₂ ≤ Rr)
    (hG : ∀ i : Fin 2, Layer.NodeTimeRows (Icc a b) (fun t _ ↦ B.G t i) jm mt (fun j m t ↦
      if m = 0 then aG t * (Layer.rowG c j * R₁ ^ j) else 0))
    (hW : ∀ (i : Fin 2), Layer.NodeTimeRows (Icc a b)
      ((wMpres g B.xc M R.X N (R.xi N) (Z jp).om i).g l s) jm mt
      (fun j m t ↦ bW m t * (Layer.rowG c j * R₂ ^ j))) :
    Layer.NodeTimeRows (Icc a b) ((Def46r.FtG_frozen B R N Z jp).g l s) jm mt
      (fun j m t ↦ (2 * (3 * c ^ 6 * (aG t * bW m t))) * (Layer.rowG c j * Rr ^ j)) := by
  have hterm : ∀ i : Fin 2, Layer.NodeTimeRows (Icc a b)
      ((Analysis.Pres.smulFun (fun t _ ↦ B.G t i)
        (wMpres g B.xc M R.X N (R.xi N) (Z jp).om i)).g l s)
        jm mt
      (fun j m t ↦ (3 * c ^ 6 * (aG t * bW m t)) * (Layer.rowG c j * Rr ^ j)) := fun i ↦
    nodeRows_xconst_mul_aux hab hc haG hbW hR1 hR1' hR2 hR2' (hG i) (hW i)
  exact Layer.nodeRows_mono (Layer.nodeRows_presAdd hab _ _ l s (hterm 0) (hterm 1)) le_rfl le_rfl
      fun n _ m _ t _ ↦ le_of_eq (by ring)

/-- Node time rows of the vorticity envelopes of the partial sums of the pieces, with the factor
`|ν| 2 ^ n'' n'' c (log N) ^ c 32 θ_park`. -/
theorem nodeRowsFt_G_ring_aux_env (Pr : Layer.Profiles) {Cg : ℝ} {p : Layer.LayerParams} {κ : ℝ}
    {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev : ℝ} (hH : RecipeHyp p R K Nprev Cg)
    (hA : AmpBound p R) {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L) {t₁ bbar : ℝ}
    (ht₁ : B.tIn + Nprev⁻¹ ≤ t₁)
    (ht₁τ : t₁ < B.τ) (hbbar : 0 ≤ bbar) {c : ℝ} (hc2 : 2 ≤ c) {c' R' : ℝ} (hcc' : c ≤ c')
    (hR' : c * (L + bbar * B.sigma κ) ≤ R')
    {n : ℕ} (mt : ℕ)
    (hIH : ∀ n', 1 ≤ n' → n' ≤ n → ∀ (l : ℕ) (q : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').th.g l q) i mt
          (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n' t) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').om.g l q) i mt
          (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R n' t) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)))) :
    (∀ n', 1 ≤ n' → n' ≤ n → ∀ (l : ℕ) (q : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev n n').th.g l q) i mt
          (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n' t) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c' j * R' ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev n n').om.g l q) i mt
          (fun j m t ↦ (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * envScale p R n' t)) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m * (Layer.rowG c' j * R' ^ j)) ∧
        (l ≤ (pieceFam Pr p R Nprev n n').om.L →
          Layer.NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev n n').om.g l q) i mt
            (fun j m t ↦ (|B.nu κ p.N| * 2 ^ n' * (c * Real.log p.N ^ c * envScale p R n' t)) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m * (Layer.rowG c' j * R' ^ j)))) ∧
    (∀ n', 1 ≤ n' → n' ≤ n → (pieceFam Pr p R Nprev n n').th.L ≤ 2 ^ n' ∧
      (pieceFam Pr p R Nprev n n').om.L ≤ 2 ^ n') ∧
    (∀ n'', n'' ≤ n → (sumTo (pieceFam Pr p R Nprev n) n'').th.L ≤ 2 ^ n'' ∧
      (sumTo (pieceFam Pr p R Nprev n) n'').om.L ≤ 2 ^ n'' ∧ ∀ (l : ℕ) (q : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ) ((sumTo (pieceFam Pr p R Nprev n) n'').th.g l q) i mt
          (fun j m _ ↦ ((n'' : ℝ) * (c * Real.log p.N ^ c * (32 * p.thetaPark))) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c' j * R' ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((sumTo (pieceFam Pr p R Nprev n) n'').om.g l q) i mt
          (fun j m _ ↦
            (|B.nu κ p.N * l| * ((n'' : ℝ) * (c * Real.log p.N ^ c * (32 * p.thetaPark)))) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m * (Layer.rowG c' j * R' ^ j)) ∧
        (l ≤ (sumTo (pieceFam Pr p R Nprev n) n'').om.L →
          Layer.NodeTimeRows (Icc t₁ B.τ)
            ((sumTo (pieceFam Pr p R Nprev n) n'').om.g l q) i mt
            (fun j m _ ↦
              (|B.nu κ p.N| * 2 ^ n'' * ((n'' : ℝ) * (c * Real.log p.N ^ c * (32 * p.thetaPark)))) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m * (Layer.rowG c' j * R' ^ j)))) := by
  have hG := hH.gauge
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ), hG.N_ge]
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hlam : 0 ≤ Layer.lamPow p 1 := (Layer.lamPow_pos p 1).le
  have hseed : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv0 : ∀ k t, t ∈ Icc t₁ B.τ → 0 ≤ envScale p R k t := by
    intro k t ht
    unfold envScale
    have := (hA t (hera ht)).1
    have : 0 ≤ p.N ^ (-(p.β * ((k : ℝ) - 1))) := Real.rpow_nonneg hNpos.le _
    positivity
  have henvPark : ∀ n', 1 ≤ n' → ∀ t ∈ Icc t₁ B.τ, envScale p R n' t ≤ 32 * p.thetaPark := by
    intro n' hn' t ht
    unfold envScale
    have h1 : p.N ^ (-(p.β * ((n' : ℝ) - 1))) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_
      have : (1 : ℝ) ≤ n' := by exact_mod_cast hn'
      have := p.β_pos; nlinarith
    have h2 := (hA t (hera ht)).2
    have h0 : 0 ≤ R.growth t * p.thetaSeed := by
      have := (hA t (hera ht)).1
      positivity
    calc R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((n' : ℝ) - 1))) ≤
          R.growth t * p.thetaSeed * 1 :=
          mul_le_mul_of_nonneg_left h1 h0
      _ ≤ 32 * p.thetaPark := by linarith
  exact Layer.nodeRowsFt_aux_famRows ht₁τ (piece Pr p R Nprev) (pieceFam Pr p R Nprev n)
      (pjw_s_pot_6_auxdStable Pr p R Nprev n)
    (fun j hj ↦ ⟨(piece_bands_ring Pr p R Nprev j hj).1, (piece_bands_ring Pr p R Nprev j hj).2.1⟩)
      (envScale p R)
    (32 * p.thetaPark) (B.nu κ p.N) (Real.log p.N) (Layer.lamPow p 1) (B.sigma κ) L
      bbar henv0 henvPark
      hlog hlam hσ hL1
    hbbar hc2 hcc' hR' i mt hIH

/-- Node time rows of the swirl force of piece `n`, summing rows G5, G3, G4 and G1. -/
private theorem nodeRowsFt_G_ring_aux_th {a b : ℝ} (hab : a < b) {c' : ℝ} (hc' : 2 ≤ c')
    {κ : ℝ} {M : ℕ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) {N : ℝ} (hN : 0 ≤ N) (Z : ℕ → Layer.Pres2) (n : ℕ) {i : ℕ} (mt LB : ℕ)
    (V Vs : Analysis.Pres → Fin 2 → Analysis.Pres) (hVL : ∀ P m, (V P m).L = P.L)
    (hVsL : ∀ P m, (Vs P m).L = P.L)
    (hsplit : ∀ P m l' s' t x, (V P m).g l' s' t x = (Layer.uMpresLead R.X N P m).g l' s' t x +
      (Vs P m).g l' s' t x)
    (hV : ∀ P m, vMpres g B.xc M R.X N P m = V P m)
    (hquadG : Def46r.quadG B R N Z n = Analysis.Pres.add
      (Analysis.Pres.dot (fun m ↦ V (Z n).om m) (fun m ↦
        Layer.presGrad R.X N m (sumTo Z n).th))
      (Analysis.Pres.dot (fun m ↦ V (sumTo Z (n - 1)).om m) (fun m ↦
        Layer.presGrad R.X N m (Z n).th)))
    (hL1 : (Z n).om.L ≤ LB) (hL2 : (sumTo Z n).th.L ≤ LB)
    (hL3 : (sumTo Z (n - 1)).om.L ≤ LB) (hL4 : (Z n).th.L ≤ LB)
    {aZ aZω aW : ℝ → ℝ} {aSθ aSω Cc ΛP Λs Rr GX aB aG : ℝ} (haZ : ∀ t, 0 ≤ aZ t)
    (haZω : ∀ t, 0 ≤ aZω t) (haW : ∀ t, 0 ≤ aW t)
    (haSθ : 0 ≤ aSθ) (haSω : 0 ≤ aSω) (hCc : 0 ≤ Cc) (hΛP : 0 ≤ ΛP) (hΛPs : ΛP ≤ Λs)
    (hCΛ : Cc * ΛP ≤ Λs) (haB : 0 ≤ aB)
    (haG : 0 ≤ aG) {Pg : ℝ} (hPg : 0 ≤ Pg) (hPgs : Pg ≤ Λs) (hGX : 0 ≤ GX) (hGXs : GX ≤ Λs)
    (hΛs : 0 < Λs) (hR : 0 ≤ Rr)
    (hZθ : ∀ (l : ℕ) (q : Fin 2), Layer.NodeTimeRows (Icc a b) ((Z n).th.g l q) i (mt + 1)
      (fun j m t ↦ aZ t * ΛP ^ m * (Layer.rowG c' j * Rr ^ j)))
    (hSθ : ∀ (l : ℕ) (q : Fin 2),
      Layer.NodeTimeRows (Icc a b) ((sumTo Z n).th.g l q) i (mt + 1)
      (fun j m _ ↦ aSθ * ΛP ^ m * (Layer.rowG c' j * Rr ^ j)))
    (hLead1 : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z n).om.L →
      Layer.NodeTimeRows (Icc a b) ((Layer.uMpresLead R.X N (Z n).om d).g l s) i mt
      (fun j m t ↦ (Cc * N⁻¹ * aZω t) * (Cc * ΛP) ^ m * (Layer.rowG c' j * Rr ^ j)))
    (hSub1 : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z n).om.L →
      Layer.NodeTimeRows (Icc a b) ((Vs (Z n).om d).g l s) i mt
      (fun j m t ↦ (Cc * N⁻¹ * (ΛP * N⁻¹) * aZω t) * (Cc * ΛP) ^ m * (Layer.rowG c' j * Rr ^ j)))
    (hTot1 : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z n).om.L →
      Layer.NodeTimeRows (Icc a b) ((vMpres g B.xc M R.X N (Z n).om d).g l s) i mt
      (fun j m t ↦ (Cc * N⁻¹ * aZω t) * (Cc * ΛP) ^ m * (Layer.rowG c' j * Rr ^ j)))
    (hLead2 : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (sumTo Z (n - 1)).om.L →
      Layer.NodeTimeRows (Icc a b)
        ((Layer.uMpresLead R.X N (sumTo Z (n - 1)).om d).g l s) i mt
      (fun j m _ ↦ (Cc * N⁻¹ * aSω) * (Cc * ΛP) ^ m * (Layer.rowG c' j * Rr ^ j)))
    (hSub2 : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (sumTo Z (n - 1)).om.L →
      Layer.NodeTimeRows (Icc a b) ((Vs (sumTo Z (n - 1)).om d).g l s) i mt
      (fun j m _ ↦ (Cc * N⁻¹ * (ΛP * N⁻¹) * aSω) * (Cc * ΛP) ^ m * (Layer.rowG c' j * Rr ^ j)))
    (hW : ∀ (d : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z n).om.L →
      Layer.NodeTimeRows (Icc a b) ((wMpres g B.xc M R.X N (R.xi N) (Z n).om d).g l s) i mt
      (fun j m t ↦ aW t * (Cc * ΛP) ^ m * (Layer.rowG c' j * Rr ^ j)))
    (hbgTh : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b) (fun t x ↦
      pd d (B.PMTh M t) x - pd d (B.PMTh 1 t) x) i mt
      (fun j m _ ↦ if 1 ≤ m then aB * Pg ^ m * (Layer.rowG c' j * Rr ^ j) else 0))
    (hbgU : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b) (fun t x ↦ B.PMU M t x d - B.PMU 1 t x d) i mt
      (fun j m _ ↦ if 2 ≤ m then aB * Pg ^ m * (Layer.rowG c' j * Rr ^ j) else 0))
    (hG : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b) (fun t _ ↦ B.G t d) i mt (fun j m _ ↦
      if m = 0 then aG * (Layer.rowG c' j * Rr ^ j) else 0))
    (hX : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd d (R.X t) x) i mt
      (fun j m t ↦ ‖R.xiN t‖ * GX ^ m * (Layer.rowG c' j * Rr ^ j)))
    (l : ℕ) (s : Fin 2) :
    Layer.NodeTimeRows (Icc a b) ((Def46r.FtG B R N Z n).g l s) i mt
      (fun j m t ↦
        ((4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c' ^ 6 *
            ((Cc * N⁻¹ * aZω t) * (aSθ * ΛP) + (Cc * N⁻¹ * (ΛP * N⁻¹) * aZω t) *
              (aSθ * (ΛP + 3 * c' ^ 6 * N * LB * ‖R.xiN t‖)) +
              ((Cc * N⁻¹ * aSω) * (aZ t * ΛP) + (Cc * N⁻¹ * (ΛP * N⁻¹) * aSω) *
                (aZ t * (ΛP + 3 * c' ^ 6 * N * LB * ‖R.xiN t‖))))))
          + 2 * (3 * c' ^ 6 * ((aB * (Pg / Λs) ^ 1) * (Cc * N⁻¹ * aZω t)))
          + 2 * (3 * c' ^ 6 * (aG * aW t))
          + 2 * (3 * c' ^ 6 * ((aB * (Pg / Λs) ^ 2) * (aZ t * ΛP))))
        * (4 * Λs) ^ m * (Layer.rowG c' j * Rr ^ j)) := by
  have hrow : ∀ j, 0 ≤ Layer.rowG c' j := fun j ↦ by unfold Layer.rowG; positivity
  have hCΛ0 : 0 ≤ Cc * ΛP := by positivity
  have h24 : 2 * Λs ≤ 4 * Λs := by linarith
  have hquad := fun (l' : ℕ) ↦
      nodeRowsFt_G_quad_aux hab hc' R hN Z n V Vs hVL hVsL hsplit hquadG (jm := i)
      (mt := mt) (LB := LB)
    hL1 hL2 hL3 hL4
    (aL1 := fun t ↦ Cc * N⁻¹ * aZω t) (aS1 := fun t ↦ Cc * N⁻¹ * (ΛP * N⁻¹) * aZω t)
      (aL2 := fun _ ↦ Cc * N⁻¹ * aSω)
    (aS2 := fun _ ↦ Cc * N⁻¹ * (ΛP * N⁻¹) * aSω) (aQ1 := fun _ ↦ aSθ) (aQ2 := aZ)
      (aX := fun t ↦ ‖R.xiN t‖)
    (fun t ↦ by have := haZω t; positivity) (fun t ↦ by
      have := haZω t; positivity) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun _ ↦ haSθ) haZ (fun _ ↦ norm_nonneg _) hCΛ0 hCΛ hCΛ0 hCΛ hΛP hΛPs hGX hGXs hR hLead1
      hSub1 hLead2 hSub2
    (fun l' q' _ ↦ hSθ l' q') (fun l' q' _ ↦ hZθ l' q') hX l' s
  have htay := fun (l' : ℕ) (hl' : l' ≤ (Z n).om.L) ↦
      nodeRowsFt_G_taylor_aux hab hc' R N Z n l' s (jm := i) (mt := mt)
    (aU := fun t ↦ Cc * N⁻¹ * aZω t)
    (fun t ↦ by have := haZω t; positivity) haB hPg hPgs hΛs hCΛ0 hCΛ hR le_rfl hR le_rfl hbgTh
      (fun d ↦ hTot1 d l' s hl')
  have hfro := fun (l' : ℕ) (hl' : l' ≤ (Z n).om.L) ↦
      nodeRowsFt_G_frozen_aux hab hc' R N Z n l' s (jm := i) (mt := mt)
    (aG := fun _ ↦ aG) (bW := fun m t ↦ aW t * (Cc * ΛP) ^ m) (fun _ ↦ haG) (fun m t ↦ by
      have := haW t; positivity) hR le_rfl
    hR le_rfl hG (fun d ↦ Layer.nodeRows_mono (hW d l' s hl') le_rfl le_rfl fun j _ m _ t _ ↦
      le_of_eq (by ring))
  have htr := fun (l' : ℕ) ↦ nodeRowsFt_G_transport_aux hab hc' R N Z n l' s (jm := i)
      (mt := mt) haZ haB hPg hPgs hΛs hΛP hΛPs
    hR le_rfl hR le_rfl hbgU (hZθ l' s)
  have hLt : (Def46r.FtG_taylor B R N Z n).L = (Z n).om.L := by
    change max (vMpres g B.xc M R.X N (Z n).om 0).L (vMpres g B.xc M R.X N (Z n).om 1).L = _
    rw [hV, hV, hVL, hVL, max_self]
  have hLf : (Def46r.FtG_frozen B R N Z n).L = (Z n).om.L := by
    change max (wMpres g B.xc M R.X N (R.xi N) (Z n).om 0).L
        (wMpres g B.xc M R.X N (R.xi N) (Z n).om 1).L = _
    change max (max (vMpres g B.xc M R.X N (Z n).om 0).L (Z n).om.L)
        (max (vMpres g B.xc M R.X N (Z n).om 1).L (Z n).om.L) = _
    rw [hV, hV, hVL, hVL, max_self, max_self]
  unfold Def46r.FtG
  have h12 := Layer.nodeRows_presAdd_bands hab _ _ s (fun l' _ ↦ hquad l') (fun l' hl' ↦
      htay l' (by rw [← hLt]; exact hl'))
  have h123 := Layer.nodeRows_presAdd_bands hab _ _ s (fun l' _ ↦ h12 l') (fun l' hl' ↦
      hfro l' (by rw [← hLf]; exact hl'))
  have h1234 := Layer.nodeRows_presAdd_bands hab _ _ s (fun l' _ ↦ h123 l') (fun l' _ ↦ htr l') l
  refine Layer.nodeRows_mono h1234 le_rfl le_rfl fun j _ m _ t _ ↦ ?_
  have hrowR : 0 ≤ Layer.rowG c' j * Rr ^ j := by have := hrow j; positivity
  have := haZ t; have := haZω t; have := haW t
  have hp2 : (2 * Λs) ^ m ≤ (4 * Λs) ^ m := pow_le_pow_left₀ (by positivity) h24 m
  have hpC : (Cc * ΛP) ^ m ≤ (4 * Λs) ^ m := pow_le_pow_left₀ hCΛ0 (hCΛ.trans (by linarith)) m
  have e1 : 0 ≤ 2 * (3 * c' ^ 6 * ((aB * (Pg / Λs) ^ 1) * (Cc * N⁻¹ * aZω t))) := by positivity
  have e2 : 0 ≤ 2 * (3 * c' ^ 6 * (aG * aW t)) := by positivity
  have e3 : 0 ≤ 2 * (3 * c' ^ 6 * ((aB * (Pg / Λs) ^ 2) * (aZ t * ΛP))) := by positivity
  have t1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 e1) hrowR
  have t2 : 2 * (3 * c' ^ 6 * (aG * (aW t * (Cc * ΛP) ^ m))) * (Layer.rowG c' j * Rr ^ j) ≤
      2 * (3 * c' ^ 6 * (aG * aW t)) * (4 * Λs) ^ m * (Layer.rowG c' j * Rr ^ j) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpC e2) hrowR
    calc 2 * (3 * c' ^ 6 * (aG * (aW t * (Cc * ΛP) ^ m))) * (Layer.rowG c' j * Rr ^ j)
        = 2 * (3 * c' ^ 6 * (aG * aW t)) * (Cc * ΛP) ^ m * (Layer.rowG c' j * Rr ^ j) := by ring
      _ ≤ _ := this
  have t3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 e3) hrowR
  nlinarith [t1, t2, t3]

/-- Arithmetic of the swirl force node rows. -/
private theorem nodeRowsFt_G_ring_aux_abs3
    {N β A Cc lam ΛP Λs En E ν aZt aZωt aWt G c' tn aB Pg aG cB : ℝ}
    (hN1 : 1 ≤ N) (hβ : 0 < β) (hβ1 : β ≤ 1 / 80) (hA1 : 1 ≤ A) (hCc1 : 1 ≤ Cc) (hc'1 : 1 ≤ c')
    (hlam : lam = N ^ (2 * β)) (hΛP : ΛP = A * lam) (hΛs : Λs = Cc * ΛP)
    (hEn0 : 0 ≤ En) (hE : E = En * N ^ (-(2 * β)))
    (haZ : aZt = A * En) (haZω : aZωt = ν * tn * aZt) (htn : 1 ≤ tn) (hν0 : 0 ≤ ν) (hνG : ν ≤ N * G)
    (haW : aWt = Cc * N⁻¹ * aZωt * (ΛP⁻¹ + ΛP * N⁻¹))
    (hG1 : 1 ≤ G) (hcB : 1 ≤ cB) (haB : aB ≤ cB * G ^ 3) (hPg0 : 0 ≤ Pg) (hPgB : Pg ≤ cB * G)
    (haG : aG ≤ cB * G ^ 3) :
    2 * (3 * c' ^ 6 * ((aB * (Pg / Λs) ^ 1) * (Cc * N⁻¹ * aZωt)))
      + 2 * (3 * c' ^ 6 * (aG * aWt))
      + 2 * (3 * c' ^ 6 * ((aB * (Pg / Λs) ^ 2) * (aZt * ΛP)))
    ≤ (6 * c' ^ 6 * G ^ 5 * cB ^ 2 * Cc * tn * A + 6 * c' ^ 6 * G ^ 4 * cB * Cc * tn * A * (1 + A) +
      6 * c' ^ 6 * G ^ 5 * cB ^ 3 * A) * E := by
  have hN0 : 0 < N := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hlam1 : 1 ≤ lam := by rw [hlam]; exact Real.one_le_rpow hN1 (by positivity)
  have hlam0 : 0 < lam := by linarith
  have hΛP1 : 1 ≤ ΛP := by rw [hΛP]; exact one_le_mul_of_one_le_of_one_le hA1 hlam1
  have hΛP0 : 0 < ΛP := by linarith
  have hΛs0 : 0 < Λs := by rw [hΛs]; positivity
  have hEn : En = E * lam := by
    rw [hE, hlam, mul_assoc, ← Real.rpow_add hN0, show -(2 * β) + 2 * β = 0 by ring,
        Real.rpow_zero, mul_one]
  have hE0 : 0 ≤ E := by rw [hE]; exact mul_nonneg hEn0 (Real.rpow_nonneg hN0.le _)
  have hνN : ν * N⁻¹ ≤ G := by rw [mul_inv_le_iff₀ hN0]; linarith
  have hl4 : lam * lam * N⁻¹ ≤ 1 := by
    rw [hlam, ← Real.rpow_add hN0, ← Real.rpow_neg_one, ← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hΛsinv : Λs⁻¹ ≤ lam⁻¹ := by
    rw [hΛs, hΛP]; exact inv_anti₀ hlam0
        (by nlinarith [mul_nonneg (by linarith : 0 ≤ Cc - 1) hA0, hlam0.le])
  have hΛPinv : ΛP⁻¹ ≤ lam⁻¹ := by
    rw [hΛP]; exact inv_anti₀ hlam0 (le_mul_of_one_le_left hlam0.le hA1)
  subst haW
  subst haZω
  subst haZ
  have hPgΛ : Pg * Λs⁻¹ * lam ≤ cB * G := by
    calc Pg * Λs⁻¹ * lam ≤ (cB * G) * lam⁻¹ * lam := by gcongr
      _ = cB * G := by rw [mul_assoc, inv_mul_cancel₀ hlam0.ne', mul_one]
  have hS5 : 2 * (3 * c' ^ 6 * ((aB * (Pg / Λs) ^ 1) * (Cc * N⁻¹ * (ν * tn * (A * En))))) ≤
      (6 * c' ^ 6 * G ^ 5 * cB ^ 2 * Cc * tn * A) * E := by
    rw [pow_one, hEn, div_eq_mul_inv]
    calc 2 * (3 * c' ^ 6 * ((aB * (Pg * Λs⁻¹)) * (Cc * N⁻¹ * (ν * tn * (A * (E * lam))))))
        = (6 * c' ^ 6 * Cc * tn * A) * (aB * ((ν * N⁻¹) * ((Pg * Λs⁻¹ * lam) * E))) := by ring
      _ ≤ (6 * c' ^ 6 * Cc * tn * A) * ((cB * G ^ 3) * (G * ((cB * G) * E))) := by
          have : 0 ≤ Pg * Λs⁻¹ * lam := by positivity
          gcongr
      _ = _ := by ring
  have hS6 : 2 * (3 * c' ^ 6 * (aG * (Cc * N⁻¹ * (ν * tn * (A * En)) * (ΛP⁻¹ + ΛP * N⁻¹)))) ≤
      (6 * c' ^ 6 * G ^ 4 * cB * Cc * tn * A * (1 + A)) * E := by
    rw [hEn]
    have h1 : ΛP⁻¹ * lam ≤ 1 := by
      calc ΛP⁻¹ * lam ≤ lam⁻¹ * lam := by gcongr
        _ = 1 := inv_mul_cancel₀ hlam0.ne'
    have h2 : ΛP * N⁻¹ * lam ≤ A := by
      rw [hΛP]
      calc A * lam * N⁻¹ * lam = A * (lam * lam * N⁻¹) := by ring
        _ ≤ A * 1 := by gcongr
        _ = A := mul_one _
    have h12 : (ΛP⁻¹ + ΛP * N⁻¹) * lam ≤ 1 + A := by rw [add_mul]; exact add_le_add h1 h2
    calc 2 * (3 * c' ^ 6 * (aG * (Cc * N⁻¹ * (ν * tn * (A * (E * lam))) * (ΛP⁻¹ + ΛP * N⁻¹))))
        = (6 * c' ^ 6 * Cc * tn * A) *
          (aG * ((ν * N⁻¹) * (((ΛP⁻¹ + ΛP * N⁻¹) * lam) * E))) := by ring
      _ ≤ (6 * c' ^ 6 * Cc * tn * A) * ((cB * G ^ 3) * (G * ((1 + A) * E))) := by
          have : 0 ≤ (ΛP⁻¹ + ΛP * N⁻¹) * lam := by positivity
          gcongr
      _ = _ := by ring
  have hS8 : 2 * (3 * c' ^ 6 * ((aB * (Pg / Λs) ^ 2) * ((A * En) * ΛP))) ≤
      (6 * c' ^ 6 * G ^ 5 * cB ^ 3 * A) * E := by
    rw [div_eq_mul_inv, hEn]
    have hΛsΛ : ΛP * Λs⁻¹ ≤ 1 := by
      rw [hΛs, mul_inv, ← mul_assoc, mul_comm ΛP, mul_assoc, mul_inv_cancel₀ hΛP0.ne', mul_one]
      exact inv_le_one_of_one_le₀ hCc1
    calc 2 * (3 * c' ^ 6 * ((aB * (Pg * Λs⁻¹) ^ 2) * ((A * (E * lam)) * ΛP)))
        = (6 * c' ^ 6 * A) * (aB * ((Pg * Λs⁻¹ * lam) * (Pg * ((ΛP * Λs⁻¹) * E)))) := by ring
      _ ≤ (6 * c' ^ 6 * A) * ((cB * G ^ 3) * ((cB * G) * ((cB * G) * (1 * E)))) := by
          have : 0 ≤ Pg * Λs⁻¹ * lam := by positivity
          have : 0 ≤ ΛP * Λs⁻¹ := by positivity
          gcongr
      _ = _ := by ring
  have := add_le_add (add_le_add hS5 hS6) hS8
  linarith

/-- The combined constant of the swirl force node rows is at most
`2000 c'¹² (LB + 1)³ tn nr Cc A³ G⁵ cB³ E`. -/
private theorem nodeRowsFt_G_ring_aux_abs
    {N β A Cc lam ΛP Λs En E ν aZt aZωt aWt aSθ aSω ξ KP G c' LB nr tn aB Pg aG cB : ℝ}
    (hN1 : 1 ≤ N) (hβ : 0 < β) (hβ1 : β ≤ 1 / 80) (hA1 : 1 ≤ A) (hCc1 : 1 ≤ Cc) (hc'1 : 1 ≤ c')
    (hlam : lam = N ^ (2 * β)) (hΛP : ΛP = A * lam) (hΛN : ΛP ≤ N) (hΛs : Λs = Cc * ΛP)
    (hEn0 : 0 ≤ En) (hE : E = En * N ^ (-(2 * β)))
    (haZ : aZt = A * En) (haZω : aZωt = ν * tn * aZt) (htn : 1 ≤ tn) (hν0 : 0 ≤ ν) (hνG : ν ≤ N * G)
    (haW : aWt = Cc * N⁻¹ * aZωt * (ΛP⁻¹ + ΛP * N⁻¹))
    (haSθ : aSθ = nr * (A * (2 * N ^ (-1 + β)))) (hnr : 1 ≤ nr) (haSω : aSω = ν * (2 * tn) * aSθ)
    (hξ0 : 0 ≤ ξ) (hξG : ξ ≤ G) (hKP1 : 1 ≤ KP) (hKPG : KP ≤ G) (hG1 : 1 ≤ G) (hLB : 1 ≤ LB)
    (hcB : 1 ≤ cB) (haB : aB ≤ cB * G ^ 3) (hPg0 : 0 ≤ Pg) (hPgB : Pg ≤ cB * G)
    (haG : aG ≤ cB * G ^ 3) :
    (4 * (LB + 1) * (LB + 1) * (3 * c' ^ 6 *
        ((Cc * N⁻¹ * aZωt) * (aSθ * ΛP) + (Cc * N⁻¹ * (ΛP * N⁻¹) * aZωt) *
          (aSθ * (ΛP + 3 * c' ^ 6 * N * LB * ξ)) +
          ((Cc * N⁻¹ * aSω) * (aZt * ΛP) + (Cc * N⁻¹ * (ΛP * N⁻¹) * aSω) *
            (aZt * (ΛP + 3 * c' ^ 6 * N * LB * ξ))))))
      + 2 * (3 * c' ^ 6 * ((aB * (Pg / Λs) ^ 1) * (Cc * N⁻¹ * aZωt)))
      + 2 * (3 * c' ^ 6 * (aG * aWt))
      + 2 * (3 * c' ^ 6 * ((aB * (Pg / Λs) ^ 2) * (aZt * ΛP)))
    ≤ (2000 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 5 * cB ^ 3) * E := by
  have hN0 : 0 < N := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hcB0 : 0 ≤ cB := by linarith
  have hE0 : 0 ≤ E := by rw [hE]; exact mul_nonneg hEn0 (Real.rpow_nonneg hN0.le _)
  have hquad := Layer.nodeRowsFt_all_aux_absThQ hN1 hβ hβ1 hA1 hCc1 hc'1 hlam hΛP hΛN
      hEn0 hE haZ haZω
      htn hνG haSθ hnr haSω
    hξ0 hξG hKP1 hKPG hLB
  have hbg3 := nodeRowsFt_G_ring_aux_abs3 hN1 hβ hβ1 hA1 hCc1 hc'1 hlam hΛP hΛs hEn0 hE haZ haZω
      htn hν0 hνG haW
    hG1 hcB haB hPg0 hPgB haG
  have hc612 : c' ^ 6 ≤ c' ^ 12 := pow_le_pow_right₀ hc'1 (by norm_num)
  have hA3 : A ≤ A ^ 3 := le_self_pow₀ hA1 (by norm_num)
  have hA23 : A * (1 + A) ≤ 2 * A ^ 3 := by
    nlinarith [hA1, sq_nonneg A, mul_nonneg hA0 (mul_nonneg hA0 hA0)]
  have hG25 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ hG1 (by norm_num)
  have hG45 : G ^ 4 ≤ G ^ 5 := pow_le_pow_right₀ hG1 (by norm_num)
  have hcB2 : cB ^ 2 ≤ cB ^ 3 := pow_le_pow_right₀ hcB (by norm_num)
  have hcB13 : cB ≤ cB ^ 3 := le_self_pow₀ hcB (by norm_num)
  have hcB3 : (1 : ℝ) ≤ cB ^ 3 := one_le_pow₀ hcB
  have hLB1 : (1 : ℝ) ≤ (LB + 1) ^ 3 := one_le_pow₀ (by linarith)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 5 * cB ^ 3 :=
    ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hLn : (1 : ℝ) ≤ (LB + 1) ^ 3 * nr := one_le_mul_of_one_le_of_one_le hLB1 hnr
  have h1 : 360 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 2 ≤ 360 * X := by
    calc 360 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 2
        = (360 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3) * (G ^ 2 * 1) := by ring
      _ ≤ (360 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3) * (G ^ 5 * cB ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hG25 hcB3 zero_le_one (by positivity))
            (by positivity)
      _ = 360 * X := by rw [hX]; ring
  have h2 : 6 * c' ^ 6 * G ^ 5 * cB ^ 2 * Cc * tn * A ≤ 6 * X := by
    have hin : c' ^ 6 * cB ^ 2 * A ≤ c' ^ 12 * cB ^ 3 * A ^ 3 :=
      mul_le_mul (mul_le_mul hc612 hcB2 (by positivity) (by positivity)) hA3 hA0 (by positivity)
    calc 6 * c' ^ 6 * G ^ 5 * cB ^ 2 * Cc * tn * A =
          (6 * G ^ 5 * Cc * tn) * (c' ^ 6 * cB ^ 2 * A) * 1 := by ring
      _ ≤ (6 * G ^ 5 * Cc * tn) * (c' ^ 12 * cB ^ 3 * A ^ 3) * ((LB + 1) ^ 3 * nr) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hin (by positivity)) hLn zero_le_one (by positivity)
      _ = 6 * X := by rw [hX]; ring
  have h3 : 6 * c' ^ 6 * G ^ 4 * cB * Cc * tn * A * (1 + A) ≤ 12 * X := by
    have hin : c' ^ 6 * cB * (A * (1 + A)) * G ^ 4 ≤ c' ^ 12 * cB ^ 3 * (2 * A ^ 3) * G ^ 5 :=
      mul_le_mul (mul_le_mul (mul_le_mul hc612 hcB13 hcB0 (by positivity)) hA23
        (by positivity) (by positivity)) hG45
        (by positivity) (by positivity)
    calc 6 * c' ^ 6 * G ^ 4 * cB * Cc * tn * A * (1 + A) =
          (6 * Cc * tn) * (c' ^ 6 * cB * (A * (1 + A)) * G ^ 4) * 1 := by ring
      _ ≤ (6 * Cc * tn) * (c' ^ 12 * cB ^ 3 * (2 * A ^ 3) * G ^ 5) * ((LB + 1) ^ 3 * nr) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hin (by positivity)) hLn zero_le_one (by positivity)
      _ = 12 * X := by rw [hX]; ring
  have h5 : 6 * c' ^ 6 * G ^ 5 * cB ^ 3 * A ≤ 6 * X := by
    have hin : c' ^ 6 * A ≤ c' ^ 12 * A ^ 3 := mul_le_mul hc612 hA3 hA0 (by positivity)
    have hLn' : (1 : ℝ) ≤ (LB + 1) ^ 3 * nr * Cc * tn :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hLn hCc1) htn
    calc 6 * c' ^ 6 * G ^ 5 * cB ^ 3 * A = (6 * G ^ 5 * cB ^ 3) * (c' ^ 6 * A) * 1 := by ring
      _ ≤ (6 * G ^ 5 * cB ^ 3) * (c' ^ 12 * A ^ 3) * ((LB + 1) ^ 3 * nr * Cc * tn) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hin (by positivity)) hLn' zero_le_one
            (by positivity)
      _ = 6 * X := by rw [hX]; ring
  have h1E := mul_le_mul_of_nonneg_right h1 hE0
  have h2E := mul_le_mul_of_nonneg_right h2 hE0
  have h3E := mul_le_mul_of_nonneg_right h3 hE0
  have h5E := mul_le_mul_of_nonneg_right h5 hE0
  have e3 : (6 * c' ^ 6 * G ^ 5 * cB ^ 2 * Cc * tn * A + 6 * c' ^ 6 * G ^ 4 * cB * Cc * tn * A *
      (1 + A) + 6 * c' ^ 6 * G ^ 5 * cB ^ 3 * A) * E
      = 6 * c' ^ 6 * G ^ 5 * cB ^ 2 * Cc * tn * A * E + 6 * c' ^ 6 * G ^ 4 * cB * Cc * tn * A *
        (1 + A) * E + 6 * c' ^ 6 * G ^ 5 * cB ^ 3 * A * E := by ring
  have hfin : (2000 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 5 * cB ^ 3) * E =
      2000 * X * E := by rw [hX]; ring
  rw [hfin]
  rw [e3] at hbg3
  have hXE := mul_nonneg hX0 hE0
  linarith

/-- Node rows of the swirl force of piece `n` after `t₁`: past a threshold in `N`, the swirl part of
the force has node time rows of order at most 1 with constant
`c ^ k₀ (log N) ^ (c ^ k₀) envScale n N ^ (-2β)`. -/
theorem nodeRowsFt_G_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (c : ℝ), c₀ ≤ c → c * Real.log p.N ^ c * Layer.lamPow p 1 ≤ p.N →
      ∀ (n : ℕ), 1 ≤ n → n < p.M →
      ∀ (mt : ℕ), mt ≤ 2 * p.M + 3 + p.M * (2 * p.M + 2) →
      (∀ n', 1 ≤ n' → n' ≤ n → ∀ (l : ℕ) (q : Fin 2),
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').th.g l q) i (mt + 2 * p.M + 2)
            (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
          Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').om.g l q) i (mt + 2 * p.M + 2)
            (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
                (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)))) →
      ∀ (l : ℕ) (q : Fin 2),
        Layer.NodeTimeRows (Icc t₁ B.τ) ((Ftilde Pr p R Nprev n).th.g l q) i mt
            (fun j m t ↦ (c ^ k₀ * Real.log p.N ^ (c ^ k₀) * envScale p R (n + 1) t) *
              (c ^ k₀ * Real.log p.N ^ (c ^ k₀) * Layer.lamPow p 1) ^ m *
              (Layer.rowG (c ^ k₀) j * (c ^ k₀ * (L + bbar * B.sigma κ)) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((Ftilde Pr p R Nprev n).th.g l q) i (min mt 1)
            (fun j m t ↦
              (c ^ k₀ * Real.log p.N ^ (c ^ k₀) * (envScale p R n t * p.N ^ (-(2 * p.β)))) *
              (c ^ k₀ * Real.log p.N ^ (c ^ k₀) * Layer.lamPow p 1) ^ m *
              (Layer.rowG (c ^ k₀) j * (c ^ k₀ * (L + bbar * B.sigma κ)) ^ j)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 2, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨k, hk1, cu, hcu2, Nu, hU⟩ := nodeRows_vM_recipe_ring g β Cg
  obtain ⟨kB, hkB1, cBc, _, NB, hBG⟩ := nodeRows_bgSplit_ring g β Cg
  obtain ⟨cX, hcX2, NX, hDX⟩ := nodeRows_dX_recipe_split_ring g β Cg
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = k + kB := ⟨_, rfl⟩
  obtain ⟨kT, hkT⟩ : ∃ kT : ℕ, kT = 20 * k' + 6 * M₀ + 60 := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ = kT + 3 * kB + 1 := ⟨_, rfl⟩
  have hk'1 : 1 ≤ k' := by omega
  have hk₀1 : 1 ≤ k₀ := by omega
  refine ⟨k₀, hk₀1, max (max cu (max cX cBc)) (3 * |Cg| + 16), ?_, max (max Nu NX) NB, ?_⟩
  · have : (16 : ℝ) ≤ 3 * |Cg| + 16 := by linarith [abs_nonneg Cg]
    exact le_trans (by norm_num) ((this).trans (le_max_right _ _))
  intro p hpβ hpN κ B R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB c hc hΛN n hn
      hnM mt hmt hIH l q
  have hcu : cu ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hcX : cX ≤ c :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcB : cBc ≤ c :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc
  have hcCg : 3 * |Cg| + 16 ≤ c := (le_max_right _ _).trans hc
  have hNu : Nu ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hNX : NX ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hNB : NB ≤ p.N := (le_max_right _ _).trans hpN
  have hc2 : 2 ≤ c := by linarith [abs_nonneg Cg]
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hG := hRH.gauge
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ), hG.N_ge]
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 < Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := by linarith
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hG1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hG0 : 0 ≤ p.gauge Cg := by linarith
  have hGdef : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 := Xt_le_gauge_ring g Cg p R K Nprev hRH
  have hMX1 : 1 ≤ p.gauge Cg ^ 2 := one_le_pow₀ hG1
  have hlam1' : Layer.lamPow p 1 = p.N ^ (2 * p.β) := by unfold Layer.lamPow; simp
  have hlam1 : 1 ≤ Layer.lamPow p 1 := by
    rw [hlam1']; exact Real.one_le_rpow hN1 (by have := p.β_pos; positivity)
  have hlam0 : 0 ≤ Layer.lamPow p 1 := by linarith
  have henv0 : ∀ k'' t, t ∈ Icc t₁ B.τ → 0 ≤ envScale p R k'' t := by
    intro k'' t ht
    unfold envScale
    have := (hA t (hera ht)).1
    have : 0 < p.thetaSeed := p.thetaSeed_pos
    have : 0 ≤ p.N ^ (-(p.β * ((k'' : ℝ) - 1))) := Real.rpow_nonneg hNpos.le _
    positivity
  have hν0 : 0 ≤ B.nu κ p.N := by
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hM : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  obtain ⟨A, hA'⟩ : ∃ A : ℝ, A = c * Real.log p.N ^ c := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [hA']; exact one_le_mul_of_one_le_of_one_le hc1 (Real.one_le_rpow hlog hc0)
  obtain ⟨ΛP, hΛP⟩ : ∃ ΛP : ℝ, ΛP = c * Real.log p.N ^ c * Layer.lamPow p 1 := ⟨_, rfl⟩
  have hΛP1 : Layer.lamPow p 1 ≤ ΛP := by
    rw [hΛP]; exact le_mul_of_one_le_left hlam0 (by rw [← hA']; exact hA1)
  have hΛP0 : 0 ≤ ΛP := hlam0.trans hΛP1
  have hΛPN : ΛP ≤ p.N := by rw [hΛP]; exact hΛN
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = c ^ k' := ⟨_, rfl⟩
  have hcc' : c ≤ c' := by rw [hc']; exact le_self_pow₀ hc1 (by omega)
  have hc'2 : 2 ≤ c' := hc2.trans hcc'
  have hc'1 : 1 ≤ c' := by linarith
  have hc'0 : 0 ≤ c' := by linarith
  have hckc' : c ^ k ≤ c' := by rw [hc']; exact pow_le_pow_right₀ hc1 (by omega)
  have hcBc' : c ^ kB ≤ c' := by rw [hc']; exact pow_le_pow_right₀ hc1 (by omega)
  have hcB1 : 1 ≤ c ^ kB := one_le_pow₀ hc1
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = c' * Real.log p.N ^ c' := ⟨_, rfl⟩
  have hCc1 : 1 ≤ Cc := by
    rw [hCc]; exact one_le_mul_of_one_le_of_one_le hc'1 (Real.one_le_rpow hlog hc'0)
  have hCc0 : 0 ≤ Cc := by linarith
  have hCck : c ^ k * Real.log p.N ^ (c ^ k) ≤ Cc := by
    rw [hCc]; exact mul_le_mul hckc' (Real.rpow_le_rpow_of_exponent_le hlog hckc')
        (Real.rpow_nonneg hlog0.le _) hc'0
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℝ, Rr = c' * (c * (L + bbar * B.sigma κ)) := ⟨_, rfl⟩
  have hRP : L + K.P ^ 2 ≤ c * (L + bbar * B.sigma κ) := by
    calc L + K.P ^ 2 ≤ L + L := by linarith [hBT.planar.P2_le]
      _ = 2 * L := by ring
      _ ≤ c * L := mul_le_mul_of_nonneg_right hc2 hL0
      _ ≤ c * (L + bbar * B.sigma κ) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hbbar hσ)) hc0
  have hRr0 : 0 ≤ Rr := by rw [hRr]; positivity
  have hRPRr : c * (L + bbar * B.sigma κ) ≤ Rr := by
    rw [hRr]; exact le_mul_of_one_le_left (by positivity) hc'1
  have hkRr : c ^ k * (c * (L + bbar * B.sigma κ)) ≤ Rr := by
    rw [hRr]; exact mul_le_mul_of_nonneg_right hckc' (by positivity)
  have hXRr : L + K.P ^ 2 ≤ Rr := hRP.trans hRPRr
  have hBRr : c ^ kB * L ≤ Rr := by
    calc c ^ kB * L ≤ c' * L := mul_le_mul_of_nonneg_right hcBc' hL0
      _ ≤ c' * (c * (L + bbar * B.sigma κ)) := mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right (sq_nonneg K.P)).trans hRP) hc'0
      _ = Rr := hRr.symm
  obtain ⟨Λs, hΛs⟩ : ∃ Λs : ℝ, Λs = Cc * ΛP := ⟨_, rfl⟩
  have hΛs1 : 1 ≤ Λs := by rw [hΛs]; exact one_le_mul_of_one_le_of_one_le hCc1 (hlam1.trans hΛP1)
  have hΛs0 : 0 < Λs := by linarith
  have hΛPΛs : ΛP ≤ Λs := by rw [hΛs]; exact le_mul_of_one_le_left hΛP0 hCc1
  have hCcΛs : Cc ≤ Λs := by rw [hΛs]; exact le_mul_of_one_le_right hCc0 (hlam1.trans hΛP1)
  have hG3Cc : 2 * p.gauge Cg ^ 3 ≤ Cc := by
    rw [hCc, hGdef, ← Real.rpow_natCast, ← Real.rpow_mul hlog0.le]
    have hexp : Cg * ((3 : ℕ) : ℝ) ≤ c' := by
      have : Cg ≤ |Cg| := le_abs_self Cg
      push_cast; linarith
    have h1 : Real.log p.N ^ (Cg * ((3 : ℕ) : ℝ)) ≤ Real.log p.N ^ c' :=
      Real.rpow_le_rpow_of_exponent_le hlog hexp
    have h0 : 0 ≤ Real.log p.N ^ (Cg * ((3 : ℕ) : ℝ)) := Real.rpow_nonneg hlog0.le _
    exact mul_le_mul hc'2 h1 h0 (by positivity)
  have hXΛs : 2 * p.gauge Cg ^ 2 * K.P ≤ Λs := by
    have : 2 * p.gauge Cg ^ 2 * K.P ≤ 2 * p.gauge Cg ^ 3 := by
      have h := mul_le_mul_of_nonneg_left hG.P (by positivity : (0 : ℝ) ≤ 2 * p.gauge Cg ^ 2)
      calc 2 * p.gauge Cg ^ 2 * K.P ≤ 2 * p.gauge Cg ^ 2 * p.gauge Cg := h
        _ = 2 * p.gauge Cg ^ 3 := by ring
    exact this.trans (hG3Cc.trans hCcΛs)
  have hPgΛs : c ^ kB * K.P ≤ Λs := by
    rw [hΛs]
    calc c ^ kB * K.P ≤ c' * p.gauge Cg := mul_le_mul hcBc' hG.P hP0 hc'0
      _ ≤ Cc * 1 := by
          rw [mul_one, hCc]
          refine mul_le_mul_of_nonneg_left ?_ hc'0
          rw [hGdef]; exact Real.rpow_le_rpow_of_exponent_le hlog
              (le_trans (le_abs_self Cg) (by linarith))
      _ ≤ Cc * ΛP := mul_le_mul_of_nonneg_left (hlam1.trans hΛP1) hCc0
  obtain ⟨hEc, hLp, hSc⟩ := nodeRowsFt_G_ring_aux_env Pr R K hRH hA hBT ht₁ ht₁τ hbbar hc2 (c' := c)
    (R' := c * (L + bbar * B.sigma κ)) le_rfl le_rfl (mt + 2 * p.M + 2) hIH
  obtain ⟨hE', -, hS'⟩ := nodeRowsFt_G_ring_aux_env Pr R K hRH hA hBT ht₁ ht₁τ hbbar hc2 (c' := c')
      (R' := Rr)
    hcc' hRPRr (mt + 2 * p.M + 2) hIH
  have hmt1 : mt + 1 ≤ mt + 2 * p.M + 2 := by omega
  have hmtU : mt + 1 + 2 * p.M ≤ mt + 2 * p.M + 2 := by omega
  have hLBn : (pieceFam Pr p R Nprev n n).th.L ≤ 2 ^ (n + 1) ∧
      (pieceFam Pr p R Nprev n n).om.L ≤ 2 ^ (n + 1) :=
    ⟨(hLp n hn le_rfl).1.trans (Nat.pow_le_pow_right (by norm_num) (by omega)),
     (hLp n hn le_rfl).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
  have hLBs : (sumTo (pieceFam Pr p R Nprev n) n).th.L ≤ 2 ^ (n + 1) ∧
      (sumTo (pieceFam Pr p R Nprev n) n).om.L ≤ 2 ^ (n + 1) ∧
      (sumTo (pieceFam Pr p R Nprev n) (n - 1)).om.L ≤ 2 ^ (n + 1) :=
    ⟨(hSc n le_rfl).1.trans (Nat.pow_le_pow_right (by norm_num) (by omega)),
     (hSc n le_rfl).2.1.trans (Nat.pow_le_pow_right (by norm_num) (by omega)),
     (hSc (n - 1) (by omega)).2.1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
  obtain ⟨aZ, haZ⟩ : ∃ aZ : ℝ → ℝ, aZ = fun t ↦ A * max (envScale p R n t) 0 := ⟨_, rfl⟩
  have haZ0 : ∀ t, 0 ≤ aZ t := fun t ↦ by rw [haZ]; positivity
  have haZeq : ∀ t ∈ Icc t₁ B.τ, aZ t = c * Real.log p.N ^ c * envScale p R n t := fun t ht ↦ by
    cas
  obtain ⟨aZω, haZω⟩ : ∃ aZω : ℝ → ℝ, aZω = fun t ↦ |B.nu κ p.N| * 2 ^ n * aZ t := ⟨_, rfl⟩
  have haZω0 : ∀ t, 0 ≤ aZω t := fun t ↦ by rw [haZω]; have := haZ0 t; positivity
  obtain ⟨aSθ, haSθ⟩ : ∃ aSθ : ℝ, aSθ = (n : ℝ) * (c * Real.log p.N ^ c * (32 * p.thetaPark)) :=
    ⟨_, rfl⟩
  have hTpark : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have haSθ0 : 0 ≤ aSθ := by rw [haSθ]; positivity
  obtain ⟨aSω, haSω⟩ : ∃ aSω : ℝ, aSω = |B.nu κ p.N| * 2 ^ (n + 1) * aSθ := ⟨_, rfl⟩
  have haSω0 : 0 ≤ aSω := by rw [haSω]; positivity
  have hrow' : ∀ j, 0 ≤ Layer.rowG c' j := fun j ↦ by unfold Layer.rowG; positivity
  have hrowc : ∀ j, 0 ≤ Layer.rowG c j := fun j ↦ by unfold Layer.rowG; positivity
  have hZθ : ∀ (l' : ℕ) (q' : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev n n).th.g l' q') i (mt + 1)
      (fun j m t ↦ aZ t * ΛP ^ m * (Layer.rowG c' j * Rr ^ j)) := fun l' q' ↦
    Layer.nodeRows_mono (hE' n hn le_rfl l' q').1 le_rfl hmt1 fun j _ m _ t ht ↦
      le_of_eq (by rw [haZeq t ht, hΛP])
  have hSθ : ∀ (l' : ℕ) (q' : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ) ((sumTo (pieceFam Pr p R Nprev n) n).th.g l' q') i
      (mt + 1) (fun j m _ ↦ aSθ * ΛP ^ m * (Layer.rowG c' j * Rr ^ j)) := fun l' q' ↦
    Layer.nodeRows_mono ((hS' n le_rfl).2.2 l' q').1 le_rfl hmt1 fun j _ m _ t _ ↦
      le_of_eq (by rw [haSθ, hΛP])
  have hSωle : ∀ (n'' : ℕ), n'' ≤ n → ∀ (X : ℝ), 0 ≤ X →
      |B.nu κ p.N| * 2 ^ n'' * ((n'' : ℝ) * (c * Real.log p.N ^ c * (32 * p.thetaPark))) *
          X ≤ aSω * X := by
    intro n'' hn'' X hX
    refine mul_le_mul_of_nonneg_right ?_ hX
    rw [haSω, haSθ]
    have h2 : (2 : ℝ) ^ n'' ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hn1 : (n'' : ℝ) ≤ n := by exact_mod_cast hn''
    calc |B.nu κ p.N| * 2 ^ n'' * ((n'' : ℝ) * (c * Real.log p.N ^ c * (32 * p.thetaPark)))
        = (2 ^ n'' * (n'' : ℝ)) *
          (|B.nu κ p.N| * (c * Real.log p.N ^ c * (32 * p.thetaPark))) := by ring
      _ ≤ (2 ^ (n + 1) * (n : ℝ)) * (|B.nu κ p.N| * (c * Real.log p.N ^ c * (32 * p.thetaPark))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2 hn1 (Nat.cast_nonneg _) (by positivity))
            (by positivity)
      _ = _ := by ring
  have hU1 := fun (l' : ℕ) (hl' : l' ≤ (pieceFam Pr p R Nprev n n).om.L) (d s' : Fin 2) ↦
    hU p hpβ hNu R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB c hcu
      (pieceFam Pr p R Nprev n n).om i
      (Nat.le_succ i) mt hmt l' aZω haZω0 ΛP (c * (L + bbar * B.sigma κ)) hΛP1 hΛPN hRP
      (fun q' ↦ Layer.nodeRows_mono ((hEc n hn le_rfl l' q').2.2 hl') le_rfl hmtU fun j _ m _ t ht ↦
        le_of_eq (by rw [haZω]; simp only; rw [haZeq t ht, hΛP])) d s'
  have hU2 :=
    fun (l' : ℕ) (hl' : l' ≤ (sumTo (pieceFam Pr p R Nprev n) (n - 1)).om.L) (d s' : Fin 2) ↦
    hU p hpβ hNu R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB c hcu
      (sumTo (pieceFam Pr p R Nprev n) (n - 1)).om i (Nat.le_succ i) mt hmt l' (fun _ ↦ aSω)
        (fun _ ↦ haSω0) ΛP
      (c * (L + bbar * B.sigma κ)) hΛP1 hΛPN hRP
      (fun q' ↦ Layer.nodeRows_mono (((hSc (n - 1) (by omega)).2.2 l' q').2.2 hl') le_rfl hmtU
        fun j _ m _ t _ ↦ by
        rw [hΛP, mul_assoc, mul_assoc aSω]; exact hSωle (n - 1) (by omega) _
            (by have := hrowc j; positivity)) d s'
  have lift3 : ∀ (f : ℝ → R2 → ℝ) (a : ℝ → ℝ), (∀ t, 0 ≤ a t) →
      Layer.NodeTimeRows (Icc t₁ B.τ) f i mt (fun j m t ↦
        (c ^ k * Real.log p.N ^ (c ^ k) * p.N⁻¹ * a t) *
        (c ^ k * Real.log p.N ^ (c ^ k) * ΛP) ^ m *
          (Layer.rowG (c ^ k) j * (c ^ k * (c * (L + bbar * B.sigma κ))) ^ j)) →
      Layer.NodeTimeRows (Icc t₁ B.τ) f i mt (fun j m t ↦
        (Cc * p.N⁻¹ * a t) * (Cc * ΛP) ^ m * (Layer.rowG c' j * Rr ^ j)) := by
    intro f a ha hf
    refine Layer.nodeRows_mono hf le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    have hr : Layer.rowG (c ^ k) j ≤ Layer.rowG c' j := pow_le_pow_left₀ (by positivity) hckc' _
    have hr0 : 0 ≤ Layer.rowG (c ^ k) j := by unfold Layer.rowG; positivity
    have := ha t
    have hN' : 0 ≤ p.N⁻¹ := by positivity
    have h1 : c ^ k * Real.log p.N ^ (c ^ k) * p.N⁻¹ * a t ≤ Cc * p.N⁻¹ * a t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCck hN') (ha t)
    have h2 : (c ^ k * Real.log p.N ^ (c ^ k) * ΛP) ^ m ≤ (Cc * ΛP) ^ m :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hCck hΛP0) m
    have h3 : Layer.rowG (c ^ k) j * (c ^ k * (c * (L + bbar * B.sigma κ))) ^ j ≤
        Layer.rowG c' j * Rr ^ j :=
      mul_le_mul hr (pow_le_pow_left₀ (by positivity) hkRr j) (by positivity) (hrow' j)
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
        (by positivity)
  obtain ⟨-, -, -, -, hdX⟩ :=
    hDX p hpβ hNX R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB (p.gauge Cg ^ 2) hMX hMX1
  have hX : ∀ d : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x) i mt
      (fun j m t ↦ ‖R.xiN t‖ * (2 * p.gauge Cg ^ 2 * K.P) ^ m * (Layer.rowG c' j * Rr ^ j)) := by
    intro d
    refine Layer.nodeRows_mono (hdX mt d) (Nat.le_succ i) le_rfl fun j _ m _ t _ ↦ ?_
    have hr : Layer.rowG cX j ≤ Layer.rowG c' j := pow_le_pow_left₀ (by linarith) (hcX.trans hcc') _
    have hr0 : 0 ≤ Layer.rowG cX j := by unfold Layer.rowG; exact pow_nonneg (by linarith) _
    exact mul_le_mul_of_nonneg_left
        (mul_le_mul hr (pow_le_pow_left₀ (by positivity) hXRr j) (by positivity) (hr0.trans hr))
      (by positivity)
  have hBGi := fun (d : Fin 2) ↦
      hBG p hpβ hNB R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB c hcB i le_rfl mt hmt d
  have liftB : ∀ (P : ℕ → Prop) [DecidablePred P] (j m : ℕ),
      (if P m then
        (c ^ kB * K.P ^ 3) * (c ^ kB * K.P) ^ m *
            (Layer.rowG (c ^ kB) j * (c ^ kB * L) ^ j) else 0) ≤
      (if P m then
            (c ^ kB * K.P ^ 3) * (c ^ kB * K.P) ^ m * (Layer.rowG c' j * Rr ^ j) else 0) := by
    intro P _ j m
    split_ifs
    · have hr : Layer.rowG (c ^ kB) j ≤ Layer.rowG c' j := pow_le_pow_left₀ (by positivity) hcBc' _
      have hr0 : 0 ≤ Layer.rowG (c ^ kB) j := by unfold Layer.rowG; positivity
      exact mul_le_mul_of_nonneg_left
          (mul_le_mul hr (pow_le_pow_left₀ (by positivity) hBRr j) (by positivity) (hr0.trans hr))
        (by positivity)
    · exact le_rfl
  have hbgTh : ∀ d : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
      pd d (B.PMTh p.M t) x - pd d (B.PMTh 1 t) x) i mt
      (fun j m _ ↦
        if 1 ≤ m then
          (c ^ kB * K.P ^ 3) * (c ^ kB * K.P) ^ m * (Layer.rowG c' j * Rr ^ j) else 0) :=
        fun d ↦
    Layer.nodeRows_mono (hBGi d).1 le_rfl le_rfl fun j _ m _ t _ ↦ liftB _ j m
  have hbgU : ∀ d : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
      B.PMU p.M t x d - B.PMU 1 t x d) i mt
      (fun j m _ ↦
        if 2 ≤ m then
          (c ^ kB * K.P ^ 3) * (c ^ kB * K.P) ^ m * (Layer.rowG c' j * Rr ^ j) else 0) :=
        fun d ↦
    Layer.nodeRows_mono (hBGi d).2.1 le_rfl le_rfl fun j _ m _ t _ ↦ liftB _ j m
  have hbgG : ∀ d : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ B.G t d) i mt
      (fun j m _ ↦ if m = 0 then (c ^ kB * K.P ^ 3) * (Layer.rowG c' j * Rr ^ j) else 0) :=
        fun d ↦ by
    refine Layer.nodeRows_mono (hBGi d).2.2.2.1 le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    split_ifs
    · have hr : Layer.rowG (c ^ kB) j ≤ Layer.rowG c' j := pow_le_pow_left₀ (by positivity) hcBc' _
      have hr0 : 0 ≤ Layer.rowG (c ^ kB) j := by unfold Layer.rowG; positivity
      exact mul_le_mul_of_nonneg_left
          (mul_le_mul hr (pow_le_pow_left₀ (by positivity) hBRr j) (by positivity) (hr0.trans hr))
        (by positivity)
    · exact le_rfl
  have hΛPpos : 0 < ΛP := lt_of_lt_of_le (by linarith) hΛP1
  have hW : ∀ (d : Fin 2) (l' : ℕ) (s' : Fin 2), l' ≤ (pieceFam Pr p R Nprev n n).om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ)
        ((wMpres g B.xc p.M R.X p.N (R.xi p.N) (pieceFam Pr p R Nprev n n).om d).g l' s') i mt
      (fun j m t ↦ (Cc * p.N⁻¹ * aZω t * (ΛP⁻¹ + ΛP * p.N⁻¹)) * (Cc * ΛP) ^ m *
        (Layer.rowG c' j * Rr ^ j)) := by
    intro d l' s' hl'
    refine Layer.nodeRows_mono (hU1 l' hl' d s').2.2.2.1 le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    have hr : Layer.rowG (c ^ k) j ≤ Layer.rowG c' j := pow_le_pow_left₀ (by positivity) hckc' _
    have hr0 : 0 ≤ Layer.rowG (c ^ k) j := by unfold Layer.rowG; positivity
    have := haZω0 t
    have hN' : 0 ≤ p.N⁻¹ := by positivity
    have hpm : (if 1 ≤ m then ΛP⁻¹ else 0) + ΛP * p.N⁻¹ ≤ ΛP⁻¹ + ΛP * p.N⁻¹ := by
      split_ifs
      · exact le_rfl
      · have : 0 ≤ ΛP⁻¹ := by positivity
        linarith
    have hpm0 : 0 ≤ (if 1 ≤ m then ΛP⁻¹ else 0) + ΛP * p.N⁻¹ := by positivity
    have h1 : c ^ k * Real.log p.N ^ (c ^ k) * p.N⁻¹ * aZω t *
        ((if 1 ≤ m then ΛP⁻¹ else 0) + ΛP * p.N⁻¹) ≤
        Cc * p.N⁻¹ * aZω t * (ΛP⁻¹ + ΛP * p.N⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCck hN') (haZω0 t)) hpm
        hpm0 (by positivity)
    have h2 : (c ^ k * Real.log p.N ^ (c ^ k) * ΛP) ^ m ≤ (Cc * ΛP) ^ m :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hCck hΛP0) m
    have h3 : Layer.rowG (c ^ k) j * (c ^ k * (c * (L + bbar * B.sigma κ))) ^ j ≤
        Layer.rowG c' j * Rr ^ j :=
      mul_le_mul hr (pow_le_pow_left₀ (by positivity) hkRr j) (by positivity) (hrow' j)
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
        (by positivity)
  have hsplit : ∀ (P : Analysis.Pres) (m : Fin 2) (l' : ℕ) (s' : Fin 2) (t : ℝ) (x : R2),
      (vMpres g B.xc p.M R.X p.N P m).g l' s' t x =
        (Layer.uMpresLead R.X p.N P m).g l' s' t x +
          (vMpresSub g B.xc p.M R.X p.N P m).g l' s' t x := by
    intro P m l' s' t x; simp [vMpresSub]
  have hΘraw := nodeRowsFt_G_ring_aux_th ht₁τ hc'2 R hNpos.le (pieceFam Pr p R Nprev n) n (i := i)
      mt (2 ^ (n + 1))
    (fun P m ↦ vMpres g B.xc p.M R.X p.N P m) (fun P m ↦ vMpresSub g B.xc p.M R.X p.N P m)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    hsplit (fun _ _ ↦ rfl) rfl hLBn.2 hLBs.1 hLBs.2.2 hLBn.1 haZ0 haZω0
    (aW := fun t ↦ Cc * p.N⁻¹ * aZω t * (ΛP⁻¹ + ΛP * p.N⁻¹)) (fun t ↦ by
      have := haZω0 t; positivity)
    haSθ0 haSω0 hCc0 hΛP0 hΛPΛs (le_of_eq hΛs.symm) (aB := c ^ kB * K.P ^ 3)
      (aG := c ^ kB * K.P ^ 3) (by positivity)
    (by positivity) (Pg := c ^ kB * K.P) (by positivity) hPgΛs (GX := 2 * p.gauge Cg ^ 2 * K.P)
      (by positivity) hXΛs hΛs0 hRr0
    hZθ hSθ
    (fun d l' s' hl' ↦ lift3 _ _ haZω0 (hU1 l' hl' d s').2.1)
    (fun d l' s' hl' ↦ Layer.nodeRows_mono (lift3 _ (fun t ↦ ΛP * p.N⁻¹ * aZω t) (fun t ↦ by
      have := haZω0 t; positivity)
        (Layer.nodeRows_mono (hU1 l' hl' d s').2.2.1 le_rfl le_rfl fun j _ m _ t _ ↦
          le_of_eq (by ring)))
      le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring))
    (fun d l' s' hl' ↦ lift3 _ _ haZω0 (hU1 l' hl' d s').1)
    (fun d l' s' hl' ↦ lift3 _ _ (fun _ ↦ haSω0) (hU2 l' hl' d s').2.1)
    (fun d l' s' hl' ↦ Layer.nodeRows_mono
          (lift3 _ (fun _ ↦ ΛP * p.N⁻¹ * aSω) (fun _ ↦ by positivity)
        (Layer.nodeRows_mono (hU2 l' hl' d s').2.2.1 le_rfl le_rfl fun j _ m _ t _ ↦
          le_of_eq (by ring)))
      le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring))
    hW hbgTh hbgU hbgG hX l q
  obtain ⟨cT, hcTdef⟩ : ∃ cT : ℝ, cT = c ^ k₀ := ⟨_, rfl⟩
  obtain ⟨LT, hLTdef⟩ : ∃ LT : ℝ, LT = Real.log p.N ^ (c ^ k₀) := ⟨_, rfl⟩
  have hLT0 : 0 ≤ LT := by rw [hLTdef]; exact Real.rpow_nonneg hlog0.le _
  have hk'k₀ : k' ≤ k₀ := by omega
  have hc'T : c' ≤ cT := by rw [hc', hcTdef]; exact pow_le_pow_right₀ hc1 hk'k₀
  have hRrT : Rr ≤ cT * (L + bbar * B.sigma κ) := by
    rw [hRr, hc', hcTdef, ← mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 (by omega)) hΘ0
  have hnM' : n ≤ M₀ := by rw [← hM]; omega
  have hΛ4 : 4 * Λs ≤ cT * LT * Layer.lamPow p 1 := by
    rw [hΛs, hCc, hΛP, hc', hcTdef, hLTdef]
    have h := Layer.nodeRowsFt_all_aux_polyΛ (k := k') (k₀ := k₀) hc2 hlog hlam0 hk'1 (by omega)
    simpa only [mul_assoc] using h
  have hBθ : 2000 * c' ^ 12 * ((((2 ^ (n + 1) : ℕ) : ℝ)) + 1) ^ 3 * (2 : ℝ) ^ n * (16 * (n : ℝ)) *
      Cc * A ^ 3 * p.gauge Cg ^ 5 * (c ^ kB) ^ 3
      ≤ cT * LT := by
    have h := Layer.nodeRowsFt_all_aux_polyTh (LN := Real.log p.N) (Cg := Cg) (n := n) (k := k')
        (M₀ := M₀) (k₀ := kT)
      hc2 hlog hcCg hk'1 hnM' hkT
    rw [hc', hCc, hc', hA', hGdef, hcTdef, hLTdef]
    have hc16 : (16 : ℝ) ≤ c := by linarith [abs_nonneg Cg]
    have hkk : c ^ kT * Real.log p.N ^ (c ^ kT) * (c ^ kB) ^ 3 * 16 ≤
        c ^ k₀ * Real.log p.N ^ (c ^ k₀) := by
      rw [hk₀, pow_add, pow_add, pow_one, ← pow_mul, mul_comm kB 3]
      have hL : Real.log p.N ^ (c ^ kT) ≤ Real.log p.N ^ (c ^ kT * c ^ (3 * kB) * c) :=
        Real.rpow_le_rpow_of_exponent_le hlog (by
          have h1 : (1 : ℝ) ≤ c ^ (3 * kB) * c :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) hc1
          calc c ^ kT = c ^ kT * 1 := (mul_one _).symm
            _ ≤ c ^ kT * (c ^ (3 * kB) * c) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = c ^ kT * c ^ (3 * kB) * c := by ring)
      calc c ^ kT * Real.log p.N ^ (c ^ kT) * c ^ (3 * kB) * 16
          ≤ c ^ kT * Real.log p.N ^ (c ^ kT) * c ^ (3 * kB) * c :=
            mul_le_mul_of_nonneg_left hc16 (by positivity)
        _ = (c ^ kT * c ^ (3 * kB) * c) * Real.log p.N ^ (c ^ kT) := by ring
        _ ≤ (c ^ kT * c ^ (3 * kB) * c) * Real.log p.N ^ (c ^ kT * c ^ (3 * kB) * c) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
    calc 2000 * (c ^ k') ^ 12 * ((((2 ^ (n + 1) : ℕ) : ℝ)) + 1) ^ 3 * (2 : ℝ) ^ n * (16 * (n : ℝ)) *
          (c ^ k' * Real.log p.N ^ (c ^ k')) *
          (c * Real.log p.N ^ c) ^ 3 * (Real.log p.N ^ Cg) ^ 5 * (c ^ kB) ^ 3
        = (2000 * (c ^ k') ^ 12 * ((((2 ^ (n + 1) : ℕ) : ℝ)) + 1) ^ 3 * (2 : ℝ) ^ n * (n : ℝ) *
          (c ^ k' * Real.log p.N ^ (c ^ k')) *
          (c * Real.log p.N ^ c) ^ 3 * (Real.log p.N ^ Cg) ^ 5) * (c ^ kB) ^ 3 * 16 := by ring
      _ ≤ (c ^ kT * Real.log p.N ^ (c ^ kT)) * (c ^ kB) ^ 3 * 16 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by norm_num)
      _ = c ^ kT * Real.log p.N ^ (c ^ kT) * (c ^ kB) ^ 3 * 16 := by ring
      _ ≤ c ^ k₀ * Real.log p.N ^ (c ^ k₀) := hkk
  have hξG : ∀ t ∈ Icc t₁ B.τ, ‖R.xiN t‖ ≤ p.gauge Cg := fun t ht ↦ by
    have h1 := (hRH.stretch t (hera ht)).2
    have h2 : (6.5 : ℝ) / p.psi0 ≤ 10 / p.psi0 :=
      div_le_div_of_nonneg_right (by norm_num) hG.psi0_pos.le
    exact h1.trans (h2.trans hG.gammaStar)
  have hsqrtG : Real.sqrt (p.gauge Cg) ≤ p.gauge Cg := by
    calc Real.sqrt (p.gauge Cg) ≤
          Real.sqrt (p.gauge Cg ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hG1 (by norm_num))
      _ = p.gauge Cg := Real.sqrt_sq hG0
  have hνNG : |B.nu κ p.N| ≤ p.N * p.gauge Cg := by
    rw [abs_of_nonneg hν0]
    change p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * p.gauge Cg
    refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    have h1 : κ / B.Aflat ≤ p.gauge Cg := (div_le_self hG.kappa.1.le hG.Aflat.1).trans hG.kappa.2.1
    exact (Real.sqrt_le_sqrt h1).trans hsqrtG
  have haSθ' : aSθ = (16 * (n : ℝ)) * (A * (2 * p.N ^ (-1 + p.β))) := by
    rw [haSθ, hA']; unfold Layer.LayerParams.thetaPark; ring
  have haSω' : aSω = |B.nu κ p.N| * (2 * (2 : ℝ) ^ n) * aSθ := by rw [haSω, pow_succ]; ring
  have haZω' : ∀ t, aZω t = |B.nu κ p.N| * (2 : ℝ) ^ n * aZ t := fun t ↦ by rw [haZω]
  have htn : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hLB1 : (1 : ℝ) ≤ (((2 ^ (n + 1) : ℕ) : ℝ)) := by exact_mod_cast Nat.one_le_two_pow
  have hnr : (1 : ℝ) ≤ 16 * (n : ℝ) := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hNβ : ∀ t ∈ Icc t₁ B.τ, envScale p R n t * p.N ^ (-(2 * p.β)) ≤ envScale p R (n + 1) t := by
    intro t ht
    have hsucc : envScale p R (n + 1) t = envScale p R n t * p.N ^ (-p.β) := by
      unfold envScale
      rw [show (-(p.β * (((n + 1 : ℕ) : ℝ) - 1))) = -(p.β * ((n : ℝ) - 1)) +
          (-p.β) by push_cast; ring, Real.rpow_add hNpos]
      ring
    rw [hsucc]
    refine mul_le_mul_of_nonneg_left ?_ (henv0 n t ht)
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_pos])
  have hPG3 : c ^ kB * K.P ^ 3 ≤ c ^ kB * p.gauge Cg ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 hG.P 3) (by positivity)
  have hΘP := fun t (ht : t ∈ Icc t₁ B.τ) ↦
    nodeRowsFt_G_ring_aux_abs (N := p.N) (β := p.β) (A := A) (Cc := Cc) (lam := Layer.lamPow p 1)
      (ΛP := ΛP) (Λs := Λs)
      (En := envScale p R n t) (E := envScale p R n t * p.N ^ (-(2 * p.β)))
      (ν := |B.nu κ p.N|) (aZt := aZ t)
      (aZωt := aZω t) (aWt := Cc * p.N⁻¹ * aZω t * (ΛP⁻¹ + ΛP * p.N⁻¹)) (aSθ := aSθ)
      (aSω := aSω) (ξ := ‖R.xiN t‖) (KP := K.P) (G := p.gauge Cg) (c' := c')
      (LB := (((2 ^ (n + 1) : ℕ) : ℝ))) (nr := 16 * (n : ℝ))
      (tn := (2 : ℝ) ^ n) (aB := c ^ kB * K.P ^ 3) (Pg := c ^ kB * K.P)
      (aG := c ^ kB * K.P ^ 3) (cB := c ^ kB)
      hN1 p.β_pos p.β_le hA1 hCc1 hc'1 hlam1' (by rw [hΛP, hA']) hΛPN hΛs (henv0 n t ht)
      rfl ((haZeq t ht).trans (by rw [hA'])) (haZω' t) htn (abs_nonneg _) hνNG rfl
      haSθ' hnr haSω' (norm_nonneg _) (hξG t ht) K.P_one hG.P hG1 hLB1 hcB1
      hPG3 (by positivity) (mul_le_mul_of_nonneg_left hG.P (by positivity)) hPG3
  have hΘfin := Layer.nodeRowsFt_all_aux_shape (W := fun _ ↦ (1 : ℝ))
      (E := fun t ↦ envScale p R (n + 1) t) (cT := cT) (LT := LT)
    (lam := Layer.lamPow p 1) (Θ := L + bbar * B.sigma κ) hc'1 hc'T (fun _ _ ↦ zero_le_one)
      (fun t ht ↦ henv0 (n + 1) t ht) hLT0 hlam0
    hΘ0 (by positivity) hΛ4 hRr0 hRrT (fun t ht ↦ by
      refine (hΘP t ht).trans ?_
      rw [one_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (hNβ t ht) (by positivity)) ?_
      refine mul_le_mul_of_nonneg_right hBθ (henv0 (n + 1) t ht)) hΘraw
  have hΘfin2 := Layer.nodeRowsFt_all_aux_shape (W := fun _ ↦ (1 : ℝ))
      (E := fun t ↦ envScale p R n t * p.N ^ (-(2 * p.β)))
    (cT := cT) (LT := LT) (lam := Layer.lamPow p 1)
      (Θ := L + bbar * B.sigma κ) hc'1 hc'T (fun _ _ ↦ zero_le_one)
    (fun t ht ↦ by have := henv0 n t ht; positivity) hLT0 hlam0 hΘ0 (by positivity) hΛ4 hRr0
      hRrT (fun t ht ↦ by
      refine (hΘP t ht).trans ?_
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right hBθ (by have := henv0 n t ht; positivity))
    (Layer.nodeRows_mono hΘraw le_rfl (min_le_left mt 1) fun _ _ _ _ _ _ ↦ le_rfl)
  exact ⟨Layer.nodeRows_mono hΘfin le_rfl le_rfl fun j _ m _ t _ ↦
      le_of_eq (by rw [hcTdef, hLTdef]; ring),
    Layer.nodeRows_mono hΘfin2 le_rfl le_rfl fun j _ m _ t _ ↦
      le_of_eq (by rw [hcTdef, hLTdef]; ring)⟩

end Layer
end Ring
end EulerBlowup
