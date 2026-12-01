/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Layer.TimeRates.NodesB.ModelVelocity

/-!
# Node rows of products of presentations and the quadratic rows

Node rows of the coefficients of sums, products and dot products of presentations follow from node
rows of their bands (`nodeRows_coef_bands`, `nodeRows_presAdd_bands`, `nodeRows_presMul_bands`,
`nodeRows_presDot_bands`). They give the node rows of the frozen wave row `FtTh_frozen`
(`nodeRowsFt_frozen`) and, through the product of the model velocity with a gradient
(`nodeRows_quadDot`), of the quadratic rows `FtTh_quad` and `FtOm_quad` of a piece
(`nodeRowsFt_quadTh`, `nodeRowsFt_quadOm`). `nodeRowsFt_aux_famRows` passes node rows from the
pieces to the piece family of a layer and its partial sums.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

/-- Node rows of the truncated coefficient `P.coef l s` for every `l`, from node rows of the
coefficients `P.g l s` of the bands `l ≤ L` only. Above `L` the coefficient is zero. -/
private theorem nodeRows_coef_bands {a b : ℝ} (P : Analysis.Pres) (s : Fin 2) {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ}
    (hP : ∀ l, l ≤ P.L → NodeTimeRows (Icc a b) (P.g l s) jm mt A) (l : ℕ) :
    NodeTimeRows (Icc a b) (P.coef l s) jm mt A := by
  by_cases h : l ≤ P.L
  · exact nodeRows_coef P l s (hP l h)
  · have : P.coef l s = fun _ _ ↦ (0 : ℝ) := by funext t x; simp [Analysis.Pres.coef, h]
    rw [this]; exact nodeRows_zero_le _ (nodeRows_nonneg (hP 0 (Nat.zero_le _)))

/-- Node rows of a coefficient of the sum `P + Q` of two presentations, the bounds added, from node
rows of the bands of `P` and `Q`. -/
theorem nodeRows_presAdd_bands {a b : ℝ} (hab : a < b) (P Q : Analysis.Pres) (s : Fin 2) {jm mt : ℕ}
    {A B : ℕ → ℕ → ℝ → ℝ} (hP : ∀ l, l ≤ P.L → NodeTimeRows (Icc a b) (P.g l s) jm mt A)
    (hQ : ∀ l, l ≤ Q.L → NodeTimeRows (Icc a b) (Q.g l s) jm mt B) (l : ℕ) :
    NodeTimeRows (Icc a b) ((Analysis.Pres.add P Q).g l s) jm mt
      (fun j m t ↦ A j m t + B j m t) := by
  exact nodeRows_add hab (nodeRows_coef_bands P s hP l) (nodeRows_coef_bands Q s hQ l)

/-- Node rows of a coefficient of the product `P Q` of two presentations whose bands have node rows
of the shape `a(t) Λᵢ^m rowG c j Rᵢ^j`, with `Λᵢ ≤ Λ` and `Rᵢ ≤ R`. The product has node rows
`2 (L_P + 1)(L_Q + 1) 3 c^6 aP aQ (2Λ)^m rowG c j R^j`. Only the bands up to the number of harmonics
need rows. -/
theorem nodeRows_presMul_bands {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) (P Q : Analysis.Pres)
    (l : ℕ) (s : Fin 2)
    {jm mt : ℕ} {aP aQ : ℝ → ℝ} (haP : ∀ t, 0 ≤ aP t) (haQ : ∀ t, 0 ≤ aQ t)
    {Λ₁ Λ₂ Λ R₁ R₂ R : ℝ} (hΛ1 : 0 ≤ Λ₁)
    (hΛ1' : Λ₁ ≤ Λ) (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ) (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R) (hR2 : 0 ≤ R₂)
    (hR2' : R₂ ≤ R)
    (hP : ∀ (l₁ : ℕ) (q : Fin 2), l₁ ≤ P.L →
      NodeTimeRows (Icc a b) (P.g l₁ q) jm mt (fun j m t ↦ aP t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hQ : ∀ (l₂ : ℕ) (q : Fin 2), l₂ ≤ Q.L →
      NodeTimeRows (Icc a b) (Q.g l₂ q) jm mt (fun j m t ↦ aQ t * Λ₂ ^ m * (rowG c j * R₂ ^ j))) :
    NodeTimeRows (Icc a b) ((Analysis.Pres.mul P Q).g l s) jm mt
      (fun j m t ↦ (2 * ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (3 * c ^ 6 * (aP t * aQ t))) * (2 * Λ) ^
        m * (rowG c j * R ^ j)) := by
  obtain ⟨P', hP'⟩ : ∃ P' : Analysis.Pres, P' = ⟨P.L, P.coef⟩ := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q' : Analysis.Pres, Q' = ⟨Q.L, Q.coef⟩ := ⟨_, rfl⟩
  have hPg : ∀ l₁ ∈ Finset.range (P.L + 1), ∀ q t x, P'.g l₁ q t x = P.g l₁ q t x := by
    intro l₁ hl₁ q t x
    rw [hP']; simp [Analysis.Pres.coef, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₁)]
  have hQg : ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ q t x, Q'.g l₂ q t x = Q.g l₂ q t x := by
    intro l₂ hl₂ q t x
    rw [hQ']; simp [Analysis.Pres.coef, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₂)]
  have hPL : P'.L = P.L := by rw [hP']
  have hQL : Q'.L = Q.L := by rw [hQ']
  have heq : (Analysis.Pres.mul P Q).g l s = (Analysis.Pres.mul P' Q').g l s := by
    funext t x
    unfold Analysis.Pres.mul
    simp only [hPL, hQL]
    refine Finset.sum_congr rfl fun l₁ hl₁ ↦ Finset.sum_congr rfl fun l₂ hl₂ ↦ ?_
    simp only [hPg l₁ hl₁, hQg l₂ hl₂]
  have hP'' : ∀ (l₁ : ℕ) (q : Fin 2), NodeTimeRows (Icc a b) (P'.g l₁ q) jm mt (fun j m t ↦
      aP t * Λ₁ ^ m * (rowG c j * R₁ ^ j)) := by
    intro l₁ q; rw [hP']; exact nodeRows_coef_bands P q (fun l hl ↦ hP l q hl) l₁
  have hQ'' : ∀ (l₂ : ℕ) (q : Fin 2), NodeTimeRows (Icc a b) (Q'.g l₂ q) jm mt (fun j m t ↦
      aQ t * Λ₂ ^ m * (rowG c j * R₂ ^ j)) := by
    intro l₂ q; rw [hQ']; exact nodeRows_coef_bands Q q (fun l hl ↦ hQ l q hl) l₂
  rw [heq, ← hPL, ← hQL]
  exact nodeRows_presMul hab hc P' Q' l s haP haQ hΛ1 hΛ1' hΛ2 hΛ2' hR1 hR1' hR2 hR2' hP'' hQ''

/-- Node rows of a coefficient of the dot product `U₀ V₀ + U₁ V₁` of two vectors of presentations
with at most `LU` and `LV` harmonics, in the same shape as `nodeRows_presMul_bands`, with the factor
`4 (LU + 1)(LV + 1)`. -/
private theorem nodeRows_presDot_bands {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c)
    (U V : Fin 2 → Analysis.Pres) (l : ℕ) (s : Fin 2)
    {jm mt : ℕ} {LU LV : ℕ} (hLU : ∀ m, (U m).L ≤ LU) (hLV : ∀ m, (V m).L ≤ LV)
    {aU aV : ℝ → ℝ} (haU : ∀ t, 0 ≤ aU t) (haV : ∀ t, 0 ≤ aV t) {Λ₁ Λ₂ Λ R₁ R₂ R : ℝ} (hΛ1 : 0 ≤ Λ₁)
    (hΛ1' : Λ₁ ≤ Λ)
    (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ) (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R) (hR2 : 0 ≤ R₂) (hR2' : R₂ ≤ R)
    (hU : ∀ (m : Fin 2) (l₁ : ℕ) (q : Fin 2), l₁ ≤ (U m).L →
      NodeTimeRows (Icc a b) ((U m).g l₁ q) jm mt
      (fun j m t ↦ aU t * Λ₁ ^ m * (rowG c j * R₁ ^ j)))
    (hV : ∀ (m : Fin 2) (l₂ : ℕ) (q : Fin 2), l₂ ≤ (V m).L →
      NodeTimeRows (Icc a b) ((V m).g l₂ q) jm mt
      (fun j m t ↦ aV t * Λ₂ ^ m * (rowG c j * R₂ ^ j))) :
    NodeTimeRows (Icc a b) ((Analysis.Pres.dot U V).g l s) jm mt
      (fun j m t ↦ (4 * ((LU : ℝ) + 1) * ((LV : ℝ) + 1) * (3 * c ^ 6 * (aU t * aV t))) * (2 * Λ) ^
        m * (rowG c j * R ^ j)) := by
  have hm : ∀ (m' : Fin 2) (l' : ℕ),
      NodeTimeRows (Icc a b) ((Analysis.Pres.mul (U m') (V m')).g l' s) jm mt
      (fun j m t ↦ (2 * ((LU : ℝ) + 1) * ((LV : ℝ) + 1) * (3 * c ^ 6 * (aU t * aV t))) * (2 * Λ) ^
        m * (rowG c j * R ^ j)) := by
    intro m' l'
    refine nodeRows_mono (nodeRows_presMul_bands hab hc (U m') (V m') l' s haU haV hΛ1 hΛ1' hΛ2 hΛ2'
        hR1 hR1' hR2 hR2'
      (fun l₁ q h ↦ hU m' l₁ q h) (fun l₂ q h ↦ hV m' l₂ q h)) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    have h1 : ((U m').L : ℝ) + 1 ≤ (LU : ℝ) + 1 := by
      have := hLU m'; exact_mod_cast Nat.succ_le_succ this
    have h2 : ((V m').L : ℝ) + 1 ≤ (LV : ℝ) + 1 := by
      have := hLV m'; exact_mod_cast Nat.succ_le_succ this
    have := haU t; have := haV t; have : 0 ≤ Λ := hΛ1.trans hΛ1'; have : 0 ≤ R := hR1.trans hR1'
    have : 0 ≤ rowG c j := by unfold rowG; positivity
    gcongr
  change NodeTimeRows (Icc a b)
      ((Analysis.Pres.add (Analysis.Pres.mul (U 0) (V 0)) (Analysis.Pres.mul (U 1) (V 1))).g l s) jm
        mt _
  refine nodeRows_mono (nodeRows_presAdd_bands hab _ _ s (fun l' _ ↦ hm 0 l')
      (fun l' _ ↦ hm 1 l') l)
    le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
  ring

/-- Node rows of the frozen wave row `FtTh_frozen` of piece `jp`, from node rows of the background
gradient `G(t)` (time derivatives only), of the vorticity coefficients of the piece, of the leading
coefficient of the model velocity minus the frozen plane wave velocity `ξ^⊥ / |ξ|²` (which vanishes
to second order at the node), and of the remainder `uMpresSub` of the model velocity. -/
theorem nodeRowsFt_frozen {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {κ : ℝ} {M : ℕ}
    {B : Background}
    (R : RecipeKin κ M B) (N : ℝ) (Z : ℕ → Pres2) (jp : ℕ) {jm mt : ℕ} {aG aZ acf aS : ℝ → ℝ}
    (haG : ∀ t, 0 ≤ aG t)
    (haZ : ∀ t, 0 ≤ aZ t) (hacf : ∀ t, 0 ≤ acf t) (haS : ∀ t, 0 ≤ aS t)
    {Pg Λ₂ Λ₃ Λ R₁ R₂ R₃ R₄ Rr : ℝ} (hPg : 0 ≤ Pg)
    (hPgΛ : Pg ≤ Λ) (hΛ2 : 0 ≤ Λ₂) (hΛ2' : Λ₂ ≤ Λ) (hΛ3 : 0 ≤ Λ₃) (hΛ3' : Λ₃ ≤ 2 * Λ) (hΛ : 0 < Λ)
    (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ Rr)
    (hR2 : 0 ≤ R₂) (hR2' : R₂ ≤ Rr) (hR3 : 0 ≤ R₃) (hR3' : R₃ ≤ Rr) (hR4 : 0 ≤ R₄) (hR4' : R₄ ≤ Rr)
    (hG : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t _ ↦ B.G t i) jm mt (fun j m t ↦
      if m = 0 then aG t * (rowG c j * R₄ ^ j) else 0))
    (hZ : ∀ (l : ℕ) (s : Fin 2), l ≤ (Z jp).om.L →
      NodeTimeRows (Icc a b) ((Z jp).om.g l s) jm mt (fun j m t ↦
        aZ t * Λ₂ ^ m * (rowG c j * R₂ ^ j)))
    (hcf : ∀ (i : Fin 2) (l : ℕ), l ≤ (Z jp).om.L →
      NodeTimeRows (Icc a b)
        (fun t x ↦ uMleadCoef N (fun y ↦ (l : ℝ) * R.X t y) i x - perp ((l : ℝ) • R.xi N t) i /
          ‖(l : ℝ) • R.xi N t‖ ^ 2) jm mt
        (fun j m t ↦ if 2 ≤ m then acf t * Pg ^ m * (rowG c j * R₁ ^ j) else 0))
    (hsub : ∀ (i : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z jp).om.L →
      NodeTimeRows (Icc a b) ((uMpresSub M R.X N (Z jp).om i).g l s) jm mt (fun j m t ↦
        aS t * Λ₃ ^ m * (rowG c j * R₃ ^ j)))
    (l : ℕ) (s : Fin 2) :
    NodeTimeRows (Icc a b) ((Def46.FtTh_frozen R N Z jp).g l s) jm mt
      (fun j m t ↦
        (2 * (3 * c ^ 6 * (aG t * (3 * c ^ 6 * ((acf t * (Pg / Λ) ^ 2) * aZ t) + aS t)))) *
        (4 * Λ) ^ m *
        (rowG c j * Rr ^ j)) := by
  have h2Λ : 0 ≤ 2 * Λ := by positivity
  have hD : ∀ (i : Fin 2) (l' : ℕ) (s' : Fin 2), l' ≤ (Z jp).om.L →
      NodeTimeRows (Icc a b)
        ((Analysis.Pres.add (uMpres M R.X N (Z jp).om i)
          (Analysis.Pres.neg (uFrPres (R.xi N) (Z jp).om i))).g l' s') jm mt
        (fun j m t ↦ (3 * c ^ 6 * ((acf t * (Pg / Λ) ^ 2) * aZ t) + aS t) * (2 * Λ) ^
          m * (rowG c j * Rr ^ j)) := by
    intro i l' s' hl'
    have hfun :
        (Analysis.Pres.add (uMpres M R.X N (Z jp).om i)
          (Analysis.Pres.neg (uFrPres (R.xi N) (Z jp).om i))).g l' s' =
        fun t x ↦ (uMleadCoef N (fun y ↦ (l' : ℝ) * R.X t y) i x - perp ((l' : ℝ) • R.xi N t) i /
          ‖(l' : ℝ) • R.xi N t‖ ^ 2) *
          (Z jp).om.g l' s' t x + (uMpresSub M R.X N (Z jp).om i).g l' s' t x := by
      funext t x; rw [frozenDiff_envelope, ite_eq_left hl']; ring
    rw [hfun]
    have h1 := nodeRows_mul_gain hab hc hacf haZ 2 hPg hPgΛ hΛ2 hΛ2' hΛ hR1 hR1' hR2 hR2'
        (hcf i l' hl') (hZ l' s' hl')
    have h2 : NodeTimeRows (Icc a b) ((uMpresSub M R.X N (Z jp).om i).g l' s') jm mt
        (fun j m t ↦ aS t * (2 * Λ) ^ m * (rowG c j * Rr ^ j)) :=
      nodeRows_shp_regrade hc haS (fun t _ ↦ le_rfl) hΛ3 hΛ3' hR3 hR3' (hsub i l' s' hl')
    exact nodeRows_mono (nodeRows_add hab h1 h2) le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)
  have hG' : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t _ ↦ B.G t i) jm mt (fun j m t ↦
      aG t * (0 : ℝ) ^ m * (rowG c j * R₄ ^ j)) := by
    intro i
    refine nodeRows_mono (hG i) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    have := haG t; have : 0 ≤ rowG c j * R₄ ^ j := by unfold rowG; positivity
    by_cases hm : m = 0
    · subst hm; simp
    · rw [ite_eq_right hm]; positivity
  have hT : ∀ (i : Fin 2) (l' : ℕ), l' ≤ (Analysis.Pres.smulFun (fun t _ ↦ B.G t i)
        (Analysis.Pres.add (uMpres M R.X N (Z jp).om i)
          (Analysis.Pres.neg (uFrPres (R.xi N) (Z jp).om i)))).L →
      NodeTimeRows (Icc a b) ((Analysis.Pres.smulFun (fun t _ ↦ B.G t i)
        (Analysis.Pres.add (uMpres M R.X N (Z jp).om i)
          (Analysis.Pres.neg (uFrPres (R.xi N) (Z jp).om i)))).g l' s) jm mt
        (fun j m t ↦ (3 * c ^ 6 * (aG t * (3 * c ^ 6 * ((acf t * (Pg / Λ) ^ 2) * aZ t) + aS t))) *
          (2 * (2 * Λ)) ^ m *
          (rowG c j * Rr ^ j)) := by
    intro i l' hl'
    have hL : (Analysis.Pres.smulFun (fun t _ ↦ B.G t i)
        (Analysis.Pres.add (uMpres M R.X N (Z jp).om i)
          (Analysis.Pres.neg (uFrPres (R.xi N) (Z jp).om i)))).L =
        max (Z jp).om.L (Z jp).om.L := rfl
    rw [hL, max_self] at hl'
    have hin : ∀ t, 0 ≤ 3 * c ^ 6 * ((acf t * (Pg / Λ) ^ 2) * aZ t) + aS t := fun t ↦ by
      have := hacf t; have := haZ t; have := haS t; positivity
    exact nodeRows_smulFun hab hc _ _ l' s haG hin le_rfl h2Λ h2Λ le_rfl hR4 hR4'
        (hR1.trans hR1') le_rfl (hG' i)
      (hD i l' s hl')
  unfold Def46.FtTh_frozen
  refine nodeRows_mono (nodeRows_presAdd_bands hab _ _ s (fun l' hl' ↦ hT 0 l' hl')
      (fun l' hl' ↦ hT 1 l' hl') l)
    le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
  ring

/-- Node time rows of the dot product of a velocity pair `V = uMpresLead + Vs` with the pressure
gradient of `Q`. -/
theorem nodeRows_quadDot_of_split {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) (X : ℝ → R2 → ℝ)
    {N : ℝ} (hN : 0 ≤ N)
    (P Q : Analysis.Pres) (V Vs : Fin 2 → Analysis.Pres) (hVL : ∀ m, (V m).L = P.L)
    (hVsL : ∀ m, (Vs m).L = P.L)
    (hsplit : ∀ m l' s' t x, (V m).g l' s' t x =
      (uMpresLead X N P m).g l' s' t x + (Vs m).g l' s' t x)
    {jm mt LB : ℕ} (hPL : P.L ≤ LB) (hQL : Q.L ≤ LB) {aL aS aQ aX : ℝ → ℝ} (haL : ∀ t, 0 ≤ aL t)
    (haS : ∀ t, 0 ≤ aS t) (haQ : ∀ t, 0 ≤ aQ t) (haX : ∀ t, 0 ≤ aX t)
    {Λa Λb Λq Λx Λ Ra Rb Rq Rx Rr : ℝ} (hΛa : 0 ≤ Λa)
    (hΛa' : Λa ≤ Λ) (hΛb : 0 ≤ Λb) (hΛb' : Λb ≤ Λ) (hΛq : 0 ≤ Λq) (hΛq' : Λq ≤ Λ) (hΛx : 0 ≤ Λx)
    (hΛx' : Λx ≤ Λ)
    (hRa : 0 ≤ Ra) (hRa' : Ra ≤ Rr) (hRb : 0 ≤ Rb) (hRb' : Rb ≤ Rr) (hRq : 0 ≤ Rq) (hRq' : Rq ≤ Rr)
    (hRx : 0 ≤ Rx) (hRx' : Rx ≤ Rr)
    (hLead : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ P.L →
      NodeTimeRows (Icc a b) ((uMpresLead X N P m).g l s) jm mt (fun j m t ↦
        aL t * Λa ^ m * (rowG c j * Ra ^ j)))
    (hSub : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ P.L →
      NodeTimeRows (Icc a b) ((Vs m).g l s) jm mt (fun j m t ↦ aS t * Λb ^ m * (rowG c j * Rb ^ j)))
    (hQ : ∀ (l : ℕ) (s : Fin 2), l ≤ Q.L →
      NodeTimeRows (Icc a b) (Q.g l s) jm (mt + 1) (fun j m t ↦
        aQ t * Λq ^ m * (rowG c j * Rq ^ j)))
    (hX : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (X t) x) jm mt (fun j m t ↦
      aX t * Λx ^ m * (rowG c j * Rx ^ j)))
    (l : ℕ) (s : Fin 2) :
    NodeTimeRows (Icc a b) ((Analysis.Pres.dot V (fun m ↦ presGrad X N m Q)).g l s) jm mt
      (fun j m t ↦ (4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) *
          (3 * c ^ 6 * (aL t * (aQ t * Λq) + aS t * (aQ t * (Λq + 3 * c ^ 6 * N * LB * aX t))))) *
            (4 * Λ) ^ m *
        (rowG c j * Rr ^ j)) := by
  have hΛ0 : 0 ≤ Λ := hΛa.trans hΛa'
  have h2Λ : Λ ≤ 2 * Λ := by linarith
  have hRr : 0 ≤ Rr := hRa.trans hRa'
  have hV1 : ∀ (m : Fin 2) (l' : ℕ) (q : Fin 2), l' ≤ (presGradCoeff m Q).L →
      NodeTimeRows (Icc a b) ((presGradCoeff m Q).g l' q) jm mt (fun j m t ↦
        (aQ t * Λq) * Λq ^ m * (rowG c j * Rq ^ j)) := by
    intro m l' q hl'
    exact nodeRows_mono (nodeRows_presGradCoeff hab m Q l' q (hQ l' q hl')) le_rfl le_rfl
        fun j _ m _ t _ ↦ le_of_eq (by ring)
  have hV2 : ∀ (m : Fin 2) (l' : ℕ) (q : Fin 2), l' ≤ (presGrad X N m Q).L →
      NodeTimeRows (Icc a b) ((presGrad X N m Q).g l' q) jm mt
        (fun j m t ↦ (aQ t * (Λq + 3 * c ^ 6 * N * LB * aX t)) * (2 * Λ) ^
          m * (rowG c j * Rr ^ j)) := by
    intro m l' q hl'
    have hl'' : l' ≤ Q.L := hl'
    have h1 := nodeRows_presGrad hab hc X hN m Q l' q haQ haX hΛq hΛq' hΛx hΛx' hRq hRq' hRx hRx'
        (hQ l' 0 hl'') (hQ l' 1 hl'') (hX m)
    refine nodeRows_shp_regrade hc (fun t ↦ ?_) (fun t _ ↦ ?_) (by positivity) le_rfl hRr le_rfl h1
    · have := haQ t; have := haX t; positivity
    · have hlB : (l' : ℝ) ≤ LB := by exact_mod_cast hl''.trans hQL
      have := haQ t; have := haX t
      have : Λq + 3 * c ^ 6 * N * l' * aX t ≤ Λq + 3 * c ^ 6 * N * LB * aX t := by gcongr
      exact mul_le_mul_of_nonneg_left this (haQ t)
  have hPL' : ∀ m : Fin 2, (uMpresLead X N P m).L ≤ LB := fun _ ↦ hPL
  have hA := nodeRows_presDot_bands hab hc (fun m ↦ uMpresLead X N P m)
      (fun m ↦ presGradCoeff m Q) l s
    hPL' (fun _ ↦ hQL) haL (fun t ↦ mul_nonneg (haQ t) hΛq) hΛa hΛa' hΛq hΛq' hRa hRa' hRq hRq'
    (fun m l' q hl' ↦ hLead m l' q hl') hV1
  have hVsL' : ∀ m : Fin 2, (Vs m).L ≤ LB := fun m ↦ by rw [hVsL]; exact hPL
  have hB := nodeRows_presDot_bands hab hc Vs (fun m ↦ presGrad X N m Q) l s
    hVsL' (fun _ ↦ hQL) haS (fun t ↦ by have := haQ t; have := haX t; positivity) hΛb
      (hΛb'.trans h2Λ) (by positivity)
    le_rfl hRb hRb' hRr le_rfl (fun m l' q hl' ↦ hSub m l' q (by rw [← hVsL m]; exact hl')) hV2
  have hfun : (Analysis.Pres.dot V (fun m ↦ presGrad X N m Q)).g l s = fun t x ↦
      (Analysis.Pres.dot (fun m ↦ uMpresLead X N P m) (fun m ↦ presGradCoeff m Q)).g l s t x +
        (Analysis.Pres.dot Vs (fun m ↦ presGrad X N m Q)).g l s t x :=
    funext fun t ↦ funext fun x ↦ quadDot_split_of X N P Q V Vs hVL hVsL hsplit l s t x
  rw [hfun]
  refine nodeRows_mono (nodeRows_add hab hA hB) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
  have h24 : (2 * Λ) ^ m ≤ (4 * Λ) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
  have h44 : (2 * (2 * Λ)) ^ m = (4 * Λ) ^ m := by ring
  have hrow : 0 ≤ rowG c j * Rr ^ j := by unfold rowG; positivity
  have := haL t; have := haS t; have := haQ t; have := haX t
  have hk1 : 0 ≤ 4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c ^ 6 * (aL t * (aQ t * Λq))) := by
    positivity
  rw [h44]
  calc 4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c ^ 6 * (aL t * (aQ t * Λq))) * (2 * Λ) ^ m *
        (rowG c j * Rr ^ j) +
        4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) *
          (3 * c ^ 6 * (aS t * (aQ t * (Λq + 3 * c ^ 6 * N * LB * aX t)))) * (4 * Λ) ^ m *
          (rowG c j * Rr ^ j)
      ≤ 4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c ^ 6 * (aL t * (aQ t * Λq))) * (4 * Λ) ^ m *
        (rowG c j * Rr ^ j) +
        4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) *
          (3 * c ^ 6 * (aS t * (aQ t * (Λq + 3 * c ^ 6 * N * LB * aX t)))) * (4 * Λ) ^ m *
          (rowG c j * Rr ^ j) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h24 hk1) hrow) le_rfl
    _ = _ := by ring

/-- Node rows of the quadratic product `uMpres P · presGrad Q` of the model velocity of `P` with the
gradient of `Q`. It is `nodeRows_quadDot_of_split` with the split of `uMpres` into its leading part
`uMpresLead` and the remainder `uMpresSub`. -/
private theorem nodeRows_quadDot {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) (M : ℕ)
    (X : ℝ → R2 → ℝ) {N : ℝ} (hN : 0 ≤ N)
    (P Q : Analysis.Pres) {jm mt LB : ℕ} (hPL : P.L ≤ LB) (hQL : Q.L ≤ LB) {aL aS aQ aX : ℝ → ℝ}
    (haL : ∀ t, 0 ≤ aL t)
    (haS : ∀ t, 0 ≤ aS t) (haQ : ∀ t, 0 ≤ aQ t) (haX : ∀ t, 0 ≤ aX t)
    {Λa Λb Λq Λx Λ Ra Rb Rq Rx Rr : ℝ} (hΛa : 0 ≤ Λa)
    (hΛa' : Λa ≤ Λ) (hΛb : 0 ≤ Λb) (hΛb' : Λb ≤ Λ) (hΛq : 0 ≤ Λq) (hΛq' : Λq ≤ Λ) (hΛx : 0 ≤ Λx)
    (hΛx' : Λx ≤ Λ)
    (hRa : 0 ≤ Ra) (hRa' : Ra ≤ Rr) (hRb : 0 ≤ Rb) (hRb' : Rb ≤ Rr) (hRq : 0 ≤ Rq) (hRq' : Rq ≤ Rr)
    (hRx : 0 ≤ Rx) (hRx' : Rx ≤ Rr)
    (hLead : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ P.L →
      NodeTimeRows (Icc a b) ((uMpresLead X N P m).g l s) jm mt (fun j m t ↦
        aL t * Λa ^ m * (rowG c j * Ra ^ j)))
    (hSub : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ P.L →
      NodeTimeRows (Icc a b) ((uMpresSub M X N P m).g l s) jm mt (fun j m t ↦
        aS t * Λb ^ m * (rowG c j * Rb ^ j)))
    (hQ : ∀ (l : ℕ) (s : Fin 2), l ≤ Q.L →
      NodeTimeRows (Icc a b) (Q.g l s) jm (mt + 1) (fun j m t ↦
        aQ t * Λq ^ m * (rowG c j * Rq ^ j)))
    (hX : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (X t) x) jm mt (fun j m t ↦
      aX t * Λx ^ m * (rowG c j * Rx ^ j)))
    (l : ℕ) (s : Fin 2) :
    NodeTimeRows (Icc a b)
      ((Analysis.Pres.dot (fun m ↦ uMpres M X N P m) (fun m ↦ presGrad X N m Q)).g l s) jm mt
      (fun j m t ↦ (4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) *
          (3 * c ^ 6 * (aL t * (aQ t * Λq) + aS t * (aQ t * (Λq + 3 * c ^ 6 * N * LB * aX t))))) *
            (4 * Λ) ^ m *
        (rowG c j * Rr ^ j)) :=
  nodeRows_quadDot_of_split hab hc X hN P Q (fun m ↦ uMpres M X N P m)
    (fun m ↦ uMpresSub M X N P m) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun m l' s' t x ↦ uMpres_split M X N P m l' s' t x) hPL hQL haL haS haQ haX hΛa
      hΛa' hΛb hΛb' hΛq hΛq'
    hΛx hΛx' hRa hRa' hRb hRb' hRq hRq' hRx hRx' hLead hSub hQ hX l s

/-- Node rows of the quadratic temperature row `FtTh_quad` of piece `jp`, the two products
`u_M(Z jp) · ∇θ(Z 1 + ... + Z jp)` and `u_M(Z 1 + ... + Z (jp - 1)) · ∇θ(Z jp)`, from node rows of
the leading and remainder parts of the two model velocities, of the temperature coefficients and of
the phase gradient. All presentations have at most `LB` harmonics. -/
theorem nodeRowsFt_quadTh {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {κ : ℝ} {M : ℕ}
    {B : Background} (R : RecipeKin κ M B)
    {N : ℝ} (hN : 0 ≤ N) (Z : ℕ → Pres2) (jp : ℕ) {jm mt LB : ℕ} (hL1 : (Z jp).om.L ≤ LB)
    (hL2 : (Def46.sumTo Z jp).th.L ≤ LB)
    (hL3 : (Def46.sumTo Z (jp - 1)).om.L ≤ LB) (hL4 : (Z jp).th.L ≤ LB)
    {aL1 aS1 aL2 aS2 aQ1 aQ2 aX : ℝ → ℝ}
    (haL1 : ∀ t, 0 ≤ aL1 t) (haS1 : ∀ t, 0 ≤ aS1 t) (haL2 : ∀ t, 0 ≤ aL2 t) (haS2 : ∀ t, 0 ≤ aS2 t)
    (haQ1 : ∀ t, 0 ≤ aQ1 t)
    (haQ2 : ∀ t, 0 ≤ aQ2 t) (haX : ∀ t, 0 ≤ aX t) {Λa Λb Λq Λx Λ Rr : ℝ} (hΛa : 0 ≤ Λa)
    (hΛa' : Λa ≤ Λ) (hΛb : 0 ≤ Λb)
    (hΛb' : Λb ≤ Λ) (hΛq : 0 ≤ Λq) (hΛq' : Λq ≤ Λ) (hΛx : 0 ≤ Λx) (hΛx' : Λx ≤ Λ) (hRr : 0 ≤ Rr)
    (hLead1 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z jp).om.L →
      NodeTimeRows (Icc a b) ((uMpresLead R.X N (Z jp).om m).g l s) jm mt (fun j m t ↦
        aL1 t * Λa ^ m * (rowG c j * Rr ^ j)))
    (hSub1 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z jp).om.L →
      NodeTimeRows (Icc a b) ((uMpresSub M R.X N (Z jp).om m).g l s) jm mt (fun j m t ↦
        aS1 t * Λb ^ m * (rowG c j * Rr ^ j)))
    (hLead2 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Def46.sumTo Z (jp - 1)).om.L →
      NodeTimeRows (Icc a b) ((uMpresLead R.X N (Def46.sumTo Z (jp - 1)).om m).g l s) jm mt
        (fun j m t ↦ aL2 t * Λa ^ m * (rowG c j * Rr ^ j)))
    (hSub2 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Def46.sumTo Z (jp - 1)).om.L →
      NodeTimeRows (Icc a b) ((uMpresSub M R.X N (Def46.sumTo Z (jp - 1)).om m).g l s) jm mt
        (fun j m t ↦ aS2 t * Λb ^ m * (rowG c j * Rr ^ j)))
    (hQ1 : ∀ (l : ℕ) (s : Fin 2), l ≤ (Def46.sumTo Z jp).th.L →
      NodeTimeRows (Icc a b) ((Def46.sumTo Z jp).th.g l s) jm (mt + 1) (fun j m t ↦
        aQ1 t * Λq ^ m * (rowG c j * Rr ^ j)))
    (hQ2 : ∀ (l : ℕ) (s : Fin 2), l ≤ (Z jp).th.L →
      NodeTimeRows (Icc a b) ((Z jp).th.g l s) jm (mt + 1) (fun j m t ↦
        aQ2 t * Λq ^ m * (rowG c j * Rr ^ j)))
    (hX : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (R.X t) x) jm mt (fun j m t ↦
      aX t * Λx ^ m * (rowG c j * Rr ^ j)))
    (l : ℕ) (s : Fin 2) :
    NodeTimeRows (Icc a b) ((Def46.FtTh_quad R N Z jp).g l s) jm mt
      (fun j m t ↦ (4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c ^ 6 *
          (aL1 t * (aQ1 t * Λq) + aS1 t * (aQ1 t * (Λq + 3 * c ^ 6 * N * LB * aX t)) +
            (aL2 t * (aQ2 t * Λq) + aS2 t * (aQ2 t * (Λq + 3 * c ^ 6 * N * LB * aX t)))))) * (4 *
              Λ) ^ m *
        (rowG c j * Rr ^ j)) := by
  have h1 := fun l' ↦ nodeRows_quadDot hab hc M R.X hN (Z jp).om (Def46.sumTo Z jp).th (LB := LB)
      hL1 hL2 haL1 haS1 haQ1 haX hΛa hΛa' hΛb hΛb'
    hΛq hΛq' hΛx hΛx' hRr le_rfl hRr le_rfl hRr le_rfl hRr le_rfl hLead1 hSub1 hQ1 hX l' s
  have h2 := fun l' ↦ nodeRows_quadDot hab hc M R.X hN (Def46.sumTo Z (jp - 1)).om (Z jp).th
      (LB := LB) hL3 hL4 haL2 haS2 haQ2 haX hΛa hΛa' hΛb hΛb'
    hΛq hΛq' hΛx hΛx' hRr le_rfl hRr le_rfl hRr le_rfl hRr le_rfl hLead2 hSub2 hQ2 hX l' s
  unfold Def46.FtTh_quad Def46.quadTh
  refine nodeRows_Ppos _ l s
      (nodeRows_mono (nodeRows_presAdd_bands hab _ _ s (fun l' _ ↦ h1 l') (fun l' _ ↦ h2 l') l)
    le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_)
  ring

/-- Node rows of the quadratic vorticity row `FtOm_quad` of piece `jp`, the same two products with
the vorticity in place of the temperature, under the hypotheses of `nodeRowsFt_quadTh`. -/
theorem nodeRowsFt_quadOm {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {κ : ℝ} {M : ℕ}
    {B : Background} (R : RecipeKin κ M B)
    {N : ℝ} (hN : 0 ≤ N) (Z : ℕ → Pres2) (jp : ℕ) {jm mt LB : ℕ}
    (hL2 : (Def46.sumTo Z jp).om.L ≤ LB)
    (hL3 : (Def46.sumTo Z (jp - 1)).om.L ≤ LB) (hL4 : (Z jp).om.L ≤ LB)
    {aL1 aS1 aL2 aS2 aQ1 aQ2 aX : ℝ → ℝ}
    (haL1 : ∀ t, 0 ≤ aL1 t) (haS1 : ∀ t, 0 ≤ aS1 t) (haL2 : ∀ t, 0 ≤ aL2 t) (haS2 : ∀ t, 0 ≤ aS2 t)
    (haQ1 : ∀ t, 0 ≤ aQ1 t)
    (haQ2 : ∀ t, 0 ≤ aQ2 t) (haX : ∀ t, 0 ≤ aX t) {Λa Λb Λq Λx Λ Rr : ℝ} (hΛa : 0 ≤ Λa)
    (hΛa' : Λa ≤ Λ) (hΛb : 0 ≤ Λb)
    (hΛb' : Λb ≤ Λ) (hΛq : 0 ≤ Λq) (hΛq' : Λq ≤ Λ) (hΛx : 0 ≤ Λx) (hΛx' : Λx ≤ Λ) (hRr : 0 ≤ Rr)
    (hLead1 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z jp).om.L →
      NodeTimeRows (Icc a b) ((uMpresLead R.X N (Z jp).om m).g l s) jm mt (fun j m t ↦
        aL1 t * Λa ^ m * (rowG c j * Rr ^ j)))
    (hSub1 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Z jp).om.L →
      NodeTimeRows (Icc a b) ((uMpresSub M R.X N (Z jp).om m).g l s) jm mt (fun j m t ↦
        aS1 t * Λb ^ m * (rowG c j * Rr ^ j)))
    (hLead2 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Def46.sumTo Z (jp - 1)).om.L →
      NodeTimeRows (Icc a b) ((uMpresLead R.X N (Def46.sumTo Z (jp - 1)).om m).g l s) jm mt
        (fun j m t ↦ aL2 t * Λa ^ m * (rowG c j * Rr ^ j)))
    (hSub2 : ∀ (m : Fin 2) (l : ℕ) (s : Fin 2), l ≤ (Def46.sumTo Z (jp - 1)).om.L →
      NodeTimeRows (Icc a b) ((uMpresSub M R.X N (Def46.sumTo Z (jp - 1)).om m).g l s) jm mt
        (fun j m t ↦ aS2 t * Λb ^ m * (rowG c j * Rr ^ j)))
    (hQ1 : ∀ (l : ℕ) (s : Fin 2), l ≤ (Def46.sumTo Z jp).om.L →
      NodeTimeRows (Icc a b) ((Def46.sumTo Z jp).om.g l s) jm (mt + 1) (fun j m t ↦
        aQ1 t * Λq ^ m * (rowG c j * Rr ^ j)))
    (hQ2 : ∀ (l : ℕ) (s : Fin 2), l ≤ (Z jp).om.L →
      NodeTimeRows (Icc a b) ((Z jp).om.g l s) jm (mt + 1) (fun j m t ↦
        aQ2 t * Λq ^ m * (rowG c j * Rr ^ j)))
    (hX : ∀ i : Fin 2, NodeTimeRows (Icc a b) (fun t x ↦ pd i (R.X t) x) jm mt (fun j m t ↦
      aX t * Λx ^ m * (rowG c j * Rr ^ j)))
    (l : ℕ) (s : Fin 2) :
    NodeTimeRows (Icc a b) ((Def46.FtOm_quad R N Z jp).g l s) jm mt
      (fun j m t ↦ (4 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c ^ 6 *
          (aL1 t * (aQ1 t * Λq) + aS1 t * (aQ1 t * (Λq + 3 * c ^ 6 * N * LB * aX t)) +
            (aL2 t * (aQ2 t * Λq) + aS2 t * (aQ2 t * (Λq + 3 * c ^ 6 * N * LB * aX t)))))) * (4 *
              Λ) ^ m *
        (rowG c j * Rr ^ j)) := by
  have hL1 : (Z jp).om.L ≤ LB := by assumption
  have hQ1' : ∀ (l' : ℕ) (s' : Fin 2), l' ≤ (omToTrig (Def46.sumTo Z jp).om).L →
      NodeTimeRows (Icc a b) ((omToTrig (Def46.sumTo Z jp).om).g l' s') jm (mt + 1) (fun j m t ↦
        aQ1 t * Λq ^ m * (rowG c j * Rr ^ j)) :=
    fun l' s' hl' ↦ nodeRows_omToTrig hab _ l' s' (hQ1 l' 0 hl') (hQ1 l' 1 hl')
  have hQ2' : ∀ (l' : ℕ) (s' : Fin 2), l' ≤ (omToTrig (Z jp).om).L →
      NodeTimeRows (Icc a b) ((omToTrig (Z jp).om).g l' s') jm (mt + 1) (fun j m t ↦
        aQ2 t * Λq ^ m * (rowG c j * Rr ^ j)) :=
    fun l' s' hl' ↦ nodeRows_omToTrig hab _ l' s' (hQ2 l' 0 hl') (hQ2 l' 1 hl')
  have h1 := fun l' ↦ nodeRows_quadDot hab hc M R.X hN (Z jp).om (omToTrig (Def46.sumTo Z jp).om)
      (LB := LB) hL1 hL2 haL1 haS1 haQ1 haX hΛa hΛa' hΛb hΛb'
    hΛq hΛq' hΛx hΛx' hRr le_rfl hRr le_rfl hRr le_rfl hRr le_rfl hLead1 hSub1 hQ1' hX l' s
  have h2 := fun l' ↦ nodeRows_quadDot hab hc M R.X hN (Def46.sumTo Z (jp - 1)).om
      (omToTrig (Z jp).om) (LB := LB) hL3 hL4 haL2 haS2 haQ2 haX hΛa hΛa' hΛb hΛb'
    hΛq hΛq' hΛx hΛx' hRr le_rfl hRr le_rfl hRr le_rfl hRr le_rfl hLead2 hSub2 hQ2' hX l' s
  unfold Def46.FtOm_quad Def46.quadOm
  refine nodeRows_Ppos _ l s
      (nodeRows_mono (nodeRows_presAdd_bands hab _ _ s (fun l' _ ↦ h1 l') (fun l' _ ↦ h2 l') l)
    le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_)
  ring

/-- Node rows with constant `c` and rate `c Θ` are node rows with every larger constant `c'` and
rate `R' ≥ c Θ`. -/
private theorem nodeRowsFt_all_aux_lift {J : Set ℝ} {g : ℝ → R2 → ℝ} {jm mt : ℕ} {a : ℝ → ℝ}
    {Λ Θ R' c c' : ℝ}
    (hc : 1 ≤ c) (hcc : c ≤ c') (hΘ : 0 ≤ Θ) (hR' : c * Θ ≤ R') (hΛ : 0 ≤ Λ) (ha : ∀ t ∈ J, 0 ≤ a t)
    (h : NodeTimeRows J g jm mt (fun j m t ↦ a t * Λ ^ m * (rowG c j * (c * Θ) ^ j))) :
    NodeTimeRows J g jm mt (fun j m t ↦ a t * Λ ^ m * (rowG c' j * R' ^ j)) :=
  nodeRows_mono h le_rfl le_rfl fun j _ m _ t ht ↦ by
    have hc0 : 0 ≤ c := by linarith
    have hr : rowG c j ≤ rowG c' j := pow_le_pow_left₀ hc0 hcc _
    have hr0 : 0 ≤ rowG c j := by unfold rowG; positivity
    have hp : (c * Θ) ^ j ≤ R' ^ j := pow_le_pow_left₀ (by positivity) hR' j
    have := ha t ht
    exact mul_le_mul_of_nonneg_left (mul_le_mul hr hp (by positivity) (hr0.trans hr))
        (by positivity)

/-- Node time rows of a piece family `Z` that equals `pc` up to `n` and vanishes after, and of its
partial sums, from node time rows of the pieces `pc` and a cap `Ep` on their envelope scales. -/
theorem nodeRowsFt_aux_famRows {t₁ τ : ℝ} (ht₁τ : t₁ < τ) (pc Z : ℕ → Pres2) {n : ℕ}
    (hpf : ∀ i, (i ≤ n → Z i = pc i) ∧ (n < i → Z i = Pres2.zero))
    (hbands : ∀ j, 1 ≤ j → (pc j).th.L ≤ 2 ^ j ∧ (pc j).om.L ≤ 2 ^ j)
    (env : ℕ → ℝ → ℝ) (Ep ν lg lam σ L bbar : ℝ) (henv0 : ∀ k t, t ∈ Icc t₁ τ → 0 ≤ env k t)
    (henvPark : ∀ n', 1 ≤ n' → ∀ t ∈ Icc t₁ τ, env n' t ≤ Ep) (hlog : 1 ≤ lg)
    (hlam : 0 ≤ lam)
    (hσ : 0 ≤ σ) (hL1 : 1 ≤ L) (hbbar : 0 ≤ bbar) {c : ℝ} (hc2 : 2 ≤ c) {c' R' : ℝ} (hcc' : c ≤ c')
    (hR' : c * (L + bbar * σ) ≤ R') (i mt : ℕ)
    (hIH : ∀ n', 1 ≤ n' → n' ≤ n → ∀ (l : ℕ) (q : Fin 2),
      NodeTimeRows (Icc t₁ τ) ((pc n').th.g l q) i mt
          (fun j m t ↦ (c * lg ^ c * env n' t) * (c * lg ^ c * lam) ^ m *
            (rowG c j * (c * (L + bbar * σ)) ^ j)) ∧
        NodeTimeRows (Icc t₁ τ) ((pc n').om.g l q) i mt
          (fun j m t ↦ |ν * l| * ((c * lg ^ c * env n' t) *
            (c * lg ^ c * lam) ^ m * (rowG c j * (c * (L + bbar * σ)) ^ j)))) :
    (∀ n', 1 ≤ n' → n' ≤ n → ∀ (l : ℕ) (q : Fin 2),
      NodeTimeRows (Icc t₁ τ) ((Z n').th.g l q) i mt
          (fun j m t ↦ (c * lg ^ c * env n' t) * (c * lg ^ c * lam) ^ m *
            (rowG c' j * R' ^ j)) ∧
        NodeTimeRows (Icc t₁ τ) ((Z n').om.g l q) i mt
          (fun j m t ↦ (|ν * l| * (c * lg ^ c * env n' t)) *
            (c * lg ^ c * lam) ^ m * (rowG c' j * R' ^ j)) ∧
        (l ≤ (Z n').om.L →
          NodeTimeRows (Icc t₁ τ) ((Z n').om.g l q) i mt
            (fun j m t ↦ (|ν| * 2 ^ n' * (c * lg ^ c * env n' t)) *
              (c * lg ^ c * lam) ^ m * (rowG c' j * R' ^ j)))) ∧
    (∀ n', 1 ≤ n' → n' ≤ n → (Z n').th.L ≤ 2 ^ n' ∧ (Z n').om.L ≤ 2 ^ n') ∧
    (∀ n'', n'' ≤ n → (Def46.sumTo Z n'').th.L ≤ 2 ^ n'' ∧
      (Def46.sumTo Z n'').om.L ≤ 2 ^ n'' ∧ ∀ (l : ℕ) (q : Fin 2),
      NodeTimeRows (Icc t₁ τ) ((Def46.sumTo Z n'').th.g l q) i mt
          (fun j m _ ↦ ((n'' : ℝ) * (c * lg ^ c * (Ep))) * (c * lg ^ c * lam) ^ m *
            (rowG c' j * R' ^ j)) ∧
        NodeTimeRows (Icc t₁ τ) ((Def46.sumTo Z n'').om.g l q) i mt
          (fun j m _ ↦ (|ν * l| * ((n'' : ℝ) * (c * lg ^ c * (Ep)))) *
            (c * lg ^ c * lam) ^ m * (rowG c' j * R' ^ j)) ∧
        (l ≤ (Def46.sumTo Z n'').om.L →
          NodeTimeRows (Icc t₁ τ) ((Def46.sumTo Z n'').om.g l q) i mt
            (fun j m _ ↦ (|ν| * 2 ^ n'' * ((n'' : ℝ) * (c * lg ^ c * (Ep)))) *
              (c * lg ^ c * lam) ^ m * (rowG c' j * R' ^ j)))) := by
  have hc1 : 1 ≤ c := by linarith
  have hΘ0 : 0 ≤ L + bbar * σ := by positivity
  have hΛ0 : 0 ≤ c * lg ^ c * lam := by positivity
  have hR'0 : 0 ≤ R' := le_trans (by positivity) hR'
  have hP : ∀ n', 1 ≤ n' → n' ≤ n → ∀ (l : ℕ) (q : Fin 2),
      NodeTimeRows (Icc t₁ τ) ((Z n').th.g l q) i mt
          (fun j m t ↦ (c * lg ^ c * env n' t) * (c * lg ^ c * lam) ^ m *
            (rowG c' j * R' ^ j)) ∧
        NodeTimeRows (Icc t₁ τ) ((Z n').om.g l q) i mt
          (fun j m t ↦ (|ν * l| * (c * lg ^ c * env n' t)) *
            (c * lg ^ c * lam) ^ m * (rowG c' j * R' ^ j)) := by
    intro n' hn1 hn' l q
    rw [(hpf n').1 hn']
    obtain ⟨hθ, hω⟩ := hIH n' hn1 hn' l q
    refine ⟨nodeRowsFt_all_aux_lift hc1 hcc' hΘ0 hR' hΛ0 (fun t ht ↦ by
      have := henv0 n' t ht; positivity) hθ,
      nodeRowsFt_all_aux_lift hc1 hcc' hΘ0 hR' hΛ0 (fun t ht ↦ by have := henv0 n' t ht; positivity)
        (nodeRows_mono hω le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring))⟩
  have hLp : ∀ n', 1 ≤ n' → n' ≤ n → (Z n').th.L ≤ 2 ^ n' ∧ (Z n').om.L ≤ 2 ^ n' := by grind
  have hνl : ∀ (l L' : ℕ), l ≤ L' → |ν * l| ≤ |ν| * L' := by
    intro l L' hl
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (abs_nonneg ν)
  refine ⟨fun n' hn1 hn' l q ↦ ⟨(hP n' hn1 hn' l q).1, (hP n' hn1 hn' l q).2, fun hl ↦ ?_⟩,
      hLp, fun n'' hn'' ↦ ?_⟩
  · refine nodeRows_mono (hP n' hn1 hn' l q).2 le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    have h1 : |ν * l| ≤ |ν| * 2 ^ n' := by
      have := hνl l (2 ^ n') (hl.trans (hLp n' hn1 hn').2); simpa using this
    have h0 : 0 ≤ c * lg ^ c * env n' t := by have := henv0 n' t ht; positivity
    have hrest : 0 ≤ (c * lg ^ c * lam) ^ m * (rowG c' j * R' ^ j) := by
      have : 0 ≤ rowG c' j := by unfold rowG; exact pow_nonneg (by linarith) _
      have : 0 ≤ c' := by linarith
      positivity
    calc |ν * l| * (c * lg ^ c * env n' t) * (c * lg ^ c * lam) ^ m *
          (rowG c' j * R' ^ j)
        = |ν * l| * ((c * lg ^ c * env n' t) * ((c * lg ^ c * lam) ^ m *
          (rowG c' j * R' ^ j))) := by ring
      _ ≤ (|ν| * 2 ^ n') * ((c * lg ^ c * env n' t) * ((c * lg ^ c * lam) ^ m *
          (rowG c' j * R' ^ j))) := mul_le_mul_of_nonneg_right h1 (mul_nonneg h0 hrest)
      _ = _ := by ring
  have hZ : ∀ (i' : ℕ) (l : ℕ) (q : Fin 2),
      NodeTimeRows (Icc t₁ τ) ((Z (i' + 1)).th.g l q) i mt
          (fun j m _ ↦ (if i' + 1 ≤ n then (c * lg ^ c * (Ep)) else 0) *
            (c * lg ^ c * lam) ^ m * (rowG c' j * R' ^ j)) ∧
        NodeTimeRows (Icc t₁ τ) ((Z (i' + 1)).om.g l q) i mt
          (fun j m _ ↦ (|ν * l| * (if i' + 1 ≤ n then (c * lg ^ c * (Ep)) else 0)) *
            (c * lg ^ c * lam) ^ m * (rowG c' j * R' ^ j)) := by
    intro i' l q
    by_cases hle : i' + 1 ≤ n
    · simp only [ite_eq_left hle]
      obtain ⟨hθ, hω⟩ := hP (i' + 1) (by omega) hle l q
      have hrest : ∀ (j m : ℕ), 0 ≤ (c * lg ^ c * lam) ^ m * (rowG c' j * R' ^ j) := by
        intro j m
        have : 0 ≤ rowG c' j := by unfold rowG; exact pow_nonneg (by linarith) _
        have : 0 ≤ c' := by linarith
        positivity
      refine ⟨nodeRows_mono hθ le_rfl le_rfl fun j _ m _ t ht ↦
          ?_, nodeRows_mono hω le_rfl le_rfl fun j _ m _ t ht ↦ ?_⟩
      · have h1 : c * lg ^ c * env (i' + 1) t ≤ c * lg ^ c * (Ep) :=
          mul_le_mul_of_nonneg_left (henvPark (i' + 1) (by omega) t ht) (by positivity)
        calc c * lg ^ c * env (i' + 1) t * (c * lg ^ c * lam) ^ m *
              (rowG c' j * R' ^ j)
            = (c * lg ^ c * env (i' + 1) t) * ((c * lg ^ c * lam) ^ m *
              (rowG c' j * R' ^ j)) := by ring
          _ ≤ (c * lg ^ c * (Ep)) * ((c * lg ^ c * lam) ^ m *
              (rowG c' j * R' ^ j)) := mul_le_mul_of_nonneg_right h1 (hrest j m)
          _ = _ := by ring
      · have h1 : |ν * l| * (c * lg ^ c * env (i' + 1) t) ≤
            |ν * l| * (c * lg ^ c * (Ep)) :=
          mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (henvPark (i' + 1) (by omega) t ht) (by positivity))
            (abs_nonneg _)
        calc |ν * l| * (c * lg ^ c * env (i' + 1) t) * (c * lg ^ c * lam) ^ m *
              (rowG c' j * R' ^ j)
            = (|ν * l| * (c * lg ^ c * env (i' + 1) t)) * ((c * lg ^ c * lam) ^ m *
              (rowG c' j * R' ^ j)) := by ring
          _ ≤ (|ν * l| * (c * lg ^ c * (Ep))) * ((c * lg ^ c * lam) ^ m *
              (rowG c' j * R' ^ j)) := mul_le_mul_of_nonneg_right h1 (hrest j m)
          _ = _ := by ring
    · simp only [ite_eq_right hle, zero_mul, mul_zero]
      rw [(hpf (i' + 1)).2 (by omega)]
      exact ⟨nodeRows_sum_aux_zero _ i mt, nodeRows_sum_aux_zero _ i mt⟩
  have hsumb : ∀ n'', n'' ≤ n → ∀ (j m : ℕ),
      ∑ i' ∈ Finset.range n'', (if i' + 1 ≤ n then (c * lg ^ c * (Ep)) else 0) *
          (c * lg ^ c * lam) ^ m * (rowG c' j * R' ^ j) =
        ((n'' : ℝ) * (c * lg ^ c * (Ep))) * (c * lg ^ c * lam) ^ m *
          (rowG c' j * R' ^ j) := by
    intro n'' hn'' j m
    rw [Finset.sum_congr rfl fun i' hi' ↦ by
      rw [ite_eq_left (by have := Finset.mem_range.1 hi'; omega)],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hLs : ∀ n'', (Def46.sumTo Z n'').th.L ≤ 2 ^ n'' ∧
      (Def46.sumTo Z n'').om.L ≤ 2 ^ n'' := by
    intro n''
    refine piece_bands_auxLsum (F := fun i' ↦ Z (i' + 1)) (fun i' ↦ ?_) n''
    by_cases hle : i' + 1 ≤ n
    · have h := hLp (i' + 1) (by omega) hle
      exact ⟨h.1.trans (Nat.pow_le_pow_right (by norm_num) le_rfl),
          h.2.trans (Nat.pow_le_pow_right (by norm_num) le_rfl)⟩
    · rw [(hpf (i' + 1)).2 (by omega)]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hL1 := (hLs n'').1
  have hL2 := (hLs n'').2
  refine ⟨hL1, hL2, fun l q ↦ ?_⟩
  have hθs := nodeRows_pres2Sum_th ht₁τ (fun i' ↦ Z (i' + 1)) l q (fun i' ↦ (hZ i' l q).1) n''
  have hωs := nodeRows_pres2Sum ht₁τ (fun i' ↦ Z (i' + 1)) l q (fun i' ↦ (hZ i' l q).2) n''
  have hθ : NodeTimeRows (Icc t₁ τ) ((Def46.sumTo Z n'').th.g l q) i mt
      (fun j m _ ↦ ((n'' : ℝ) * (c * lg ^ c * (Ep))) * (c * lg ^ c * lam) ^ m *
        (rowG c' j * R' ^ j)) :=
    nodeRows_mono hθs le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (hsumb n'' hn'' j m)
  have hω : NodeTimeRows (Icc t₁ τ) ((Def46.sumTo Z n'').om.g l q) i mt
      (fun j m _ ↦ (|ν * l| * ((n'' : ℝ) * (c * lg ^ c * (Ep)))) *
        (c * lg ^ c * lam) ^ m * (rowG c' j * R' ^ j)) := by
    refine nodeRows_mono hωs le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
    have h := hsumb n'' hn'' j m
    rw [← Finset.sum_mul, ← Finset.sum_mul] at h ⊢
    rw [show (∑ i' ∈ Finset.range n'', |ν * l| * (if i' + 1 ≤ n then c * lg ^ c * (Ep) else 0))
        = |ν * l| * ∑ i' ∈ Finset.range n'', (if i' + 1 ≤ n then c * lg ^ c * (Ep) else 0) by
        rw [Finset.mul_sum]]
    have h' : (∑ i' ∈ Finset.range n'', (if i' + 1 ≤ n then c * lg ^ c * (Ep) else (0 : ℝ))) =
        (n'' : ℝ) * (c * lg ^ c * (Ep)) := by
      rw [Finset.sum_congr rfl fun i' hi' ↦ by
        rw [ite_eq_left (by have := Finset.mem_range.1 hi'; omega)],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h']
  refine ⟨hθ, hω, fun hl ↦ nodeRows_mono hω le_rfl le_rfl fun j _ m _ t _ ↦ ?_⟩
  have h1 : |ν * l| ≤ |ν| * 2 ^ n'' := by
    have := hνl l (2 ^ n'') (hl.trans hL2); simpa using this
  have hT : 0 ≤ Ep := (henv0 1 t₁ ⟨le_rfl, ht₁τ.le⟩).trans (henvPark 1 le_rfl t₁ ⟨le_rfl, ht₁τ.le⟩)
  have hrest : 0 ≤ ((n'' : ℝ) * (c * lg ^ c * (Ep))) * ((c * lg ^ c * lam) ^ m *
      (rowG c' j * R' ^ j)) := by
    have : 0 ≤ rowG c' j := by unfold rowG; exact pow_nonneg (by linarith) _
    have : 0 ≤ c' := by linarith
    positivity
  calc |ν * l| * ((n'' : ℝ) * (c * lg ^ c * (Ep))) * (c * lg ^ c * lam) ^ m *
        (rowG c' j * R' ^ j)
      = |ν * l| * (((n'' : ℝ) * (c * lg ^ c * (Ep))) * ((c * lg ^ c * lam) ^ m *
        (rowG c' j * R' ^ j))) := by ring
    _ ≤ (|ν| * 2 ^ n'') * (((n'' : ℝ) * (c * lg ^ c * (Ep))) *
        ((c * lg ^ c * lam) ^ m * (rowG c' j * R' ^ j))) :=
        mul_le_mul_of_nonneg_right h1 hrest
    _ = _ := by ring

/-- `nodeRowsFt_aux_famRows` for the piece family of a layer after the ramp: node rows of pieces `1`
to `n` with envelope `envScale` give node rows of the family `pieceFam n`, at most `2^n'` harmonics,
and node rows of the partial sums with the cap `2 θ_park` on the envelope, all with the larger
constant `c'` and rate `R'`. -/
theorem nodeRowsFt_all_aux_env (Pr : Profiles) {Cg : ℝ} {p : LayerParams} {κ : ℝ}
    {B : Background}
    (R : RecipeKin κ p.M B) (K : S4Const) {Nprev : ℝ} (hG : GaugeHyp κ p B K Nprev Cg)
    (hA : AmpBound p R) {i : ℕ} {L : ℝ} (hBT : BgTimeData κ p B K i L) {t₁ bbar : ℝ}
    (ht₁ : B.tIn + Nprev⁻¹ ≤ t₁)
    (ht₁τ : t₁ < B.τ) (hbbar : 0 ≤ bbar) {c : ℝ} (hc2 : 2 ≤ c) {c' R' : ℝ} (hcc' : c ≤ c')
    (hR' : c * (L + bbar * B.sigma κ) ≤ R')
    {n : ℕ} (mt : ℕ)
    (hIH : ∀ n', 1 ≤ n' → n' ≤ n → ∀ (l : ℕ) (q : Fin 2),
      NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').th.g l q) i mt
          (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n' t) *
            (c * Real.log p.N ^ c * lamPow p 1) ^ m *
            (rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
        NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').om.g l q) i mt
          (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R n' t) *
            (c * Real.log p.N ^ c * lamPow p 1) ^ m *
              (rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)))) :
    (∀ n', 1 ≤ n' → n' ≤ n → ∀ (l : ℕ) (q : Fin 2),
      NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev n n').th.g l q) i mt
          (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n' t) *
            (c * Real.log p.N ^ c * lamPow p 1) ^ m *
            (rowG c' j * R' ^ j)) ∧
        NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev n n').om.g l q) i mt
          (fun j m t ↦ (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * envScale p R n' t)) *
            (c * Real.log p.N ^ c * lamPow p 1) ^ m * (rowG c' j * R' ^ j)) ∧
        (l ≤ (pieceFam Pr p R Nprev n n').om.L →
          NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev n n').om.g l q) i mt
            (fun j m t ↦ (|B.nu κ p.N| * 2 ^ n' * (c * Real.log p.N ^ c * envScale p R n' t)) *
              (c * Real.log p.N ^ c * lamPow p 1) ^ m * (rowG c' j * R' ^ j)))) ∧
    (∀ n', 1 ≤ n' → n' ≤ n → (pieceFam Pr p R Nprev n n').th.L ≤ 2 ^ n' ∧
      (pieceFam Pr p R Nprev n n').om.L ≤ 2 ^ n') ∧
    (∀ n'', n'' ≤ n → (Def46.sumTo (pieceFam Pr p R Nprev n) n'').th.L ≤ 2 ^ n'' ∧
      (Def46.sumTo (pieceFam Pr p R Nprev n) n'').om.L ≤ 2 ^ n'' ∧ ∀ (l : ℕ) (q : Fin 2),
      NodeTimeRows (Icc t₁ B.τ) ((Def46.sumTo (pieceFam Pr p R Nprev n) n'').th.g l q) i mt
          (fun j m _ ↦ ((n'' : ℝ) * (c * Real.log p.N ^ c * (2 * p.thetaPark))) *
            (c * Real.log p.N ^ c * lamPow p 1) ^ m *
            (rowG c' j * R' ^ j)) ∧
        NodeTimeRows (Icc t₁ B.τ) ((Def46.sumTo (pieceFam Pr p R Nprev n) n'').om.g l q) i mt
          (fun j m _ ↦
            (|B.nu κ p.N * l| * ((n'' : ℝ) * (c * Real.log p.N ^ c * (2 * p.thetaPark)))) *
            (c * Real.log p.N ^ c * lamPow p 1) ^ m * (rowG c' j * R' ^ j)) ∧
        (l ≤ (Def46.sumTo (pieceFam Pr p R Nprev n) n'').om.L →
          NodeTimeRows (Icc t₁ B.τ) ((Def46.sumTo (pieceFam Pr p R Nprev n) n'').om.g l q) i mt
            (fun j m _ ↦
              (|B.nu κ p.N| * 2 ^ n'' * ((n'' : ℝ) * (c * Real.log p.N ^ c * (2 * p.thetaPark)))) *
              (c * Real.log p.N ^ c * lamPow p 1) ^ m * (rowG c' j * R' ^ j)))) := by
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ), hG.N_ge]
  have hlog : 1 ≤ Real.log p.N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hG.N_ge
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hlam : 0 ≤ lamPow p 1 := by unfold lamPow; exact Real.rpow_nonneg hNpos.le _
  have henv0 : ∀ k t, t ∈ Icc t₁ B.τ → 0 ≤ envScale p R k t :=
    fun k t ht ↦ (env_basic_pos p R hG hA k t (hera ht)).2.2.2
  have henvPark : ∀ n', 1 ≤ n' → ∀ t ∈ Icc t₁ B.τ, envScale p R n' t ≤ 2 * p.thetaPark := by
    intro n' hn' t ht
    unfold envScale
    have h1 : p.N ^ (-(2 * p.β * ((n' : ℝ) - 1))) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_
      have : (1 : ℝ) ≤ n' := by exact_mod_cast hn'
      have := p.β_pos; nlinarith
    have h2 := (hA t (hera ht)).2
    have h0 : 0 ≤ R.growth t * p.thetaSeed := by
      have := (hA t (hera ht)).1
      have : 0 < p.thetaSeed := by unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hNpos _
      positivity
    calc R.growth t * p.thetaSeed * p.N ^ (-(2 * p.β * ((n' : ℝ) - 1))) ≤
          R.growth t * p.thetaSeed * 1 :=
          mul_le_mul_of_nonneg_left h1 h0
      _ ≤ 2 * p.thetaPark := by rw [mul_one]; exact h2
  exact nodeRowsFt_aux_famRows ht₁τ (piece Pr p R Nprev) (pieceFam Pr p R Nprev n)
      (pieceFam_stable Pr p R Nprev n)
    (fun j hj ↦ ⟨(piece_bands Pr p R Nprev j hj).1, (piece_bands Pr p R Nprev j hj).2.1⟩)
      (envScale p R) (2 * p.thetaPark)
    (B.nu κ p.N) (Real.log p.N) (lamPow p 1) (B.sigma κ) L bbar henv0 henvPark hlog hlam hσ hL1
      hbbar hc2 hcc' hR' i mt hIH

/-- The arithmetic of the quadratic part of the temperature error at the node: the bound of
`nodeRowsFt_quadTh` with the sizes of the pieces inserted is at most
`360 c'^12 (LB + 1)³ tn nr Cc A³ G²` times `E = En N^(-2β)`, using `ΛP ≤ N`, `ν ≤ N G` and the size
`2 N^(-1 + β)` of the partial sums. -/
theorem nodeRowsFt_all_aux_absThQ {N β A Cc lam ΛP En E ν aZt aZωt aSθ aSω ξ KP G c' LB nr tn : ℝ}
    (hN1 : 1 ≤ N) (hβ : 0 < β) (hβ1 : β ≤ 1 / 80) (hA1 : 1 ≤ A) (hCc1 : 1 ≤ Cc) (hc'1 : 1 ≤ c')
    (hlam : lam = N ^ (2 * β)) (hΛP : ΛP = A * lam) (hΛN : ΛP ≤ N)
    (hEn0 : 0 ≤ En) (hE : E = En * N ^ (-(2 * β)))
    (haZ : aZt = A * En) (haZω : aZωt = ν * tn * aZt) (htn : 1 ≤ tn) (hνG : ν ≤ N * G)
    (haSθ : aSθ = nr * (A * (2 * N ^ (-1 + β)))) (hnr : 1 ≤ nr) (haSω : aSω = ν * (2 * tn) * aSθ)
    (hξ0 : 0 ≤ ξ) (hξG : ξ ≤ G) (hKP1 : 1 ≤ KP) (hKPG : KP ≤ G) (hLB : 1 ≤ LB) :
    4 * (LB + 1) * (LB + 1) * (3 * c' ^ 6 *
        ((Cc * N⁻¹ * aZωt) * (aSθ * ΛP) + (Cc * N⁻¹ * (ΛP * N⁻¹) * aZωt) *
          (aSθ * (ΛP + 3 * c' ^ 6 * N * LB * ξ)) +
          ((Cc * N⁻¹ * aSω) * (aZt * ΛP) + (Cc * N⁻¹ * (ΛP * N⁻¹) * aSω) *
            (aZt * (ΛP + 3 * c' ^ 6 * N * LB * ξ)))))
      ≤ (360 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 2) * E := by
  have hG1 : 1 ≤ G := by linarith
  have hN0 : 0 < N := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hlam1 : 1 ≤ lam := by rw [hlam]; exact Real.one_le_rpow hN1 (by positivity)
  have hΛP1 : 1 ≤ ΛP := by rw [hΛP]; exact one_le_mul_of_one_le_of_one_le hA1 hlam1
  have hΛP0 : 0 < ΛP := by linarith
  have hEn : En = E * lam := by
    rw [hE, hlam, mul_assoc, ← Real.rpow_add hN0, show -(2 * β) + 2 * β = 0 by ring,
        Real.rpow_zero, mul_one]
  have hE0 : 0 ≤ E := by rw [hE]; exact mul_nonneg hEn0 (Real.rpow_nonneg hN0.le _)
  have hνN : ν * N⁻¹ ≤ G := by rw [mul_inv_le_iff₀ hN0]; linarith
  have hl5 : lam * lam * N ^ (-1 + β) ≤ 1 := by
    rw [hlam, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hΛPN : ΛP * N⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hN0]; linarith
  subst haZω haSω
  subst haZ haSθ
  have hS1 : (Cc * N⁻¹ * (ν * tn * (A * En))) * (nr * (A * (2 * N ^ (-1 + β))) * ΛP) ≤
      (2 * Cc * tn * nr * A ^ 3) * G * E := by
    rw [hΛP, hEn]
    calc Cc * N⁻¹ * (ν * tn * (A * (E * lam))) * (nr * (A * (2 * N ^ (-1 + β))) * (A * lam))
        = (2 * Cc * tn * nr * A ^ 3) * ((ν * N⁻¹) * ((lam * lam * N ^ (-1 + β)) * E)) := by ring
      _ ≤ (2 * Cc * tn * nr * A ^ 3) * (G * (1 * E)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hνN (mul_le_mul_of_nonneg_right hl5 hE0) (by positivity) hG0)
            (by positivity)
      _ = _ := by ring
  have hS2 : (Cc * N⁻¹ * (ΛP * N⁻¹) * (ν * tn * (A * En))) *
      (nr * (A * (2 * N ^ (-1 + β))) * (ΛP + 3 * c' ^ 6 * N * LB * ξ)) ≤
      (8 * c' ^ 6 * LB * G ^ 2 * Cc * tn * nr * A ^ 3) * E := by
    have hpart : (Cc * N⁻¹ * (ν * tn * (A * En))) * (nr * (A * (2 * N ^ (-1 + β)))) ≤
        (2 * Cc * tn * nr * A ^ 2) * G * (E * lam) * N ^ (-1 + β) := by
      rw [hEn]
      calc Cc * N⁻¹ * (ν * tn * (A * (E * lam))) * (nr * (A * (2 * N ^ (-1 + β))))
          = (2 * Cc * tn * nr * A ^ 2) * (ν * N⁻¹) * (E * lam) * N ^ (-1 + β) := by ring
        _ ≤ (2 * Cc * tn * nr * A ^ 2) * G * (E * lam) * N ^ (-1 + β) := by
            have : 0 ≤ E * lam := by positivity
            gcongr
    have hfac : (ΛP * N⁻¹) * (ΛP + 3 * c' ^ 6 * N * LB * ξ) ≤ ΛP * (1 + 3 * c' ^ 6 * LB * G) := by
      have h1 : (ΛP * N⁻¹) * ΛP ≤ 1 * ΛP := mul_le_mul_of_nonneg_right hΛPN hΛP0.le
      have h2 : (ΛP * N⁻¹) * (3 * c' ^ 6 * N * LB * ξ) = ΛP * (3 * c' ^ 6 * LB * ξ) := by field_simp
      have h3 : ΛP * (3 * c' ^ 6 * LB * ξ) ≤ ΛP * (3 * c' ^ 6 * LB * G) := by gcongr
      nlinarith
    calc (Cc * N⁻¹ * (ΛP * N⁻¹) * (ν * tn * (A * En))) * (nr * (A * (2 * N ^ (-1 + β))) *
        (ΛP + 3 * c' ^ 6 * N * LB * ξ))
        = ((Cc * N⁻¹ * (ν * tn * (A * En))) * (nr * (A * (2 * N ^ (-1 + β))))) *
          ((ΛP * N⁻¹) * (ΛP + 3 * c' ^ 6 * N * LB * ξ)) := by
          linarith
      _ ≤ ((2 * Cc * tn * nr * A ^ 2) * G * (E * lam) * N ^ (-1 + β)) *
          (ΛP * (1 + 3 * c' ^ 6 * LB * G)) :=
          mul_le_mul hpart hfac (by positivity) (by positivity)
      _ = (2 * Cc * tn * nr * A ^ 3 * G * (1 + 3 * c' ^ 6 * LB * G)) *
          ((lam * lam * N ^ (-1 + β)) * E) := by rw [hΛP]; ring
      _ ≤ (2 * Cc * tn * nr * A ^ 3 * G * (1 + 3 * c' ^ 6 * LB * G)) * (1 * E) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl5 hE0) (by positivity)
      _ ≤ (8 * c' ^ 6 * LB * G ^ 2 * Cc * tn * nr * A ^ 3) * E := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_right ?_ hE0
          have : 1 + 3 * c' ^ 6 * LB * G ≤ 4 * c' ^ 6 * LB * G := by
            have h :=
              one_le_mul_of_one_le_of_one_le
                  (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc'1 : (1 : ℝ) ≤ c' ^ 6) hLB) hG1
            linarith
          calc 2 * Cc * tn * nr * A ^ 3 * G * (1 + 3 * c' ^ 6 * LB * G) ≤
                2 * Cc * tn * nr * A ^ 3 * G * (4 * c' ^ 6 * LB * G) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
  have hS3 : (Cc * N⁻¹ * (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))))) * ((A * En) * ΛP) ≤
      (4 * Cc * tn * nr * A ^ 3) * G * E := by
    linarith
  have hS4 : (Cc * N⁻¹ * (ΛP * N⁻¹) * (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))))) *
      ((A * En) * (ΛP + 3 * c' ^ 6 * N * LB * ξ)) ≤
      (16 * c' ^ 6 * LB * G ^ 2 * Cc * tn * nr * A ^ 3) * E := by linarith
  have hquad : 4 * (LB + 1) * (LB + 1) * (3 * c' ^ 6 *
      ((Cc * N⁻¹ * (ν * tn * (A * En))) * (nr * (A * (2 * N ^ (-1 + β))) * ΛP) +
        (Cc * N⁻¹ * (ΛP * N⁻¹) * (ν * tn * (A * En))) *
          (nr * (A * (2 * N ^ (-1 + β))) * (ΛP + 3 * c' ^ 6 * N * LB * ξ)) +
        ((Cc * N⁻¹ * (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))))) * ((A * En) * ΛP) +
          (Cc * N⁻¹ * (ΛP * N⁻¹) * (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))))) *
            ((A * En) * (ΛP + 3 * c' ^ 6 * N * LB * ξ))))) ≤
      (360 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 2) * E := by
    have hsum : (Cc * N⁻¹ * (ν * tn * (A * En))) * (nr * (A * (2 * N ^ (-1 + β))) * ΛP) +
        (Cc * N⁻¹ * (ΛP * N⁻¹) * (ν * tn * (A * En))) *
          (nr * (A * (2 * N ^ (-1 + β))) * (ΛP + 3 * c' ^ 6 * N * LB * ξ)) +
        ((Cc * N⁻¹ * (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))))) * ((A * En) * ΛP) +
          (Cc * N⁻¹ * (ΛP * N⁻¹) * (ν * (2 * tn) * (nr * (A * (2 * N ^ (-1 + β)))))) *
            ((A * En) * (ΛP + 3 * c' ^ 6 * N * LB * ξ))) ≤
        (30 * c' ^ 6 * LB * G ^ 2 * Cc * tn * nr * A ^ 3) * E := by
      have h := add_le_add (add_le_add hS1 hS2) (add_le_add hS3 hS4)
      refine h.trans ?_
      have hX : 0 ≤ Cc * tn * nr * A ^ 3 * E := by positivity
      have hc6 : (1 : ℝ) ≤ c' ^ 6 := one_le_pow₀ hc'1
      have hGc : G ≤ c' ^ 6 * LB * G ^ 2 := by
        calc G = G * 1 * 1 * 1 := by ring
          _ ≤ G * G * c' ^ 6 * LB := by gcongr
          _ = c' ^ 6 * LB * G ^ 2 := by ring
      have e : (2 * Cc * tn * nr * A ^ 3) * G * E +
          (8 * c' ^ 6 * LB * G ^ 2 * Cc * tn * nr * A ^ 3) * E +
          ((4 * Cc * tn * nr * A ^ 3) * G * E +
            (16 * c' ^ 6 * LB * G ^ 2 * Cc * tn * nr * A ^ 3) * E)
          = (6 * G + 24 * (c' ^ 6 * LB * G ^ 2)) * (Cc * tn * nr * A ^ 3 * E) := by ring
      rw [e]
      calc (6 * G + 24 * (c' ^ 6 * LB * G ^ 2)) * (Cc * tn * nr * A ^ 3 * E)
          ≤ (6 * (c' ^ 6 * LB * G ^ 2) + 24 * (c' ^ 6 * LB * G ^ 2)) * (Cc * tn * nr * A ^ 3 * E) :=
            mul_le_mul_of_nonneg_right (by linarith) hX
        _ = _ := by ring
    calc 4 * (LB + 1) * (LB + 1) * (3 * c' ^ 6 * _) ≤
          4 * (LB + 1) * (LB + 1) *
          (3 * c' ^ 6 * ((30 * c' ^ 6 * LB * G ^ 2 * Cc * tn * nr * A ^ 3) * E)) := by
          gcongr
      _ = (360 * (c' ^ 6 * c' ^ 6) * ((LB + 1) * (LB + 1) * LB) * tn * nr * Cc * A ^ 3 * G ^ 2) *
          E := by ring
      _ ≤ (360 * c' ^ 12 * (LB + 1) ^ 3 * tn * nr * Cc * A ^ 3 * G ^ 2) * E := by
          refine mul_le_mul_of_nonneg_right ?_ hE0
          have hL3 : (LB + 1) * (LB + 1) * LB ≤ (LB + 1) ^ 3 := by
            have : LB ≤ LB + 1 := by linarith
            calc (LB + 1) * (LB + 1) * LB ≤
                  (LB + 1) * (LB + 1) * (LB + 1) := mul_le_mul_of_nonneg_left this (by positivity)
              _ = (LB + 1) ^ 3 := by ring
          rw [show c' ^ 6 * c' ^ 6 = c' ^ 12 by ring]
          gcongr
  exact hquad

end Layer
end BoussinesqBlowup
