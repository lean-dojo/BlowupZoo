/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Levels
public import AffineCore.Cascade.Framework.Operators
import AffineCore.Cascade.Construction.Lem53BridgeAux
import AffineCore.Cascade.Framework.ClassesOps
import AffineCore.Cascade.Framework.AmpMatrix
import AffineCore.Cascade.Framework.Parity

/-!
# Vanishing rules for part B of Lemma 5.6

Part B of Lemma 5.6 (`LevelFlatnessStatement`) says that in a level setting every level of order
`n ≥ 1`, its stream function, its corrections and its sources vanish on the flat core `|a| < ℓ / 2`,
and that all of them vanish before the planting time. We prove the rules behind this. Vanishing
before planting (`Early`) passes through every operator of the recursion (`l56B_early_objects`).
Independence of `a` on the flat core (`InnerIndep`) holds for level zero, whose envelope is constant
there, and makes slow derivatives vanish. Vanishing on the flat core (`FlatCore`) then propagates
level by level through the sources (`l56B_fc_sources`) and the forced system (`l56B_level_flat`,
`l56B_levels_flat`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.FlatCoreCalculus

open BoussinesqBlowup
open AffineCore.CascadeClasses
open AffineCore.Cascade
open AffineCore.Construction.Cascade

/-- A function that vanishes before planting is flat to infinite order at the planting time. -/
theorem _root_.AffineCore.CascadeClasses.Early.flatAtTin {D : Frame} {φ : P3 → ℝ}
    (hφ : Early D.tin φ) :
    FlatAtTin D φ :=
  fun w x hx ↦ hφ.iter w x hx.le

/-- Independence of `a` on the flat core is closed under sums. -/
private theorem l56B_ind_add {D : Frame} {φ ψ : P3 → ℝ} (hφ : InnerIndep D φ)
    (hψ : InnerIndep D ψ) :
    InnerIndep D (fun x ↦ φ x + ψ x) := fun x hx y hy h1 h2 h3 h4 ↦ by
  change φ x + ψ x = φ y + ψ y
  rw [hφ x hx y hy h1 h2 h3 h4, hψ x hx y hy h1 h2 h3 h4]

/-- Independence of `a` on the flat core is closed under products. -/
private theorem l56B_ind_mul {D : Frame} {φ ψ : P3 → ℝ} (hφ : InnerIndep D φ)
    (hψ : InnerIndep D ψ) :
    InnerIndep D (fun x ↦ φ x * ψ x) := fun x hx y hy h1 h2 h3 h4 ↦ by
  change φ x * ψ x = φ y * ψ y
  rw [hφ x hx y hy h1 h2 h3 h4, hψ x hx y hy h1 h2 h3 h4]

/-- A function of `t` and `s` alone is independent of `a`. -/
private theorem l56B_ind_ts (D : Frame) (c : ℝ → ℝ → ℝ) : InnerIndep D (fun x ↦ c x.1 x.2.1) :=
  fun x _ y _ h1 h2 _ _ ↦ by change c x.1 x.2.1 = c y.1 y.2.1; rw [h1, h2]

/-- Zero is independent of `a`. -/
private theorem l56B_ind_zero (D : Frame) :
    InnerIndep D (fun _ ↦ (0 : ℝ)) := fun _ _ _ _ _ _ _ _ ↦ rfl

/-- Independence of `a` on the flat core passes to the `s` antiderivative. -/
private theorem l56B_ind_sAnti {D : Frame} {φ : P3 → ℝ} (hφ : InnerIndep D φ) :
    InnerIndep D (sAnti φ) := by
  intro x hx y hy h1 h2 h3 h4
  change (2 * π)⁻¹ • ∫ u in (0 : ℝ)..2 * π, (π - u) • φ (x - u • Ltr.s.vec)
      = (2 * π)⁻¹ • ∫ u in (0 : ℝ)..2 * π, (π - u) • φ (y - u • Ltr.s.vec)
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  have e1 : ∀ z : P3, (z - u • Ltr.s.vec).1 = z.1 := fun z ↦ by simp [Ltr.vec]
  have e2 : ∀ z : P3, (z - u • Ltr.s.vec).2.1 = z.2.1 - u := fun z ↦ by simp [Ltr.vec]
  have e3 : ∀ z : P3, (z - u • Ltr.s.vec).2.2 = z.2.2 := fun z ↦ by simp [Ltr.vec]
  have hsx : x - u • Ltr.s.vec ∈ D.slab := by
    change D.t0 < (x - u • Ltr.s.vec).1 ∧ (x - u • Ltr.s.vec).1 < D.Tstar
    rw [e1]; exact hx
  have hsy : y - u • Ltr.s.vec ∈ D.slab := by
    change D.t0 < (y - u • Ltr.s.vec).1 ∧ (y - u • Ltr.s.vec).1 < D.Tstar
    rw [e1]; exact hy
  change (π - u) • φ (x - u • Ltr.s.vec) = (π - u) • φ (y - u • Ltr.s.vec)
  rw [hφ _ hsx _ hsy (by rw [e1, e1, h1]) (by rw [e2, e2, h2]) (by rw [e3]; exact h3)
    (by rw [e3]; exact h4)]

/-- Independence of `a` on the flat core passes to directional derivatives. -/
private theorem l56B_ind_dd {D : Frame} {φ : P3 → ℝ} (hφ : InnerIndep D φ) (v : P3) :
    InnerIndep D (dd v φ) := by
  intro x hx y hy h1 h2 h3 h4
  set h : P3 := y - x with hh
  have hyx : y = x + h := by rw [hh]; abel
  have hU := CascadeClasses.isOpen_core D
  have hxU : x ∈ D.slab ∩ {z : P3 | ‖z.2.2‖ < D.ell / 2} := ⟨hx, h3⟩
  have hyU : y ∈ D.slab ∩ {z : P3 | ‖z.2.2‖ < D.ell / 2} := ⟨hy, h4⟩
  have hev : φ =ᶠ[𝓝 x] fun z ↦ φ (z + h) := by
    have m1 : ∀ᶠ z in 𝓝 x, z ∈ D.slab ∩ {z : P3 | ‖z.2.2‖ < D.ell / 2} := hU.mem_nhds hxU
    have m2 : ∀ᶠ z in 𝓝 x, z + h ∈ D.slab ∩ {z : P3 | ‖z.2.2‖ < D.ell / 2} := by
      have hc : Continuous fun z : P3 ↦ z + h := continuous_id.add continuous_const
      have : x + h ∈ D.slab ∩ {z : P3 | ‖z.2.2‖ < D.ell / 2} := by rw [← hyx]; exact hyU
      exact hc.continuousAt.eventually_mem (hU.mem_nhds this)
    filter_upwards [m1, m2] with z hz hzh
    have ht : z.1 = (z + h).1 := by
      change z.1 = z.1 + (y - x).1
      rw [Prod.fst_sub, h1, sub_self, add_zero]
    have hs : z.2.1 = (z + h).2.1 := by
      change z.2.1 = z.2.1 + (y - x).2.1
      rw [Prod.snd_sub, Prod.fst_sub, h2, sub_self, add_zero]
    exact hφ z hz.1 (z + h) hzh.1 ht hs hz.2 hzh.2
  change fderiv ℝ φ x v = fderiv ℝ φ y v
  rw [hev.fderiv_eq, fderiv_comp_add_right, ← hyx]

/-- A function independent of `a` on the flat core has derivatives along slow directions that vanish
there. -/
private theorem l56B_ind_flat_dirA {D : Frame} {φ : P3 → ℝ} (hφ : InnerIndep D φ) (u : R2) :
    CascadeClasses.FlatCore D (dd (CascadeClasses.dirA u) φ) := by
  intro x hs hx
  change CascadeClasses.dd ((0 : ℝ), (0 : ℝ), u) φ x = 0
  rw [CascadeClasses.dd_dirA_eq]
  have h0 := AmpOpBridge.flatCore_dd_of_innerIndep hφ 0 x hs hx
  have h1 := AmpOpBridge.flatCore_dd_of_innerIndep hφ 1 x hs hx
  change CascadeClasses.dd (CascadeClasses.Ltr.a 0).vec φ x = 0 at h0
  change CascadeClasses.dd (CascadeClasses.Ltr.a 1).vec φ x = 0 at h1
  rw [h0, h1, mul_zero, mul_zero, add_zero]

section EarlyBuilders

/-- The stream function of a function that vanishes before planting vanishes before planting. -/
theorem l56B_early_Psi {D : Frame} (L : LayerCoeffs) {X : P3 → ℝ} (h : Early D.tin X) :
    Early D.tin (Psi L X) :=
  ((h.sAnti).mul_right (fun y ↦ L.kinv y.1)).mul_right (fun _ ↦ (L.N * L.sigma)⁻¹)

/-- If every level vanishes before planting, so do the stream functions, the corrections and the
three sources of every level. -/
theorem l56B_early_objects {D : Frame} (L : LayerCoeffs) {Z : ℕ → LevelPair}
    (hZ : ∀ j, Early D.tin (lvV Z j) ∧ Early D.tin (lvW Z j)) :
    (∀ j, Early D.tin (PsiLv L Z j)) ∧ (∀ j, Early D.tin (Zflat L Z j)) ∧
    (∀ j, Early D.tin (Zq L Z j)) ∧ (∀ j, Early D.tin (calZ L Z j)) ∧
    (∀ n, Early D.tin (Stheta L Z n)) ∧ (∀ n, Early D.tin (Somega L Z n)) ∧
    (∀ n, Early D.tin (Stomega L Z n)) := by
  have hΨ : ∀ j, Early D.tin (PsiLv L Z j) := fun j ↦ l56B_early_Psi L (hZ j).2
  have hZf : ∀ j, Early D.tin (Zflat L Z j) := fun j ↦ by
    match j with
    | 0 => exact Early.zero D.tin
    | 1 => exact (Early.D1 L.cp (hΨ 0)).mul_right _
    | q + 2 =>
      exact ((Early.D1 L.cp (hΨ (q + 1))).mul_right _).add (Early.DeltaM L.Cm (hΨ q))
  have hZq : ∀ j, Early D.tin (Zq L Z j) := fun j ↦
    ((((hΨ j).dd _).dd _).mul_right _).add (hZf j)
  have hZ1 : ∀ q, Early D.tin (termZ1 L Z q) := fun q ↦
    (((((hZ (q - 1)).2.dd _).mul_right _).add
      (((hZ (q - 1)).2.dd _).mul_right _)).mul_right _).mul_right _
  have hZ2 : ∀ q, Early D.tin (termZ2 L Z q) := fun q ↦ by
    match q with
    | 0 => exact Early.zero D.tin
    | 1 => exact Early.zero D.tin
    | q + 2 => exact (Early.DeltaM L.Cm (hΨ q)).mul_right _
  have hcZ : ∀ q, Early D.tin (calZ L Z q) := fun q ↦ (hZ1 q).add (hZ2 q)
  have hT1 : ∀ n, Early D.tin (termT1 L Z n) := fun n ↦
    (((hΨ (n - 1)).dd _).neg.mul_left _).add (((hΨ (n - 1)).dd _).mul_left _)
  have hT2 : ∀ n, Early D.tin (termT2 L Z n) := fun n ↦
    (Early.fsum _ (fun i _ ↦ Early.Js (hΨ i) (hZ (n - 1 - i)).1 L.p)).mul_right _
  have hT3 : ∀ n, Early D.tin (termT3 L Z n) := fun n ↦
    Early.fsum _ (fun i _ ↦ Early.brA (hΨ i) _)
  have hSθ : ∀ n, Early D.tin (Stheta L Z n) := fun n ↦ ((hT1 n).add (hT2 n)).add (hT3 n)
  have hU1 : ∀ n, Early D.tin (termU1 L Z n) := fun n ↦
    ((Early.D1 L.cp (hΨ (n - 1))).mul_right _).dd _
  have hU2 : ∀ n, Early D.tin (termU2 L Z n) := fun n ↦ by
    match n with
    | 0 => exact Early.zero D.tin
    | 1 => exact Early.zero D.tin
    | m + 2 => exact (Early.DeltaM L.Cm (hΨ m)).dd _
  have hU3 : ∀ n, Early D.tin (termU3 L Z n) := fun n ↦
    ((((hZ (n - 1)).1.dd _).mul_right _).add (((hZ (n - 1)).1.dd _).mul_right _)).neg
  have hU4 : ∀ n, Early D.tin (termU4 L Z n) := fun n ↦
    (Early.fsum _ (fun i _ ↦ Early.Js (hΨ i) (hZq (n - 1 - i)) L.p)).mul_right _
  have hU5 : ∀ n, Early D.tin (termU5 L Z n) := fun n ↦
    Early.fsum _ (fun i _ ↦ Early.brA (hΨ i) _)
  have hSω : ∀ n, Early D.tin (Somega L Z n) := fun n ↦
    ((((hU1 n).add (hU2 n)).add (hU3 n)).add (hU4 n)).add (hU5 n)
  have hSωt : ∀ n, Early D.tin (Stomega L Z n) := fun n ↦ (hSω n).mul_right _
  exact ⟨hΨ, hZf, hZq, hcZ, hSθ, hSω, hSωt⟩

end EarlyBuilders

section CoreBuilders

/-- Vanishing on the flat core passes to the stream function. -/
theorem l56B_fc_Psi {D : Frame} (L : LayerCoeffs) {X : P3 → ℝ} (h : FlatCore D X) :
    FlatCore D (Psi L X) :=
  FlatCore.mul_right (FlatCore.mul_right (FlatCore.sAnti h) (fun y ↦ L.kinv y.1))
    (fun _ ↦ (L.N * L.sigma)⁻¹)

/-- `D1 cp X` vanishes on the flat core when the mixed derivatives `∂_a ∂_s X` do. -/
private theorem l56B_fc_D1 {D : Frame} (cp : Fin 2 → ℝ → ℝ) {X : P3 → ℝ}
    (h : ∀ k, FlatCore D (dd (Ltr.a k).vec (dd Ltr.s.vec X))) : FlatCore D (D1 cp X) :=
  FlatCore.mul_right (FlatCore.add (FlatCore.mul_right (h 0) _) (FlatCore.mul_right (h 1) _)) _

/-- `DeltaM Cm X` vanishes on the flat core when the slow derivatives of `X` do. -/
private theorem l56B_fc_DeltaM {D : Frame} (Cm : Fin 2 → Fin 2 → ℝ → ℝ) {X : P3 → ℝ}
    (h : ∀ l, FlatCore D (dd (Ltr.a l).vec X)) : FlatCore D (DeltaM Cm X) :=
  FlatCore.fsum _ (fun _ _ ↦ FlatCore.fsum _ (fun l _ ↦ FlatCore.mul_right (FlatCore.dd (h l) _) _))

/-- `Js p X X'` vanishes on the flat core when `dperp p X` and `dperp p X'` do. -/
private theorem l56B_fc_Js {D : Frame} (p : R2) {X X' : P3 → ℝ} (hX : FlatCore D (dperp p X))
    (hX' : FlatCore D (dperp p X')) : FlatCore D (Js p X X') :=
  FlatCore.sub (FlatCore.mul_right hX' _) (FlatCore.mul_right hX _)

/-- `brA X X'` vanishes on the flat core when the slow derivatives of `X` do. -/
private theorem l56B_fc_brA {D : Frame} {X X' : P3 → ℝ} (h : ∀ k, FlatCore D (dd (Ltr.a k).vec X)) :
    FlatCore D (brA X X') :=
  FlatCore.add (FlatCore.neg (FlatCore.mul_left (h 1) _)) (FlatCore.mul_left (h 0) _)

/-- The flat core facts of level `j` that the sources above it use: vanishing of the slow
derivatives of its temperature, vorticity, stream function and `∂_s` of the stream function, and of
the derivatives along `p⊥` of its temperature, stream function and `Zq`. -/
def L56BHyp (D : Frame) (L : LayerCoeffs) (Z : ℕ → LevelPair) (j : ℕ) : Prop :=
  (∀ k, FlatCore D (dd (Ltr.a k).vec (lvV Z j))) ∧ (∀ k, FlatCore D (dd (Ltr.a k).vec (lvW Z j))) ∧
  (∀ k, FlatCore D (dd (Ltr.a k).vec (PsiLv L Z j))) ∧
  (∀ k, FlatCore D (dd (Ltr.a k).vec (dd Ltr.s.vec (PsiLv L Z j)))) ∧
  FlatCore D (dperp L.p (lvV Z j)) ∧ FlatCore D (dperp L.p (PsiLv L Z j)) ∧
  FlatCore D (dperp L.p (Zq L Z j))

/-- Level zero satisfies `L56BHyp` when its temperature and vorticity are independent of `a` on the
flat core. -/
private theorem l56B_hyp_zero {D : Frame} (L : LayerCoeffs) {Z : ℕ → LevelPair}
    (hV : InnerIndep D (lvV Z 0)) (hW : InnerIndep D (lvW Z 0)) : L56BHyp D L Z 0 := by
  have hΨ : InnerIndep D (PsiLv L Z 0) := by
    change InnerIndep D (fun y ↦ (L.N * L.sigma)⁻¹ * (L.kinv y.1 * sAnti (lvW Z 0) y))
    exact l56B_ind_mul (l56B_ind_ts D fun _ _ ↦ (L.N * L.sigma)⁻¹)
      (l56B_ind_mul (l56B_ind_ts D fun t _ ↦ L.kinv t) (l56B_ind_sAnti hW))
  have hΨs : InnerIndep D (dd Ltr.s.vec (PsiLv L Z 0)) := l56B_ind_dd hΨ _
  have hZq : InnerIndep D (Zq L Z 0) := by
    change InnerIndep D (fun x ↦ L.N ^ 2 * L.kap x.1 * dd Ltr.s.vec (dd Ltr.s.vec (PsiLv L Z 0)) x
      + Zflat L Z 0 x)
    exact l56B_ind_add (l56B_ind_mul (l56B_ind_ts D fun t _ ↦ L.N ^ 2 * L.kap t)
      (l56B_ind_dd hΨs _)) (l56B_ind_zero D)
  exact ⟨AmpOpBridge.flatCore_dd_of_innerIndep hV, AmpOpBridge.flatCore_dd_of_innerIndep hW,
      AmpOpBridge.flatCore_dd_of_innerIndep hΨ, AmpOpBridge.flatCore_dd_of_innerIndep hΨs,
    l56B_ind_flat_dirA hV _, l56B_ind_flat_dirA hΨ _, l56B_ind_flat_dirA hZq _⟩

/-- The flat correction of level `j` vanishes on the flat core when the levels below satisfy
`L56BHyp`. -/
private theorem l56B_fc_Zflat {D : Frame} (L : LayerCoeffs) {Z : ℕ → LevelPair} (j : ℕ)
    (hH : ∀ i, i < j → L56BHyp D L Z i) : FlatCore D (Zflat L Z j) := by
  match j with
  | 0 => exact FlatCore.zero D
  | 1 => exact FlatCore.mul_right (l56B_fc_D1 L.cp (hH 0 (by omega)).2.2.2.1) _
  | q + 2 =>
    exact FlatCore.add (FlatCore.mul_right (l56B_fc_D1 L.cp (hH (q + 1) (by omega)).2.2.2.1) _)
      (l56B_fc_DeltaM L.Cm (hH q (by omega)).2.2.1)

/-- A level `j` whose temperature, vorticity and flat correction vanish on the flat core satisfies
`L56BHyp`. -/
private theorem l56B_hyp_pos {D : Frame} (L : LayerCoeffs) {Z : ℕ → LevelPair} {j : ℕ}
    (hV : FlatCore D (lvV Z j)) (hW : FlatCore D (lvW Z j)) (hZf : FlatCore D (Zflat L Z j)) :
    L56BHyp D L Z j := by
  have hΨ : FlatCore D (PsiLv L Z j) := l56B_fc_Psi L hW
  have hZq : FlatCore D (Zq L Z j) :=
    FlatCore.add (FlatCore.mul_right (FlatCore.dd (FlatCore.dd hΨ _) _) _) hZf
  exact ⟨fun _ ↦ FlatCore.dd hV _, fun _ ↦ FlatCore.dd hW _, fun _ ↦ FlatCore.dd hΨ _,
    fun _ ↦ FlatCore.dd (FlatCore.dd hΨ _) _, FlatCore.dd hV _, FlatCore.dd hΨ _, FlatCore.dd hZq _⟩

/-- If level zero is independent of `a` on the flat core and the levels `1 ≤ j < n` vanish there,
all levels below `n` satisfy `L56BHyp`. -/
theorem l56B_hyp_all {D : Frame} (L : LayerCoeffs) {Z : ℕ → LevelPair}
    (hV0 : InnerIndep D (lvV Z 0)) (hW0 : InnerIndep D (lvW Z 0)) (n : ℕ)
    (hpos : ∀ j, 1 ≤ j → j < n → FlatCore D (lvV Z j) ∧ FlatCore D (lvW Z j)) :
    ∀ j, j < n → L56BHyp D L Z j := by
  have key : ∀ m : ℕ, ∀ j, j < m → j < n → L56BHyp D L Z j := by
    intro m
    induction m with
    | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
    | succ m ih =>
      intro j hj hjn
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact ih j h hjn
      · cases j with
        | zero => exact l56B_hyp_zero L hV0 hW0
        | succ q =>
          exact l56B_hyp_pos L (hpos (q + 1) (by omega) hjn).1 (hpos (q + 1) (by omega) hjn).2
            (l56B_fc_Zflat L (q + 1) (fun i hi ↦ ih i hi (by omega)))
  exact fun j hj ↦ key (j + 1) j (Nat.lt_succ_self j) hj

/-- For `n ≥ 1`, the three sources and the correction of level `n` vanish on the flat core when the
levels below satisfy `L56BHyp`. -/
theorem l56B_fc_sources {D : Frame} (L : LayerCoeffs) {Z : ℕ → LevelPair} {n : ℕ} (hn : 1 ≤ n)
    (hH : ∀ j, j < n → L56BHyp D L Z j) :
    FlatCore D (Stheta L Z n) ∧ FlatCore D (Somega L Z n) ∧ FlatCore D (Stomega L Z n) ∧
    FlatCore D (calZ L Z n) := by
  have hlt : n - 1 < n := by omega
  have hT1 : FlatCore D (termT1 L Z n) :=
    FlatCore.add (FlatCore.mul_left (FlatCore.neg ((hH _ hlt).2.2.1 1)) _)
      (FlatCore.mul_left ((hH _ hlt).2.2.1 0) _)
  have hT2 : FlatCore D (termT2 L Z n) :=
    FlatCore.mul_right (FlatCore.fsum _ (fun i hi ↦
      l56B_fc_Js L.p (hH i (Finset.mem_range.1 hi)).2.2.2.2.2.1
        (hH (n - 1 - i) (by omega)).2.2.2.2.1)) _
  have hT3 : FlatCore D (termT3 L Z n) :=
    FlatCore.fsum _ (fun i hi ↦
      l56B_fc_brA (hH i (by have := Finset.mem_range.1 hi; omega)).2.2.1)
  have hSθ : FlatCore D (Stheta L Z n) := FlatCore.add (FlatCore.add hT1 hT2) hT3
  have hU1 : FlatCore D (termU1 L Z n) :=
    FlatCore.dd (FlatCore.mul_right (l56B_fc_D1 L.cp (hH _ hlt).2.2.2.1) _) _
  have hU2 : FlatCore D (termU2 L Z n) := by
    match n, hH with
    | 0, _ => exact FlatCore.zero D
    | 1, _ => exact FlatCore.zero D
    | m + 2, hH => exact FlatCore.dd (l56B_fc_DeltaM L.Cm (hH m (by omega)).2.2.1) _
  have hU3 : FlatCore D (termU3 L Z n) :=
    FlatCore.neg (FlatCore.add (FlatCore.mul_right ((hH _ hlt).1 0) _)
      (FlatCore.mul_right ((hH _ hlt).1 1) _))
  have hU4 : FlatCore D (termU4 L Z n) :=
    FlatCore.mul_right (FlatCore.fsum _ (fun i hi ↦
      l56B_fc_Js L.p (hH i (Finset.mem_range.1 hi)).2.2.2.2.2.1
        (hH (n - 1 - i) (by omega)).2.2.2.2.2.2)) _
  have hU5 : FlatCore D (termU5 L Z n) :=
    FlatCore.fsum _ (fun i hi ↦
      l56B_fc_brA (hH i (by have := Finset.mem_range.1 hi; omega)).2.2.1)
  have hSω : FlatCore D (Somega L Z n) :=
    FlatCore.add (FlatCore.add (FlatCore.add (FlatCore.add hU1 hU2) hU3) hU4) hU5
  have hSωt : FlatCore D (Stomega L Z n) := FlatCore.mul_right hSω _
  have hZ1 : FlatCore D (termZ1 L Z n) :=
    FlatCore.mul_right (FlatCore.mul_right (FlatCore.add (FlatCore.mul_right ((hH _ hlt).2.1 0) _)
      (FlatCore.mul_right ((hH _ hlt).2.1 1) _)) _) _
  have hZ2 : FlatCore D (termZ2 L Z n) := by
    match n, hH with
    | 0, _ => exact FlatCore.zero D
    | 1, _ => exact FlatCore.zero D
    | q + 2, hH => exact FlatCore.mul_right (l56B_fc_DeltaM L.Cm (hH q (by omega)).2.2.1) _
  exact ⟨hSθ, hSω, hSωt, FlatCore.add hZ1 hZ2⟩

end CoreBuilders

section Levels

/-- The first component of the level pair is the temperature. -/
theorem l56B_yPair_fst (Y : ℕ → LevelPair) (n : ℕ) (x : P3) : (yPair Y n x) 0 = lvV Y n x := by
  simp [yPair, e]

/-- The second component of the level pair is the vorticity. -/
theorem l56B_yPair_snd (Y : ℕ → LevelPair) (n : ℕ) (x : P3) : (yPair Y n x) 1 = lvW Y n x := by
  simp [yPair, e]

/-- A solution of the forced system vanishes before planting. -/
theorem l56B_early_of_solves {D : Frame} {L : LayerCoeffs} {ah bh : ℝ → ℝ} {Y : ℕ → LevelPair}
    {n : ℕ} (h : SolvesForced D ah bh (fPair L Y n) (yPair Y n)) :
    Early D.tin (lvV Y n) ∧ Early D.tin (lvW Y n) :=
  ⟨fun x hx ↦ by rw [← l56B_yPair_fst, h.planted x hx]; rfl,
    fun x hx ↦ by rw [← l56B_yPair_snd, h.planted x hx]; rfl⟩

/-- The level zero shape `P(t) F(s) f(a / ℓ)` vanishes before planting when `P` does. -/
theorem l56B_prod_early {D : Frame} {P : ℝ → ℝ} (hP : ∀ t : ℝ, t ≤ D.tin → P t = 0) (F : ℝ → ℝ)
    (f : R2 → ℝ) : Early D.tin (fun z : P3 ↦ P z.1 * F z.2.1 * gLift D.ell f z) :=
  fun x hx ↦ by simp [hP x.1 hx]

/-- The level zero shape is independent of `a` on the flat core when `f = 1` on the ball of radius
`1/2`. -/
theorem l56B_prod_ind {D : Frame} (P F : ℝ → ℝ) {f : R2 → ℝ}
    (hf : ∀ a : R2, ‖a‖ < 1 / 2 → f a = 1) :
    InnerIndep D (fun z : P3 ↦ P z.1 * F z.2.1 * gLift D.ell f z) := by
  have hg : ∀ z : P3, ‖z.2.2‖ < D.ell / 2 → gLift D.ell f z = 1 := by
    intro z hz
    apply hf
    change ‖D.ell⁻¹ • z.2.2‖ < 1 / 2
    rw [norm_smul, norm_inv, Real.norm_of_nonneg D.ell_pos.le, inv_mul_lt_iff₀ D.ell_pos]
    linarith
  intro x _ y _ h1 h2 h3 h4
  change P x.1 * F x.2.1 * gLift D.ell f x = P y.1 * F y.2.1 * gLift D.ell f y
  rw [hg x h3, hg y h4, h1, h2]

/-- A solution of the forced system whose two forcings vanish on the flat core vanishes there. -/
private theorem l56B_level_flat {D : Frame} {L : LayerCoeffs} {ah bh : ℝ → ℝ}
    (hah : ContDiffOn ℝ ∞ ah D.cdom) (hbh : ContDiffOn ℝ ∞ bh D.cdom) {Y : ℕ → LevelPair} {n : ℕ}
    (h : SolvesForced D ah bh (fPair L Y n) (yPair Y n)) (hθ : FlatCore D (fTheta L Y n))
    (hω : FlatCore D (fOmega L Y n)) : FlatCore D (lvV Y n) ∧ FlatCore D (lvW Y n) := by
  have hA : ContinuousOn (fun t ↦ ampOp (ah t) (bh t)) D.cdom := by
    rw [AmpOpBridge.lem_5_3_br_ampOp_fun_eq]
    exact (Framework.Cascade.contDiffOn_ampMatrix hah hbh).continuousOn
  have main : ∀ x ∈ D.slab, ‖x.2.2‖ < D.ell / 2 → yPair Y n x = 0 := by
    intro x hs hx
    rcases le_or_gt x.1 D.tin with hle | hlt
    · exact h.planted x hle
    · have hb : x.1 < D.Tstar := hs.2
      have hsub : Icc D.tin x.1 ⊆ D.cdom :=
        fun t ht ↦ ⟨D.t0_lt_tin.trans_le ht.1, ht.2.trans_lt hs.2⟩
      have hg0 : ∀ t ∈ Icc D.tin x.1, fPair L Y n (t, x.2) = 0 := by
        intro t ht
        have hts : ((t, x.2) : P3) ∈ D.slab := ⟨D.t0_lt_tin.trans_le ht.1, ht.2.trans_lt hs.2⟩
        change fTheta L Y n (t, x.2) • e 0 + fOmega L Y n (t, x.2) • e 1 = 0
        rw [hθ (t, x.2) hts hx, hω (t, x.2) hts hx, zero_smul, zero_smul, add_zero]
      have hz' : ∀ t ∈ Icc D.tin x.1, HasDerivAt (fun τ ↦ yPair Y n (τ, x.2))
          (ampOp (ah t) (bh t) (yPair Y n (t, x.2)) + fPair L Y n (t, x.2)) t :=
        fun t ht ↦ h.ode x.2.1 x.2.2 t (hsub ht)
      have hw' : ∀ t ∈ Icc D.tin x.1, HasDerivAt (fun _ : ℝ ↦ (0 : R2))
          (ampOp (ah t) (bh t) 0 + fPair L Y n (t, x.2)) t := by
        intro t ht
        rw [hg0 t ht, map_zero, add_zero]
        exact hasDerivAt_const t 0
      have heq := Framework.Cascade.amp_unique hA hb (fun t ↦ fPair L Y n (t, x.2))
        (fun t ht ↦ (hz' t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hw' t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hz' t (Ico_subset_Icc_self ht)) (fun t ht ↦ hw' t (Ico_subset_Icc_self ht))
        (by exact h.planted _ le_rfl)
      exact heq ⟨hlt.le, le_rfl⟩
  exact ⟨fun x hs hx ↦ by rw [← l56B_yPair_fst, main x hs hx]; rfl,
    fun x hs hx ↦ by rw [← l56B_yPair_snd, main x hs hx]; rfl⟩

/-- If level zero is independent of `a` on the flat core and each level `1 ≤ n ≤ J` solves its
forced system, the levels `1 ≤ n ≤ J` vanish on the flat core. -/
theorem l56B_levels_flat {D : Frame} {L : LayerCoeffs} {ah bh : ℝ → ℝ}
    (hah : ContDiffOn ℝ ∞ ah D.cdom) (hbh : ContDiffOn ℝ ∞ bh D.cdom) {Y : ℕ → LevelPair} {J : ℕ}
    (hsol : ∀ n : ℕ, 1 ≤ n → n ≤ J → SolvesForced D ah bh (fPair L Y n) (yPair Y n))
    (hV0 : InnerIndep D (lvV Y 0)) (hW0 : InnerIndep D (lvW Y 0)) :
    ∀ n, 1 ≤ n → n ≤ J → FlatCore D (lvV Y n) ∧ FlatCore D (lvW Y n) := by
  have key : ∀ m : ℕ, ∀ n, n < m → 1 ≤ n → n ≤ J → FlatCore D (lvV Y n) ∧ FlatCore D (lvW Y n) := by
    intro m
    induction m with
    | zero => intro n hn; exact absurd hn (Nat.not_lt_zero n)
    | succ m ih =>
      intro n hn h1 hJ
      have hH := l56B_hyp_all L hV0 hW0 n (fun j hj hjn ↦ ih j (by omega) hj (by omega))
      obtain ⟨hSθ, -, hSωt, -⟩ := l56B_fc_sources L h1 hH
      exact l56B_level_flat hah hbh (hsol n h1 hJ) (FlatCore.neg (FlatCore.Pne hSθ))
        (FlatCore.neg (FlatCore.sAnti (FlatCore.Pne hSωt)))
  exact fun n h1 hJ ↦ key (n + 1) n (Nat.lt_succ_self n) h1 hJ

/-- Truncation at `J + 1` keeps the levels up to `J`. -/
theorem l56B_trunc_of_le {Y : ℕ → LevelPair} {J j : ℕ} (hj : j ≤ J) :
    lvV (truncLv Y (J + 1)) j = lvV Y j ∧ lvW (truncLv Y (J + 1)) j = lvW Y j := by
  have : j < J + 1 := Nat.lt_succ_of_le hj
  simp [lvV, lvW, truncLv, this]

/-- Truncation at `J + 1` sets the levels above `J` to zero. -/
theorem l56B_trunc_of_gt {Y : ℕ → LevelPair} {J j : ℕ} (hj : J < j) :
    lvV (truncLv Y (J + 1)) j = (fun _ ↦ 0) ∧ lvW (truncLv Y (J + 1)) j = (fun _ ↦ 0) := by
  have : ¬ j < J + 1 := by omega
  simp [lvV, lvW, truncLv, this]

end Levels

end AffineCore.Construction.Cascade.FlatCoreCalculus
