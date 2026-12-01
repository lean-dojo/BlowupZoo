/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Construction.Decomp
import AffineCore.Cascade.Framework.Operators
import AffineCore.Cascade.Construction.GradedSumCalculus

/-!
# The statement sources agree with the framework sources

The cascade lemma writes the sources of the level recursion with the statement's `LayerCoeffs`,
while the leaf bounds are proved for the builders of `Builders.lean`. Under `CoeffsAgree` and the
regularity of the level family, the statement sources `Cascade.Stheta` and `Cascade.Stomega` equal
the builders on the slab (`sources_agree`, `sources_agree'`), term by term with the factor `σ / N`
of the vorticity terms. The sources also vanish before planting (`Early`, `Planted`) and are smooth,
and the forcing of each level is a regular forcing (`forcing_regular`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.LevelSourcesAux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses
open AffineCore.Construction.Cascade.Decomp

section PsiCalc

/-- The stream function `PsiS` of a smooth vorticity is smooth on the slab. -/
private theorem psiS_contDiffOn {D : Frame} {Sc : Scales} {kinv : ℝ → ℝ} {W : P3 → ℝ}
    (hk : ContDiffOn ℝ ∞ kinv D.cdom) (hW : ContDiffOn ℝ ∞ W D.slab) :
    ContDiffOn ℝ ∞ (PsiS Sc kinv W) D.slab :=
  contDiffOn_const.mul ((contDiffOn_tlift hk).mul (contDiffOn_sAnti D.isOpen_slab D.sCyl_slab hW))

/-- A derivative along a direction with no time part passes through a factor that depends on time
only. -/
private theorem dd_tlift_mul {c : ℝ → ℝ} {φ : P3 → ℝ} {x : P3} (hc : DifferentiableAt ℝ c x.1)
    (hφ : DifferentiableAt ℝ φ x) {v : P3} (hv : v.1 = 0) :
    dd v (fun y ↦ c y.1 * φ y) x = c x.1 * dd v φ x := by
  have hc' : DifferentiableAt ℝ (tlift c) x := by
    have := hc.hasDerivAt.hasFDerivAt.comp x (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × R2))
    exact this.differentiableAt
  have e2 := dd_bilin (ContinuousLinearMap.mul ℝ ℝ) hc' hφ v
  simp only [ContinuousLinearMap.mul_apply'] at e2
  rw [show (fun y : P3 ↦ c y.1 * φ y) = fun y ↦ tlift c y * φ y from rfl, e2, dd_tlift hc, hv]
  simp [tlift]

/-- On the slab, a derivative with no time part commutes with the stream function `PsiS`. -/
private theorem dd_psiS {D : Frame} {Sc : Scales} {kinv : ℝ → ℝ} {W : P3 → ℝ}
    (hk : ContDiffOn ℝ ∞ kinv D.cdom) (hW : ContDiffOn ℝ ∞ W D.slab) {v : P3}
    (hv : v.1 = 0) : EqOn (dd v (PsiS Sc kinv W)) (PsiS Sc kinv (dd v W)) D.slab := by
  intro x hx
  unfold PsiS
  have hsA : ContDiffOn ℝ ∞ (sAnti W) D.slab := contDiffOn_sAnti D.isOpen_slab D.sCyl_slab hW
  have hk' : ContDiffOn ℝ ∞ (tlift kinv) D.slab := contDiffOn_tlift hk
  have hprod : ContDiffOn ℝ ∞ (fun y ↦ kinv y.1 * sAnti W y) D.slab := hk'.mul hsA
  have hd1 : DifferentiableAt ℝ (fun y ↦ kinv y.1 * sAnti W y) x :=
    differentiableAt_of_contDiffOn D.isOpen_slab hprod hx
  have e1 : dd v (fun y ↦ (Sc.N * Sc.sigma)⁻¹ * (kinv y.1 * sAnti W y)) x
      = (Sc.N * Sc.sigma)⁻¹ * dd v (fun y ↦ kinv y.1 * sAnti W y) x := by
    have := dd_const_smul hd1 ((Sc.N * Sc.sigma)⁻¹) v
    simpa only [smul_eq_mul] using this
  rw [e1]
  congr 1
  have hkdiff : DifferentiableAt ℝ kinv x.1 :=
    (hk.contDiffAt (D.isOpen_cdom.mem_nhds hx)).differentiableAt (by simp)
  rw [dd_tlift_mul hkdiff (differentiableAt_of_contDiffOn D.isOpen_slab hsA hx) hv,
    dd_sAnti D.isOpen_slab D.sCyl_slab hW v hx]

/-- On the slab, `∂_s PsiS W = (N σ)⁻¹ kinv W` for a smooth `s` periodic `W` of zero `s` mean. -/
private theorem dd_s_psiS {D : Frame} {Sc : Scales} {kinv : ℝ → ℝ} {W : P3 → ℝ}
    (hk : ContDiffOn ℝ ∞ kinv D.cdom) (hW : ContDiffOn ℝ ∞ W D.slab)
    (hper : SPeriodic W) (hmean : ∀ x ∈ D.slab, smean W x = 0) :
    EqOn (dd Ltr.s.vec (PsiS Sc kinv W)) (fun x ↦ (Sc.N * Sc.sigma)⁻¹ * (kinv x.1 * W x))
      D.slab := by
  intro x hx
  rw [dd_psiS hk hW (show (Ltr.s.vec : P3).1 = 0 from rfl) hx]
  unfold PsiS
  rw [← dd_sAnti D.isOpen_slab D.sCyl_slab hW Ltr.s.vec hx,
    dd_s_sAnti D.isOpen_slab D.sCyl_slab hW hper hx, Pne, hmean x hx, sub_zero]

/-- On the slab, a slow derivative of `∂_s PsiS W` is `(N σ)⁻¹ kinv` times that derivative of `W`,
for a smooth `s` periodic `W` of zero `s` mean. -/
private theorem dd_a_dd_s_psiS {D : Frame} {Sc : Scales} {kinv : ℝ → ℝ} {W : P3 → ℝ}
    (hk : ContDiffOn ℝ ∞ kinv D.cdom) (hW : ContDiffOn ℝ ∞ W D.slab)
    (hper : SPeriodic W) (hmean : ∀ x ∈ D.slab, smean W x = 0) {v : P3} (hv : v.1 = 0) :
    EqOn (dd v (dd Ltr.s.vec (PsiS Sc kinv W)))
      (fun x ↦ (Sc.N * Sc.sigma)⁻¹ * (kinv x.1 * dd v W x)) D.slab := by
  intro x hx
  rw [dd_congr D.isOpen_slab (dd_s_psiS hk hW hper hmean) v hx]
  have hkdiff : DifferentiableAt ℝ kinv x.1 :=
    (hk.contDiffAt (D.isOpen_cdom.mem_nhds hx)).differentiableAt (by simp)
  have hWd : DifferentiableAt ℝ W x := differentiableAt_of_contDiffOn D.isOpen_slab hW hx
  have hd : DifferentiableAt ℝ (fun y ↦ kinv y.1 * W y) x :=
    differentiableAt_of_contDiffOn D.isOpen_slab ((contDiffOn_tlift hk).mul hW) hx
  have e1 : dd v (fun y ↦ (Sc.N * Sc.sigma)⁻¹ * (kinv y.1 * W y)) x
      = (Sc.N * Sc.sigma)⁻¹ * dd v (fun y ↦ kinv y.1 * W y) x := by
    have := dd_const_smul hd ((Sc.N * Sc.sigma)⁻¹) v
    simpa only [smul_eq_mul] using this
  rw [e1, dd_tlift_mul hkdiff hWd hv]

/-- On the slab, `σ D1 cp (PsiS W)` is the mixed correction `(2 / N) kinv (cp · ∇_a W)`. -/
private theorem sigma_D1_psiS {D : Frame} {Sc : Scales} {kinv : ℝ → ℝ} {W : P3 → ℝ}
    (hk : ContDiffOn ℝ ∞ kinv D.cdom) (hW : ContDiffOn ℝ ∞ W D.slab)
    (hper : SPeriodic W) (hmean : ∀ x ∈ D.slab, smean W x = 0) (cp : Fin 2 → ℝ → ℝ) :
    EqOn (fun x ↦ Sc.sigma * D1 cp (PsiS Sc kinv W) x)
      (fun x ↦ (2 / Sc.N) * (kinv x.1 * (cp 0 x.1 * dd (Ltr.a 0).vec W x
        + cp 1 x.1 * dd (Ltr.a 1).vec W x))) D.slab := by
  intro x hx
  have hN := Sc.N_pos.ne'
  have hσ := Sc.sigma_pos.ne'
  simp only [D1]
  rw [dd_a_dd_s_psiS hk hW hper hmean (show ((Ltr.a 0).vec : P3).1 = 0 from rfl) hx,
    dd_a_dd_s_psiS hk hW hper hmean (show ((Ltr.a 1).vec : P3).1 = 0 from rfl) hx]
  field_simp

end PsiCalc

section Terms

/-- On the slab the statement's term `termT1` equals the builder `T1`. -/
private theorem termT1_eqOn {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns} {Y : ℕ → AffineCore.Cascade.LevelPair} (h : CoeffsAgree D Sc L Lfw)
    (hk : ContDiffOn ℝ ∞ Lfw.kinv D.cdom)
    (hY : FamilyRegular D Y) (n : ℕ) :
    EqOn (AffineCore.Cascade.termT1 L Y n) (T1 Sc Lfw Y n) D.slab := by
  intro x hx
  have hPsi := Psi_eq h
  obtain ⟨-, -, -, -, -, -, hG, -⟩ := h
  have hW := (hY (n - 1)).2.1
  simp only [AffineCore.Cascade.termT1, T1, AffineCore.Cascade.PsiLv, AffineCore.Cascade.lvW, hPsi,
    hG]
  have e0 := dd_psiS (Sc := Sc) hk hW (show ((Ltr.a 0).vec : P3).1 = 0 from rfl) hx
  have e1 := dd_psiS (Sc := Sc) hk hW (show ((Ltr.a 1).vec : P3).1 = 0 from rfl) hx
  rw [e0, e1]
  ring

/-- `σ / N` times the statement's `termU2` is the builder `U2`. -/
private theorem termU2_eq {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns} {Y : ℕ → AffineCore.Cascade.LevelPair} (h : CoeffsAgree D Sc L Lfw)
    (n : ℕ) (x : P3) :
    L.sigma / L.N * AffineCore.Cascade.termU2 L Y n x = U2 Sc Lfw Y n x := by
  have hPsi := Psi_eq h
  obtain ⟨hN, hs, -, -, -, hCm, -⟩ := h
  rcases n with _ | _ | n
  · simp [AffineCore.Cascade.termU2, U2]
  · simp [AffineCore.Cascade.termU2, U2]
  · simp only [AffineCore.Cascade.termU2, U2, AffineCore.Cascade.PsiLv,
        AffineCore.Cascade.lvW, hPsi,
      hN, hs, hCm]

/-- On the slab the inner function of the statement's `termU1`, scaled by `σ / N`, is the mixed
correction of the builder `U1`. -/
private theorem U1_inner_eqOn {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns} {Y : ℕ → AffineCore.Cascade.LevelPair} (h : CoeffsAgree D Sc L Lfw)
    (hk : ContDiffOn ℝ ∞ Lfw.kinv D.cdom)
    (hY : FamilyRegular D Y) (n : ℕ) :
    EqOn (fun x ↦ L.sigma / L.N *
      (L.N * CascadeClasses.D1 L.cp (AffineCore.Cascade.PsiLv L Y (n - 1)) x))
      (fun x ↦ (2 / Sc.N) * (Lfw.kinv x.1 * (Lfw.cp 0 x.1 * dd (Ltr.a 0).vec (Y (n - 1)).2 x
        + Lfw.cp 1 x.1 * dd (Ltr.a 1).vec (Y (n - 1)).2 x))) D.slab := by
  intro x hx
  have hPsi := Psi_eq h
  obtain ⟨hN, hs, -, -, hcp, -, -, -, -, hN0, hσ0⟩ := h
  obtain ⟨-, hW, -, hper, hmean⟩ := hY (n - 1)
  have key := sigma_D1_psiS (Sc := Sc) hk hW hper hmean Lfw.cp hx
  simp only at key
  change L.sigma / L.N * (L.N * CascadeClasses.D1 L.cp (AffineCore.Cascade.PsiLv L Y (n - 1)) x) = _
  simp only [AffineCore.Cascade.PsiLv, AffineCore.Cascade.lvW, hPsi, hN, hs, hcp]
  rw [← key]
  field_simp

/-- On the slab `σ / N` times the statement's `termU1` equals the builder `U1`. -/
private theorem termU1_eqOn {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns} {Y : ℕ → AffineCore.Cascade.LevelPair} (h : CoeffsAgree D Sc L Lfw)
    (hk : ContDiffOn ℝ ∞ Lfw.kinv D.cdom)
    (hcp : ∀ k, ContDiffOn ℝ ∞ (Lfw.cp k) D.cdom) (hY : FamilyRegular D Y) (n : ℕ) :
    EqOn (fun x ↦ L.sigma / L.N * AffineCore.Cascade.termU1 L Y n x) (U1 Sc Lfw Y n) D.slab := by
  intro x hx
  have hin := U1_inner_eqOn h hk hY n
  have hW := (hY (n - 1)).2.1
  have hg : ContDiffOn ℝ ∞ (fun x ↦ (2 / Sc.N) * (Lfw.kinv x.1 * (Lfw.cp 0 x.1
      * dd (Ltr.a 0).vec (Y (n - 1)).2 x + Lfw.cp 1 x.1 * dd (Ltr.a 1).vec (Y (n - 1)).2 x)))
      D.slab :=
    contDiffOn_const.mul ((contDiffOn_tlift hk).mul
      (((contDiffOn_tlift (hcp 0)).mul (contDiffOn_dd D.isOpen_slab hW _)).add
        ((contDiffOn_tlift (hcp 1)).mul (contDiffOn_dd D.isOpen_slab hW _))))
  have hf : DifferentiableAt ℝ
      (fun x ↦ L.N * CascadeClasses.D1 L.cp (AffineCore.Cascade.PsiLv L Y (n - 1)) x) x := by
    have hN0 : L.N ≠ 0 := by rw [h.1]; exact Sc.N_pos.ne'
    have hσ0 : L.sigma ≠ 0 := by rw [h.2.1]; exact Sc.sigma_pos.ne'
    have hsc : (fun x ↦ L.N * CascadeClasses.D1 L.cp (AffineCore.Cascade.PsiLv L Y (n - 1)) x)
        =ᶠ[𝓝 x] fun x ↦ (L.N / L.sigma) • ((2 / Sc.N) * (Lfw.kinv x.1 * (Lfw.cp 0 x.1
          * dd (Ltr.a 0).vec (Y (n - 1)).2 x +
            Lfw.cp 1 x.1 * dd (Ltr.a 1).vec (Y (n - 1)).2 x))) := by
      filter_upwards [D.isOpen_slab.mem_nhds hx] with y hy
      have e := hin hy
      simp only at e
      rw [smul_eq_mul, ← e]
      field_simp
    refine (((differentiableAt_of_contDiffOn D.isOpen_slab hg hx).const_smul
      (L.N / L.sigma)).congr_of_eventuallyEq hsc)
  change L.sigma / L.N * dd CascadeClasses.Ltr.t.vec
      (fun x ↦ L.N * CascadeClasses.D1 L.cp (AffineCore.Cascade.PsiLv L Y (n - 1)) x) x = _
  rw [U1, ← smul_eq_mul, ← dd_const_smul hf]
  exact dd_congr D.isOpen_slab hin _ hx

/-- The builder correction `calZ` with the value 0 at level 0. -/
@[expose]
def zTail (Sc : Scales) (Lfw : LayerCoeffFns) (Y : ℕ → AffineCore.Cascade.LevelPair) (q : ℕ) :
    P3 → ℝ :=
  fun x ↦ if q = 0 then 0 else Construction.Cascade.calZ Sc Lfw Y q x

/-- On the slab `σ / N` times the statement's `Zflat` equals `zTail`. -/
private theorem Zflat_eqOn {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns} {Y : ℕ → AffineCore.Cascade.LevelPair} (h : CoeffsAgree D Sc L Lfw)
    (hk : ContDiffOn ℝ ∞ Lfw.kinv D.cdom)
    (hY : FamilyRegular D Y) (q : ℕ) :
    EqOn (fun x ↦ L.sigma / L.N * AffineCore.Cascade.Zflat L Y q x) (zTail Sc Lfw Y q) D.slab := by
  intro x hx
  have hPsi := Psi_eq h
  have hin := U1_inner_eqOn h hk hY
  obtain ⟨hN, hs, -, -, _, hCm, -⟩ := h
  rcases q with _ | _ | q
  · simp [AffineCore.Cascade.Zflat, zTail]
  · have e := hin 1 hx
    simp only [Nat.sub_self] at e
    change L.sigma / L.N * (L.N * CascadeClasses.D1 L.cp (AffineCore.Cascade.PsiLv L Y 0) x) = _
    simp only [zTail, Construction.Cascade.calZ, Z1, Z2, add_zero, Nat.sub_self]
    exact e
  · have e := hin (q + 2) hx
    simp only [show q + 2 - 1 = q + 1 from by omega] at e
    change L.sigma / L.N * (L.N * CascadeClasses.D1 L.cp (AffineCore.Cascade.PsiLv L Y (q + 1)) x
      + CascadeClasses.DeltaM L.Cm (AffineCore.Cascade.PsiLv L Y q) x) = _
    simp only [zTail, Nat.succ_ne_zero, ite_false, Construction.Cascade.calZ, Z1, Z2,
      show q + 1 + 1 - 1 = q + 1 from by omega]
    rw [mul_add, e]
    simp only [AffineCore.Cascade.PsiLv, AffineCore.Cascade.lvW, hPsi, hN, hs, hCm]

/-- On the slab `σ / N` times the statement's `Zq` is the `s` derivative of the vorticity plus
`zTail`. -/
theorem Zq_eqOn {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns} {Y : ℕ → AffineCore.Cascade.LevelPair} (h : CoeffsAgree D Sc L Lfw)
    (hk : ContDiffOn ℝ ∞ Lfw.kinv D.cdom)
    (hY : FamilyRegular D Y) (q : ℕ) :
    EqOn (fun x ↦ L.sigma / L.N * AffineCore.Cascade.Zq L Y q x)
      (fun x ↦ dd Ltr.s.vec (Y q).2 x + zTail Sc Lfw Y q x) D.slab := by
  intro x hx
  have hPsi := Psi_eq h
  have hfl := Zflat_eqOn h hk hY q hx
  simp only at hfl
  obtain ⟨hN, hs, -, hkv, -, -, -, -, hkk, -⟩ := h
  obtain ⟨-, hW, -, hper, hmean⟩ := hY q
  have e := dd_a_dd_s_psiS (Sc := Sc) hk hW hper hmean (show (Ltr.s.vec : P3).1 = 0 from rfl) hx
  simp only at e
  have hκ : L.kap x.1 * Lfw.kinv x.1 = 1 := by rw [← hkv]; exact hkk x.1 hx
  change L.sigma / L.N * (L.N ^ 2 * L.kap x.1 * dd CascadeClasses.Ltr.s.vec
      (dd CascadeClasses.Ltr.s.vec
      (AffineCore.Cascade.PsiLv L Y q)) x + AffineCore.Cascade.Zflat L Y q x) = _
  rw [mul_add, hfl]
  congr 1
  simp only [AffineCore.Cascade.PsiLv, AffineCore.Cascade.lvW, hPsi, hN, hs]
  rw [e]
  have hN0 := Sc.N_pos.ne'
  have hσ0 := Sc.sigma_pos.ne'
  generalize dd Ltr.s.vec (Y q).2 x = d
  calc Sc.sigma / Sc.N * (Sc.N ^ 2 * L.kap x.1 * ((Sc.N * Sc.sigma)⁻¹ * (Lfw.kinv x.1 * d)))
      = (L.kap x.1 * Lfw.kinv x.1) * d := by field_simp
    _ = d := by rw [hκ, one_mul]

end Terms

section Bilin

/-- The Jacobian `Js` is homogeneous in its second argument. -/
private theorem Js_const_mul_right (p : R2) (Ψ Φ : P3 → ℝ) (c : ℝ) (x : P3) :
    Js p Ψ (fun y ↦ c * Φ y) x = c * Js p Ψ Φ x := by
  simp only [Js, dperp, GradedSumCalculus.dd_const_mul]; ring

/-- The bracket `brA` is homogeneous in its second argument. -/
private theorem brA_const_mul_right (Ψ Φ : P3 → ℝ) (c : ℝ) (x : P3) :
    brA Ψ (fun y ↦ c * Φ y) x = c * brA Ψ Φ x := by
  simp only [brA, GradedSumCalculus.dd_const_mul]; ring

/-- The Jacobian `Js` is additive in its second argument at points where both summands are
differentiable. -/
private theorem Js_add_right (p : R2) (Ψ : P3 → ℝ) {Φ₁ Φ₂ : P3 → ℝ} {x : P3}
    (h₁ : DifferentiableAt ℝ Φ₁ x) (h₂ : DifferentiableAt ℝ Φ₂ x) :
    Js p Ψ (fun y ↦ Φ₁ y + Φ₂ y) x = Js p Ψ Φ₁ x + Js p Ψ Φ₂ x := by
  simp only [Js, dperp, dd_add' h₁ h₂]; ring

/-- The bracket `brA` is additive in its second argument at points where both summands are
differentiable. -/
private theorem brA_add_right (Ψ : P3 → ℝ) {Φ₁ Φ₂ : P3 → ℝ} {x : P3}
    (h₁ : DifferentiableAt ℝ Φ₁ x) (h₂ : DifferentiableAt ℝ Φ₂ x) :
    brA Ψ (fun y ↦ Φ₁ y + Φ₂ y) x = brA Ψ Φ₁ x + brA Ψ Φ₂ x := by
  simp only [brA, dd_add' h₁ h₂]; ring

/-- On the slab, `Js p Ψ Φ` only depends on `Φ` on the slab. -/
private theorem Js_congr_right {D : Frame} (p : R2) (Ψ : P3 → ℝ) {Φ Φ' : P3 → ℝ}
    (h : EqOn Φ Φ' D.slab) {x : P3}
    (hx : x ∈ D.slab) : Js p Ψ Φ x = Js p Ψ Φ' x := by
  simp only [Js, dperp, dd_congr D.isOpen_slab h _ hx]

/-- On the slab, `brA Ψ Φ` only depends on `Φ` on the slab. -/
private theorem brA_congr_right {D : Frame} (Ψ : P3 → ℝ) {Φ Φ' : P3 → ℝ} (h : EqOn Φ Φ' D.slab)
    {x : P3} (hx : x ∈ D.slab) : brA Ψ Φ x = brA Ψ Φ' x := by
  simp only [brA, dd_congr D.isOpen_slab h _ hx]

/-- The Jacobian with the zero function vanishes. -/
private theorem Js_zero_right (p : R2) (Ψ : P3 → ℝ) (x : P3) : Js p Ψ (fun _ ↦ (0 : ℝ)) x = 0 := by
  simp [Js, dperp, dd]

/-- The bracket with the zero function vanishes. -/
private theorem brA_zero_right (Ψ : P3 → ℝ) (x : P3) : brA Ψ (fun _ ↦ (0 : ℝ)) x = 0 := by
  simp [brA, dd]

end Bilin

section Smooth

/-- The builder correction `calZ` of a regular family with smooth coefficients is smooth on the
slab. -/
private theorem contDiffOn_calZ_lf {D : Frame} {Sc : Scales} {Lfw : LayerCoeffFns}
    {Y : ℕ → AffineCore.Cascade.LevelPair} (hk : ContDiffOn ℝ ∞ Lfw.kinv D.cdom)
    (hcp : ∀ k, ContDiffOn ℝ ∞ (Lfw.cp k) D.cdom) (hCm : ∀ k l, ContDiffOn ℝ ∞ (Lfw.Cm k l) D.cdom)
    (hY : FamilyRegular D Y) (q : ℕ) :
    ContDiffOn ℝ ∞ (Construction.Cascade.calZ Sc Lfw Y q) D.slab := by
  have hW := fun j ↦ (hY j).2.1
  have hZ1 : ContDiffOn ℝ ∞ (Z1 Sc Lfw Y q) D.slab := by
    unfold Z1
    exact contDiffOn_const.mul ((contDiffOn_tlift hk).mul
      (((contDiffOn_tlift (hcp 0)).mul (contDiffOn_dd D.isOpen_slab (hW _) _)).add
        ((contDiffOn_tlift (hcp 1)).mul (contDiffOn_dd D.isOpen_slab (hW _) _))))
  have hZ2 : ContDiffOn ℝ ∞ (Z2 Sc Lfw Y q) D.slab := by
    rcases q with _ | _ | q
    · exact contDiffOn_const
    · exact contDiffOn_const
    · unfold Z2
      exact contDiffOn_const.mul
          (GradedSumCalculus.contDiffOn_DeltaM hCm (psiS_contDiffOn hk (hW q)))
  unfold Construction.Cascade.calZ
  exact hZ1.add hZ2

/-- `zTail` is smooth on the slab. -/
private theorem contDiffOn_zTail {D : Frame} {Sc : Scales} {Lfw : LayerCoeffFns}
    {Y : ℕ → AffineCore.Cascade.LevelPair} (hk : ContDiffOn ℝ ∞ Lfw.kinv D.cdom)
    (hcp : ∀ k, ContDiffOn ℝ ∞ (Lfw.cp k) D.cdom) (hCm : ∀ k l, ContDiffOn ℝ ∞ (Lfw.Cm k l) D.cdom)
    (hY : FamilyRegular D Y) (q : ℕ) : ContDiffOn ℝ ∞ (zTail Sc Lfw Y q) D.slab := by
  unfold zTail
  by_cases hq : q = 0
  · simp only [hq, ite_true]; exact contDiffOn_const
  · simp only [hq, ite_false]; exact contDiffOn_calZ_lf hk hcp hCm hY q

end Smooth

section U45

/-- On the slab one summand of the statement's `termU4`, scaled by `σ / N`, equals the matching
summands of the builders `U4W` and `U4Z`. -/
private theorem U4_summand_eqOn {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns} {Y : ℕ → AffineCore.Cascade.LevelPair} (h : CoeffsAgree D Sc L Lfw)
    (hk : ContDiffOn ℝ ∞ Lfw.kinv D.cdom)
    (hcp : ∀ k, ContDiffOn ℝ ∞ (Lfw.cp k) D.cdom) (hCm : ∀ k l, ContDiffOn ℝ ∞ (Lfw.Cm k l) D.cdom)
    (hY : FamilyRegular D Y) (i j : ℕ) {x : P3} (hx : x ∈ D.slab) :
    L.sigma / L.N * (L.N * Js Sc.p (PsiS Sc Lfw.kinv (Y i).2) (AffineCore.Cascade.Zq L Y j) x)
      = Sc.N * (dd Ltr.s.vec (PsiS Sc Lfw.kinv (Y i).2) x * dd Ltr.s.vec (dperp Sc.p (Y j).2) x
          - dd Ltr.s.vec (dd Ltr.s.vec (Y j).2) x * PsiS Sc Lfw.kinv (dperp Sc.p (Y i).2) x)
        + Sc.N * Js Sc.p (PsiS Sc Lfw.kinv (Y i).2) (zTail Sc Lfw Y j) x := by
  have hZ := Zq_eqOn h hk hY j
  have hN : L.N = Sc.N := h.1
  have hWj := (hY j).2.1
  have hWi := (hY i).2.1
  have hds : DifferentiableAt ℝ (dd Ltr.s.vec (Y j).2) x :=
    differentiableAt_of_contDiffOn D.isOpen_slab (contDiffOn_dd D.isOpen_slab hWj _) hx
  have hzt : DifferentiableAt ℝ (zTail Sc Lfw Y j) x :=
    differentiableAt_of_contDiffOn D.isOpen_slab (contDiffOn_zTail hk hcp hCm hY j) hx
  have e1 : L.sigma / L.N *
      (L.N * Js Sc.p (PsiS Sc Lfw.kinv (Y i).2) (AffineCore.Cascade.Zq L Y j) x)
      = L.N * Js Sc.p (PsiS Sc Lfw.kinv (Y i).2)
          (fun y ↦ L.sigma / L.N * AffineCore.Cascade.Zq L Y j y) x := by
    rw [Js_const_mul_right]; ring
  rw [e1, Js_congr_right (D := D) Sc.p _ hZ hx, Js_add_right Sc.p _ hds hzt, hN, mul_add]
  congr 1
  have hv : (dirA (Mat2.perp Sc.p) : P3).1 = 0 := rfl
  simp only [Js]
  rw [show dperp Sc.p (dd Ltr.s.vec (Y j).2) x = dd Ltr.s.vec (dperp Sc.p (Y j).2) x from
      LeafU4Aux.dd_comm_U4 hWj _ _ hx,
    show dperp Sc.p (PsiS Sc Lfw.kinv (Y i).2) x = PsiS Sc Lfw.kinv (dperp Sc.p (Y i).2) x from
      dd_psiS hk hWi hv hx]

/-- On the slab `σ / N` times the statement's `termU4` equals the builder `U4`, for `n ≥ 1`. -/
private theorem termU4_eqOn {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns} {Y : ℕ → AffineCore.Cascade.LevelPair} (h : CoeffsAgree D Sc L Lfw)
    (hk : ContDiffOn ℝ ∞ Lfw.kinv D.cdom)
    (hcp : ∀ k, ContDiffOn ℝ ∞ (Lfw.cp k) D.cdom) (hCm : ∀ k l, ContDiffOn ℝ ∞ (Lfw.Cm k l) D.cdom)
    (hY : FamilyRegular D Y) {n : ℕ} (hn : 1 ≤ n) :
    EqOn (fun x ↦ L.sigma / L.N * AffineCore.Cascade.termU4 L Y n x) (U4 Sc Lfw Y n) D.slab := by
  intro x hx
  have hPsi := Psi_eq h
  have hp : L.p = Sc.p := h.2.2.1
  have hv : (dirA (Mat2.perp Sc.p) : P3).1 = 0 := rfl
  change L.sigma / L.N * AffineCore.Cascade.termU4 L Y n x = U4 Sc Lfw Y n x
  simp only [AffineCore.Cascade.termU4, U4, U4W, U4Z, AffineCore.Cascade.PsiLv,
      AffineCore.Cascade.lvW,
    hPsi, hp]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ ↦ U4_summand_eqOn h hk hcp hCm hY i (n - 1 - i) hx),
    Finset.sum_add_distrib]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ, show m + 1 - 1 - m = 0 by omega]
  have hz0 : zTail Sc Lfw Y 0 = fun _ ↦ 0 := by funext y; simp [zTail]
  rw [hz0, Js_zero_right, mul_zero, add_zero, show m + 1 - 1 = m from rfl]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hi' : i < m := Finset.mem_range.mp hi
  have hzt : zTail Sc Lfw Y (m - i) = Construction.Cascade.calZ Sc Lfw Y (m - i) := by
    funext y; simp [zTail, show m - i ≠ 0 by omega]
  rw [hzt]
  simp only [Js]
  rw [show dperp Sc.p (PsiS Sc Lfw.kinv (Y i).2) x = PsiS Sc Lfw.kinv (dperp Sc.p (Y i).2) x from
      dd_psiS hk ((hY i).2.1) hv hx]

/-- On the slab `σ / N` times the statement's `termU5` equals the builder `U5`. -/
private theorem termU5_eqOn {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns} {Y : ℕ → AffineCore.Cascade.LevelPair} (h : CoeffsAgree D Sc L Lfw)
    (hk : ContDiffOn ℝ ∞ Lfw.kinv D.cdom)
    (hcp : ∀ k, ContDiffOn ℝ ∞ (Lfw.cp k) D.cdom) (hCm : ∀ k l, ContDiffOn ℝ ∞ (Lfw.Cm k l) D.cdom)
    (hY : FamilyRegular D Y) (n : ℕ) :
    EqOn (fun x ↦ L.sigma / L.N * AffineCore.Cascade.termU5 L Y n x) (U5 Sc Lfw Y n) D.slab := by
  intro x hx
  have hPsi := Psi_eq h
  change L.sigma / L.N * AffineCore.Cascade.termU5 L Y n x = U5 Sc Lfw Y n x
  simp only [AffineCore.Cascade.termU5, U5, AffineCore.Cascade.PsiLv, AffineCore.Cascade.lvW, hPsi]
  rw [Finset.mul_sum]
  have hsum : ∀ i ∈ Finset.range (n - 1),
      L.sigma / L.N * brA (PsiS Sc Lfw.kinv (Y i).2) (AffineCore.Cascade.Zq L Y (n - 2 - i)) x
        = brA (PsiS Sc Lfw.kinv (Y i).2) (dd Ltr.s.vec (Y (n - 1 - 1 - i)).2) x
          + brA (PsiS Sc Lfw.kinv (Y i).2) (zTail Sc Lfw Y (n - 2 - i)) x := by
    intro i _
    have hZ := Zq_eqOn h hk hY (n - 2 - i)
    have hds : DifferentiableAt ℝ (dd Ltr.s.vec (Y (n - 2 - i)).2) x :=
      differentiableAt_of_contDiffOn D.isOpen_slab (contDiffOn_dd D.isOpen_slab ((hY _).2.1) _) hx
    have hzt : DifferentiableAt ℝ (zTail Sc Lfw Y (n - 2 - i)) x :=
      differentiableAt_of_contDiffOn D.isOpen_slab (contDiffOn_zTail hk hcp hCm hY _) hx
    rw [← brA_const_mul_right, brA_congr_right (D := D) _ hZ hx, brA_add_right _ hds hzt,
      show n - 1 - 1 - i = n - 2 - i by omega]
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib]
  congr 1
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have h1 : n - 1 = 0 := by omega
    rw [h1]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 from rfl, Finset.sum_range_succ, show m + 2 - 2 - m = 0 by omega,
      show m + 1 - 1 = m from rfl]
    have hz0 : zTail Sc Lfw Y 0 = fun _ ↦ 0 := by funext y; simp [zTail]
    rw [hz0, brA_zero_right, add_zero]
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    have hi' : i < m := Finset.mem_range.mp hi
    have hzt : zTail Sc Lfw Y (m + 2 - 2 - i) = Construction.Cascade.calZ Sc Lfw Y (m - i) := by
      funext y
      simp [zTail, show m - i ≠ 0 by omega]
    rw [hzt]

end U45

section Sources

/-- On the slab the statement's temperature source equals the builder `Stheta`. -/
theorem Stheta_eqOn {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns} {Y : ℕ → AffineCore.Cascade.LevelPair} (h : CoeffsAgree D Sc L Lfw)
    (hk : ContDiffOn ℝ ∞ Lfw.kinv D.cdom)
    (hY : FamilyRegular D Y) (n : ℕ) :
    EqOn (AffineCore.Cascade.Stheta L Y n) (Construction.Cascade.Stheta Sc Lfw Y n) D.slab := by
  intro x hx
  change AffineCore.Cascade.termT1 L Y n x + AffineCore.Cascade.termT2 L Y n x
      + AffineCore.Cascade.termT3 L Y n x = T1 Sc Lfw Y n x + T2 Sc Lfw Y n x + T3 Sc Lfw Y n x
  rw [termT1_eqOn h hk hY n hx, termT2_eq h Y n, termT3_eq h Y n]

/-- On the slab the statement's `Stomega` equals the builder `Stomega`, for `n ≥ 1`. -/
theorem Stomega_eqOn {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns} {Y : ℕ → AffineCore.Cascade.LevelPair} (h : CoeffsAgree D Sc L Lfw)
    (hk : ContDiffOn ℝ ∞ Lfw.kinv D.cdom)
    (hcp : ∀ k, ContDiffOn ℝ ∞ (Lfw.cp k) D.cdom) (hCm : ∀ k l, ContDiffOn ℝ ∞ (Lfw.Cm k l) D.cdom)
    (hY : FamilyRegular D Y) {n : ℕ} (hn : 1 ≤ n) :
    EqOn (AffineCore.Cascade.Stomega L Y n) (Construction.Cascade.Stomega Sc Lfw Y n) D.slab := by
  intro x hx
  change L.sigma / L.N * (AffineCore.Cascade.termU1 L Y n x + AffineCore.Cascade.termU2 L Y n x
      + AffineCore.Cascade.termU3 L Y n x + AffineCore.Cascade.termU4 L Y n x
      + AffineCore.Cascade.termU5 L Y n x)
      = U1 Sc Lfw Y n x + U2 Sc Lfw Y n x + U3 Sc Lfw Y n x + U4 Sc Lfw Y n x + U5 Sc Lfw Y n x
  have e1 := termU1_eqOn h hk hcp hY n hx
  have e4 := termU4_eqOn h hk hcp hCm hY hn hx
  have e5 := termU5_eqOn h hk hcp hCm hY n hx
  simp only at e1 e4 e5
  rw [← e1, ← termU2_eq h n x, ← termU3_eq h Y n x, ← e4, ← e5]
  ring

/-- Both sources agree with the builders on the slab at every level `1 ≤ n ≤ J`, under
`CoeffsAgree`, smooth coefficients and a regular family. -/
private theorem sources_agree {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns} {Y : ℕ → AffineCore.Cascade.LevelPair} (h : CoeffsAgree D Sc L Lfw)
    (hk : ContDiffOn ℝ ∞ Lfw.kinv D.cdom)
    (hcp : ∀ k, ContDiffOn ℝ ∞ (Lfw.cp k) D.cdom) (hCm : ∀ k l, ContDiffOn ℝ ∞ (Lfw.Cm k l) D.cdom)
    (hY : FamilyRegular D Y) (J : ℕ) :
    (∀ n, 1 ≤ n → n ≤ J → ∀ x ∈ D.slab,
        AffineCore.Cascade.Stheta L Y n x = Construction.Cascade.Stheta Sc Lfw Y n x) ∧
    (∀ n, 1 ≤ n → n ≤ J → ∀ x ∈ D.slab,
        AffineCore.Cascade.Stomega L Y n x = Construction.Cascade.Stomega Sc Lfw Y n x) :=
  ⟨fun n _ _ _ hx ↦ Stheta_eqOn h hk hY n hx, fun _ hn _ _ hx ↦ Stomega_eqOn h hk hcp hCm hY hn hx⟩

end Sources

section ForcingReg

/-- The stream function of a vorticity that vanishes up to `tin` vanishes up to `tin`. -/
private theorem psiS_early {Sc : Scales} {kinv : ℝ → ℝ} {tin : ℝ} {W : P3 → ℝ} (hW0 : Early tin W) :
    Early tin (PsiS Sc kinv W) := fun x hx ↦ by simp [PsiS, hW0.sAnti x hx]

/-- Every level of the family vanishes up to the planting time `tin`. -/
@[expose] def Planted (tin : ℝ) (Y : ℕ → AffineCore.Cascade.LevelPair) : Prop :=
  ∀ j, Early tin (Y j).1 ∧ Early tin (Y j).2

/-- The temperature sources of a planted family vanish up to planting. -/
private theorem Stheta_early {Sc : Scales} {Lfw : LayerCoeffFns} {tin : ℝ}
    {Y : ℕ → AffineCore.Cascade.LevelPair} (hP : Planted tin Y) (n : ℕ) :
    Early tin (Construction.Cascade.Stheta Sc Lfw Y n) := by
  intro x hx
  have hΨ := fun j ↦ psiS_early (Sc := Sc) (kinv := Lfw.kinv) (hP j).2
  have hT1 : T1 Sc Lfw Y n x = 0 := by
    simp [T1, (psiS_early (Sc := Sc) (kinv := Lfw.kinv) ((hP (n - 1)).2.dd _)) x hx]
  have hT2 : T2 Sc Lfw Y n x = 0 := by
    simp only [T2]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun i _ ↦ ?_))
    exact (Early.Js (hΨ i) (hP (n - 1 - i)).1 _) x hx
  have hT3 : T3 Sc Lfw Y n x = 0 := by
    simp only [T3]
    exact Finset.sum_eq_zero (fun i _ ↦ (Early.brA (hΨ i) _) x hx)
  simp [Construction.Cascade.Stheta, hT1, hT2, hT3]

/-- The vorticity sources of a planted family vanish up to planting. -/
private theorem Stomega_early {Sc : Scales} {Lfw : LayerCoeffFns} {tin : ℝ}
    {Y : ℕ → AffineCore.Cascade.LevelPair} (hP : Planted tin Y) (n : ℕ) :
    Early tin (Construction.Cascade.Stomega Sc Lfw Y n) := by
  intro x hx
  have hΨ := fun j ↦ psiS_early (Sc := Sc) (kinv := Lfw.kinv) (hP j).2
  have hU1 : U1 Sc Lfw Y n x = 0 := by
    simp only [U1]
    refine (Early.dd (fun y hy ↦ ?_) _) x hx
    simp [((hP (n - 1)).2.dd _) y hy]
  have hU2 : U2 Sc Lfw Y n x = 0 := by
    rcases n with _ | _ | n
    · rfl
    · rfl
    · simp [U2, ((Early.DeltaM Lfw.Cm (hΨ n)).dd _) x hx]
  have hU3 : U3 Sc Lfw Y n x = 0 := by
    simp [U3, ((hP (n - 1)).1.dd _) x hx]
  have hdp : ∀ i, PsiS Sc Lfw.kinv (dperp Sc.p (Y i).2) x = 0 := fun i ↦
    (psiS_early (Sc := Sc) (kinv := Lfw.kinv) ((hP i).2.dd (dirA (Mat2.perp Sc.p)))) x hx
  have hU4 : U4 Sc Lfw Y n x = 0 := by
    have h4W : U4W Sc Lfw Y n x = 0 := by
      simp only [U4W]
      exact Finset.sum_eq_zero (fun i _ ↦ by simp [((hΨ i).dd _) x hx, hdp i])
    have h4Z : U4Z Sc Lfw Y n x = 0 := by
      simp only [U4Z]
      exact Finset.sum_eq_zero (fun i _ ↦ by simp [((hΨ i).dd _) x hx, hdp i])
    simp [U4, h4W, h4Z]
  have hU5 : U5 Sc Lfw Y n x = 0 := by
    simp only [U5]
    rw [Finset.sum_eq_zero (fun i _ ↦ (Early.brA (hΨ i) _) x hx),
      Finset.sum_eq_zero (fun i _ ↦ (Early.brA (hΨ i) _) x hx), add_zero]
  simp [Construction.Cascade.Stomega, hU1, hU2, hU3, hU4, hU5]

/-- All framework coefficients of the layer are smooth on the time domain. -/
structure CoeffFnsSmooth (D : Frame) (Lfw : LayerCoeffFns) : Prop where
  /-- `kinv` is smooth on the time domain. -/
  kinv : ContDiffOn ℝ ∞ Lfw.kinv D.cdom
  /-- The mixed coefficients are smooth on the time domain. -/
  cp : ∀ k, ContDiffOn ℝ ∞ (Lfw.cp k) D.cdom
  /-- The metric coefficients are smooth on the time domain. -/
  Cm : ∀ k l, ContDiffOn ℝ ∞ (Lfw.Cm k l) D.cdom
  /-- The gradient coefficients are smooth on the time domain. -/
  Gt : ∀ k, ContDiffOn ℝ ∞ (Lfw.Gt k) D.cdom
  /-- The buoyancy coefficients are smooth on the time domain. -/
  e1t : ∀ k, ContDiffOn ℝ ∞ (Lfw.e1t k) D.cdom

/-- The Jacobian of two smooth functions is smooth on the slab. -/
private theorem Js_contDiffOn {D : Frame} {p : R2} {Ψ Φ : P3 → ℝ} (hΨ : ContDiffOn ℝ ∞ Ψ D.slab)
    (hΦ : ContDiffOn ℝ ∞ Φ D.slab) : ContDiffOn ℝ ∞ (Js p Ψ Φ) D.slab := by
  unfold Js dperp
  exact ((contDiffOn_dd D.isOpen_slab hΨ _).mul (contDiffOn_dd D.isOpen_slab hΦ _)).sub
    ((contDiffOn_dd D.isOpen_slab hΦ _).mul (contDiffOn_dd D.isOpen_slab hΨ _))

/-- The bracket of two smooth functions is smooth on the slab. -/
private theorem brA_contDiffOn {D : Frame} {Ψ Φ : P3 → ℝ} (hΨ : ContDiffOn ℝ ∞ Ψ D.slab)
    (hΦ : ContDiffOn ℝ ∞ Φ D.slab) : ContDiffOn ℝ ∞ (brA Ψ Φ) D.slab := by
  unfold brA
  exact ((contDiffOn_dd D.isOpen_slab hΨ _).mul (contDiffOn_dd D.isOpen_slab hΦ _)).neg.add
    ((contDiffOn_dd D.isOpen_slab hΨ _).mul (contDiffOn_dd D.isOpen_slab hΦ _))

/-- The builder temperature source of a regular family with smooth coefficients is smooth on the
slab. -/
private theorem Stheta_contDiffOn {D : Frame} {Sc : Scales} {Lfw : LayerCoeffFns}
    {Y : ℕ → AffineCore.Cascade.LevelPair} (hL : CoeffFnsSmooth D Lfw) (hY : FamilyRegular D Y)
    (n : ℕ) : ContDiffOn ℝ ∞ (Construction.Cascade.Stheta Sc Lfw Y n) D.slab := by
  have hV := fun j ↦ (hY j).1
  have hW := fun j ↦ (hY j).2.1
  have hΨ := fun j ↦ psiS_contDiffOn (Sc := Sc) hL.kinv (hW j)
  have hT1 : ContDiffOn ℝ ∞ (T1 Sc Lfw Y n) D.slab := by
    unfold T1
    exact ((contDiffOn_tlift (hL.Gt 0)).mul
      (psiS_contDiffOn hL.kinv (contDiffOn_dd D.isOpen_slab (hW _) _))).neg.add
      ((contDiffOn_tlift (hL.Gt 1)).mul
        (psiS_contDiffOn hL.kinv (contDiffOn_dd D.isOpen_slab (hW _) _)))
  have hT2 : ContDiffOn ℝ ∞ (T2 Sc Lfw Y n) D.slab := by
    unfold T2
    exact contDiffOn_const.mul (ContDiffOn.sum (fun i _ ↦ Js_contDiffOn (hΨ i) (hV _)))
  have hT3 : ContDiffOn ℝ ∞ (T3 Sc Lfw Y n) D.slab := by
    unfold T3
    exact ContDiffOn.sum (fun i _ ↦ brA_contDiffOn (hΨ i) (hV _))
  unfold Construction.Cascade.Stheta
  exact (hT1.add hT2).add hT3

/-- The builder vorticity source of a regular family with smooth coefficients is smooth on the slab.
-/
private theorem Stomega_contDiffOn {D : Frame} {Sc : Scales} {Lfw : LayerCoeffFns}
    {Y : ℕ → AffineCore.Cascade.LevelPair} (hL : CoeffFnsSmooth D Lfw) (hY : FamilyRegular D Y)
    (n : ℕ) : ContDiffOn ℝ ∞ (Construction.Cascade.Stomega Sc Lfw Y n) D.slab := by
  have hV := fun j ↦ (hY j).1
  have hW := fun j ↦ (hY j).2.1
  have hΨ := fun j ↦ psiS_contDiffOn (Sc := Sc) hL.kinv (hW j)
  have hcZ := fun q ↦ contDiffOn_calZ_lf (Sc := Sc) hL.kinv hL.cp hL.Cm hY q
  have hdd := fun {φ : P3 → ℝ} (h : ContDiffOn ℝ ∞ φ D.slab) (v : P3) ↦
      contDiffOn_dd D.isOpen_slab h v
  have hU1 : ContDiffOn ℝ ∞ (U1 Sc Lfw Y n) D.slab := by
    unfold U1
    exact hdd (contDiffOn_const.mul ((contDiffOn_tlift hL.kinv).mul
      (((contDiffOn_tlift (hL.cp 0)).mul (hdd (hW _) _)).add
        ((contDiffOn_tlift (hL.cp 1)).mul (hdd (hW _) _))))) _
  have hU2 : ContDiffOn ℝ ∞ (U2 Sc Lfw Y n) D.slab := by
    rcases n with _ | _ | n
    · exact contDiffOn_const
    · exact contDiffOn_const
    · unfold U2
      exact contDiffOn_const.mul (hdd (GradedSumCalculus.contDiffOn_DeltaM hL.Cm (hΨ n)) _)
  have hU3 : ContDiffOn ℝ ∞ (U3 Sc Lfw Y n) D.slab := by
    unfold U3
    exact contDiffOn_const.mul (((contDiffOn_tlift (hL.e1t 0)).mul (hdd (hV _) _)).add
      ((contDiffOn_tlift (hL.e1t 1)).mul (hdd (hV _) _)))
  have hU4 : ContDiffOn ℝ ∞ (U4 Sc Lfw Y n) D.slab := by
    have h4W : ContDiffOn ℝ ∞ (U4W Sc Lfw Y n) D.slab := by
      unfold U4W
      exact ContDiffOn.sum (fun i _ ↦ contDiffOn_const.mul
        (((hdd (hΨ i) _).mul (hdd (hdd (hW _) _) _)).sub
          ((hdd (hdd (hW _) _) _).mul (psiS_contDiffOn hL.kinv (hdd (hW i) _)))))
    have h4Z : ContDiffOn ℝ ∞ (U4Z Sc Lfw Y n) D.slab := by
      unfold U4Z
      exact ContDiffOn.sum (fun i _ ↦ contDiffOn_const.mul
        (((hdd (hΨ i) _).mul (hdd (hcZ _) _)).sub
          ((hdd (hcZ _) _).mul (psiS_contDiffOn hL.kinv (hdd (hW i) _)))))
    unfold U4
    exact h4W.add h4Z
  have hU5 : ContDiffOn ℝ ∞ (U5 Sc Lfw Y n) D.slab := by
    unfold U5
    exact (ContDiffOn.sum (fun i _ ↦ brA_contDiffOn (hΨ i) (hdd (hW _) _))).add
      (ContDiffOn.sum (fun i _ ↦ brA_contDiffOn (hΨ i) (hcZ _)))
  unfold Construction.Cascade.Stomega
  exact (((hU1.add hU2).add hU3).add hU4).add hU5

/-- The forcing of level `n`, the zero mean parts of the temperature source and of the `s`
antiderivative of the vorticity source with a minus sign, is a regular `Forcing`, for a regular
planted family with smooth coefficients. -/
private theorem forcing_regular {D : Frame} {Sc : Scales} {Lfw : LayerCoeffFns}
    {Y : ℕ → AffineCore.Cascade.LevelPair} (hL : CoeffFnsSmooth D Lfw) (hY : FamilyRegular D Y)
    (hP : Planted D.tin Y) (n : ℕ) :
    Forcing D (pairOf (fun x ↦ -(Pne (Construction.Cascade.Stheta Sc Lfw Y n) x))
      (fun x ↦ -(sAnti (Pne (Construction.Cascade.Stomega Sc Lfw Y n)) x))) := by
  have hθ := Stheta_contDiffOn (Sc := Sc) hL hY n
  have hω := Stomega_contDiffOn (Sc := Sc) hL hY n
  have hPθ : ContDiffOn ℝ ∞ (Pne (Construction.Cascade.Stheta Sc Lfw Y n)) D.slab :=
    hθ.sub (contDiffOn_smean D.isOpen_slab D.sCyl_slab hθ)
  have hPω : ContDiffOn ℝ ∞ (Pne (Construction.Cascade.Stomega Sc Lfw Y n)) D.slab :=
    hω.sub (contDiffOn_smean D.isOpen_slab D.sCyl_slab hω)
  refine ⟨?_, fun x hx ↦ ?_⟩
  · unfold pairOf
    exact (hPθ.neg.smul contDiffOn_const).add
      ((contDiffOn_sAnti D.isOpen_slab D.sCyl_slab hPω).neg.smul contDiffOn_const)
  · have e1 := (Stheta_early (Sc := Sc) (Lfw := Lfw) hP n).Pne x hx
    have e2 := ((Stomega_early (Sc := Sc) (Lfw := Lfw) hP n).Pne).sAnti x hx
    simp [pairOf, e1, e2]

/-- Smooth statement coefficients give smooth framework coefficients under `CoeffsAgree`. -/
private theorem CoeffFnsSmooth.of_regular {D : Frame} {Sc : Scales}
    {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns} (h : CoeffsAgree D Sc L Lfw) (hR : CoeffsRegular D L) :
    CoeffFnsSmooth D Lfw := by
  obtain ⟨-, -, -, hk, hcp, hCm, hG, he, -⟩ := h
  obtain ⟨h1, -, h3⟩ := hR
  refine ⟨?_, fun k ↦ ?_, fun k l ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [← hk]; exact h1
  · rw [← hcp]; exact (h3 k).1
  · rw [← hCm]; exact (h3 k).2.2.2 l
  · rw [← hG]; exact (h3 k).2.1
  · rw [← he]; exact (h3 k).2.2.1

/-- `sources_agree` with the smoothness of the coefficients taken from `CoeffsRegular`. -/
theorem sources_agree' {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns} {Y : ℕ → AffineCore.Cascade.LevelPair} (h : CoeffsAgree D Sc L Lfw)
    (hR : CoeffsRegular D L) (hY : FamilyRegular D Y) (J : ℕ) :
    (∀ n, 1 ≤ n → n ≤ J → ∀ x ∈ D.slab,
        AffineCore.Cascade.Stheta L Y n x = Construction.Cascade.Stheta Sc Lfw Y n x) ∧
    (∀ n, 1 ≤ n → n ≤ J → ∀ x ∈ D.slab,
        AffineCore.Cascade.Stomega L Y n x = Construction.Cascade.Stomega Sc Lfw Y n x) :=
  have hL := CoeffFnsSmooth.of_regular h hR
  sources_agree h hL.kinv hL.cp hL.Cm hY J

/-- `forcing_regular` with the smoothness of the coefficients taken from `CoeffsRegular`. -/
theorem forcing_regular' {D : Frame} {Sc : Scales} {L : AffineCore.Cascade.LayerCoeffs}
    {Lfw : LayerCoeffFns} {Y : ℕ → AffineCore.Cascade.LevelPair} (h : CoeffsAgree D Sc L Lfw)
    (hR : CoeffsRegular D L) (hY : FamilyRegular D Y) (hP : Planted D.tin Y) (n : ℕ) :
    Forcing D (pairOf (fun x ↦ -(Pne (Construction.Cascade.Stheta Sc Lfw Y n) x))
      (fun x ↦ -(sAnti (Pne (Construction.Cascade.Stomega Sc Lfw Y n)) x))) :=
  forcing_regular (CoeffFnsSmooth.of_regular h hR) hY hP n

end ForcingReg

end AffineCore.Construction.Cascade.LevelSourcesAux
