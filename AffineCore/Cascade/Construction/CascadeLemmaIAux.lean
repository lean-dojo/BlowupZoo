/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Planar.SlabCalculus
import PDE.FDeriv.PartialDeriv.Support

public import AffineCore.Cascade.Framework.Sums
public import AffineCore.Cascade.Framework.LevelsParity
import AffineCore.Cascade.Framework.ForceBound
import AffineCore.Cascade.Construction.CascadeLemmaIMeansAux
import AffineCore.Cascade.Construction.LeafT1Aux

/-!
# The summed layer in space, for part (i) of the cascade lemma

The layer of stage `m` is the sum of its levels up to `J`, lifted to space:
`thetaTot = natural (Vsum)` for the temperature and `psiTot = natural (PsiSum)` for the stream
function. The level invariants give the facts that part (i) of the cascade lemma (Lemma 5.3) asks
for: the sums lie in the class `YMem`, the lifts are smooth on `t < T*`, vanish before planting and
outside the tube, the temperature is odd and the stream function and vorticity even in `x`, and the
vorticity `Δ psiTot` is integrable with integral zero.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.CascadeLemmaIAux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The sum of the level temperatures up to `J`. -/
@[expose] def Vsum (F : ℕ → Pair) (J : ℕ) : P3 → ℝ := LevelData.sumV F 0 (J + 1)

/-- The sum of the level stream functions up to `J`. -/
@[expose] def PsiSum (C : LevelData) (kinv : ℝ → ℝ) (F : ℕ → Pair) (J : ℕ) : P3 → ℝ :=
  fun x ↦ ∑ n ∈ Finset.Ico 0 (J + 1), C.Psi kinv (F n).2 x

/-- The layer temperature in space, the lift of `Vsum`. -/
@[expose] def thetaTot (F : ℕ → Pair) (N : ℝ) (zeta : ℝ → R2) (Minv : ℝ → (R2 →L[ℝ] R2)) (J : ℕ) :
    ℝ × R2 → ℝ :=
  natural N zeta Minv (Vsum F J)

/-- The layer stream function in space, the lift of `PsiSum`. -/
@[expose] def psiTot (C : LevelData) (kinv : ℝ → ℝ) (F : ℕ → Pair) (N : ℝ) (zeta : ℝ → R2)
    (Minv : ℝ → (R2 →L[ℝ] R2)) (J : ℕ) : ℝ × R2 → ℝ :=
  natural N zeta Minv (PsiSum C kinv F J)

/-- A sum of level temperatures from `a` to `b` lies in `YMem` with the summed amplitudes
`ampV n r`, given the level invariants below `b`. -/
private theorem sumV_mem_cli (C : LevelData) {F : ℕ → Pair} {a b r : ℕ}
    (hOK : ∀ n, n < b → C.LevelOK F n) (hr : r + 2 * b + 1 ≤ C.rstar + 2) :
    YMem C.D C.S.wt (∑ n ∈ Finset.Ico a b, C.ampV n r) r (LevelData.sumV F a b) := by
  unfold LevelData.sumV
  refine YMem.sum (Finset.Ico a b) (fun n ↦ C.ampV n r) (fun n ↦ (F n).1)
    (fun t ht ↦ C.D.wt_nonneg ht) (fun n _ ↦ C.ampV_nonneg n r) (fun n hn ↦ ?_)
  have hn := (Finset.mem_Ico.1 hn).2
  exact ((hOK n hn).memV r (by omega)).toYMem

/-- The summed temperature up to `J` lies in `YMem` at order `r` when `r + 2J + 1 ≤ rstar`. -/
private theorem Vsum_mem (C : LevelData) {F : ℕ → Pair} {J r : ℕ} (hOK : ∀ n, n ≤ J → C.LevelOK F n)
    (hJ : r + 2 * J + 1 ≤ C.rstar) :
    YMem C.D C.S.wt (∑ n ∈ Finset.Ico 0 (J + 1), C.ampV n r) r (Vsum F J) :=
  sumV_mem_cli C (fun n hn ↦ hOK n (by omega)) (by omega)

/-- The summed stream function up to `J` lies in `YMem` at order `r`, with the stream function
amplitudes, when `kinv` lies in the time class. -/
private theorem PsiSum_mem (C : LevelData) {F : ℕ → Pair} {J : ℕ} (hOK : ∀ n, n ≤ J → C.LevelOK F n)
    {kinv : ℝ → ℝ} {kap : ℝ} {r : ℕ} (hk : TMem C.D (fun _ ↦ 1) kap r kinv) (hkap : 0 ≤ kap)
    (hJ : r + 2 * J + 1 ≤ C.rstar) :
    YMem C.D C.S.wt (∑ n ∈ Finset.Ico 0 (J + 1),
      π / 2 * 2 ^ r * kap * C.ampV n r / (C.S.N * C.S.sigma))
      r (PsiSum C kinv F J) := by
  have hN := C.S.N_pos
  have hσ := C.S.sigma_pos
  refine YMem.sum (Finset.Ico 0 (J + 1)) (fun n ↦
      π / 2 * 2 ^ r * kap * C.ampV n r / (C.S.N * C.S.sigma))
    (fun n ↦ C.Psi kinv (F n).2) (fun t ht ↦ C.D.wt_nonneg ht) (fun n _ ↦ ?_) (fun n hn ↦ ?_)
  · have := C.ampV_nonneg n r
    positivity
  · have hn := (Finset.mem_Ico.1 hn).2
    exact (C.psi_mem hk hkap ((hOK n (by omega)).memW r (by omega))).toYMem

/-- The layer temperature is smooth on `t < T*` for smooth `ζ` and `Minv`. -/
theorem thetaTot_smooth (C : LevelData) {F : ℕ → Pair} {J : ℕ} (hOK : ∀ n, n ≤ J → C.LevelOK F n)
    (hJ : 2 * J + 1 ≤ C.rstar) {N : ℝ} {zeta : ℝ → R2} {Minv : ℝ → (R2 →L[ℝ] R2)}
    (hz : ContDiffOn ℝ ∞ zeta C.D.cdom) (hM : ContDiffOn ℝ ∞ Minv C.D.cdom) :
    ContDiffOn ℝ ∞ (thetaTot F N zeta Minv J) (Iio C.S.Tstar ×ˢ (univ : Set R2)) :=
  natural_contDiffOn_Iio hz hM (Vsum_mem C hOK (r := 0) (by omega)).smooth
    (Vsum_mem C hOK (r := 0) (by omega)).vanish

/-- The layer stream function is smooth on `t < T*` for smooth `ζ` and `Minv`. -/
theorem psiTot_smooth (C : LevelData) {F : ℕ → Pair} {J : ℕ} (hOK : ∀ n, n ≤ J → C.LevelOK F n)
    {kinv : ℝ → ℝ} {kap : ℝ} (hk : TMem C.D (fun _ ↦ 1) kap 0 kinv) (hkap : 0 ≤ kap)
    (hJ : 2 * J + 1 ≤ C.rstar) {N : ℝ} {zeta : ℝ → R2} {Minv : ℝ → (R2 →L[ℝ] R2)}
    (hz : ContDiffOn ℝ ∞ zeta C.D.cdom) (hM : ContDiffOn ℝ ∞ Minv C.D.cdom) :
    ContDiffOn ℝ ∞ (psiTot C kinv F N zeta Minv J) (Iio C.S.Tstar ×ˢ (univ : Set R2)) :=
  natural_contDiffOn_Iio hz hM (PsiSum_mem C hOK hk hkap (by omega)).smooth
    (PsiSum_mem C hOK hk hkap (by omega)).vanish

/-- The layer temperature vanishes up to the planting time. -/
theorem thetaTot_vanish (C : LevelData) {F : ℕ → Pair} {J : ℕ} (hOK : ∀ n, n ≤ J → C.LevelOK F n)
    (hJ : 2 * J + 1 ≤ C.rstar) (N : ℝ) (zeta : ℝ → R2) (Minv : ℝ → (R2 →L[ℝ] R2)) :
    ∀ t : ℝ, t ≤ C.S.tin → ∀ x : R2, thetaTot F N zeta Minv J (t, x) = 0 :=
  fun _ ht _ ↦ (Vsum_mem C hOK (r := 0) (by omega)).vanish _ ht

/-- The layer stream function vanishes up to the planting time. -/
theorem psiTot_vanish (C : LevelData) {F : ℕ → Pair} {J : ℕ} (hOK : ∀ n, n ≤ J → C.LevelOK F n)
    {kinv : ℝ → ℝ} {kap : ℝ} (hk : TMem C.D (fun _ ↦ 1) kap 0 kinv) (hkap : 0 ≤ kap)
    (hJ : 2 * J + 1 ≤ C.rstar) (N : ℝ) (zeta : ℝ → R2) (Minv : ℝ → (R2 →L[ℝ] R2)) :
    ∀ t : ℝ, t ≤ C.S.tin → ∀ x : R2, psiTot C kinv F N zeta Minv J (t, x) = 0 :=
  fun _ ht _ ↦ (PsiSum_mem C hOK hk hkap (by omega)).vanish _ ht

/-- The layer temperature vanishes where `|Minv x| > ℓ`, outside the tube. -/
theorem thetaTot_support (C : LevelData) {F : ℕ → Pair} {J : ℕ} (hOK : ∀ n, n ≤ J → C.LevelOK F n)
    (hJ : 2 * J + 1 ≤ C.rstar) (N : ℝ) (zeta : ℝ → R2) (Minv : ℝ → (R2 →L[ℝ] R2)) :
    ∀ (t : ℝ) (x : R2), C.S.ell < ‖Minv t x‖ → thetaTot F N zeta Minv J (t, x) = 0 :=
  fun _ _ hx ↦ (Vsum_mem C hOK (r := 0) (by omega)).suppA _ hx

/-- The layer stream function vanishes where `|Minv x| > ℓ`, outside the tube. -/
theorem psiTot_support (C : LevelData) {F : ℕ → Pair} {J : ℕ} (hOK : ∀ n, n ≤ J → C.LevelOK F n)
    {kinv : ℝ → ℝ} {kap : ℝ} (hk : TMem C.D (fun _ ↦ 1) kap 0 kinv) (hkap : 0 ≤ kap)
    (hJ : 2 * J + 1 ≤ C.rstar) (N : ℝ) (zeta : ℝ → R2) (Minv : ℝ → (R2 →L[ℝ] R2)) :
    ∀ (t : ℝ) (x : R2), C.S.ell < ‖Minv t x‖ → psiTot C kinv F N zeta Minv J (t, x) = 0 :=
  fun _ _ hx ↦ (PsiSum_mem C hOK hk hkap (by omega)).suppA _ hx

/-- The layer temperature is odd in `x`, given the level parities. -/
theorem thetaTot_odd {F : ℕ → Pair} {J : ℕ} (hP : ∀ n, n ≤ J → LevelData.ParityOK F n)
    (N : ℝ) (zeta : ℝ → R2) (Minv : ℝ → (R2 →L[ℝ] R2)) :
    ∀ (t : ℝ) (x : R2), thetaTot F N zeta Minv J (t, -x) = -thetaTot F N zeta Minv J (t, x) := by
  intro t x
  change (∑ n ∈ Finset.Ico 0 (J + 1), (F n).1 (t, N * inner ℝ (zeta t) (-x), Minv t (-x)))
    = -(∑ n ∈ Finset.Ico 0 (J + 1), (F n).1 (t, N * inner ℝ (zeta t) x, Minv t x))
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun n hn ↦ ?_)
  have hn := (Finset.mem_Ico.1 hn).2
  exact LevelData.natural_level_odd (hP n (by omega)) N zeta Minv t x

/-- The layer stream function is even in `x`, given the level parities. -/
theorem psiTot_even (C : LevelData) {F : ℕ → Pair} {J : ℕ}
    (hP : ∀ n, n ≤ J → LevelData.ParityOK F n)
    (kinv : ℝ → ℝ) (N : ℝ) (zeta : ℝ → R2) (Minv : ℝ → (R2 →L[ℝ] R2)) :
    ∀ (t : ℝ) (x : R2), psiTot C kinv F N zeta Minv J (t, -x) =
      psiTot C kinv F N zeta Minv J (t, x) := by
  intro t x
  change (∑ n ∈ Finset.Ico 0 (J + 1),
      C.Psi kinv (F n).2 (t, N * inner ℝ (zeta t) (-x), Minv t (-x)))
    = ∑ n ∈ Finset.Ico 0 (J + 1), C.Psi kinv (F n).2 (t, N * inner ℝ (zeta t) x, Minv t x)
  refine Finset.sum_congr rfl (fun n hn ↦ ?_)
  have hn := (Finset.mem_Ico.1 hn).2
  have hs := LeafT1Aux.psiS_T1 C kinv (hP n (by omega)).sW (hP n (by omega)).pW
  have ha := LeafT1Aux.psiA_T1 C kinv (hP n (by omega)).aW
  have key := LevelData.natural_neg hs ha N zeta Minv t x
  have hsgn : -(-Cascade.epsSign n) * Cascade.epsSign n = 1 := by
    rw [neg_neg]
    rcases lsign_cases n with h | h <;> rw [h] <;> norm_num
  rw [hsgn, one_mul] at key
  exact key

/-- The layer vorticity `Δ psiTot` is even in `x`. -/
theorem omegaTot_even_laplacian (C : LevelData) {F : ℕ → Pair} {J : ℕ}
    (hOK : ∀ n, n ≤ J → C.LevelOK F n) (hP : ∀ n, n ≤ J → LevelData.ParityOK F n)
    {kinv : ℝ → ℝ} {kap : ℝ} (hk : TMem C.D (fun _ ↦ 1) kap 0 kinv) (hkap : 0 ≤ kap)
    (hJ : 2 * J + 1 ≤ C.rstar) {N : ℝ} {zeta : ℝ → R2} {Minv : ℝ → (R2 →L[ℝ] R2)}
    (hz : ContDiffOn ℝ ∞ zeta C.D.cdom) (hM : ContDiffOn ℝ ∞ Minv C.D.cdom) {t : ℝ}
    (ht : t < C.S.Tstar)
    (x : R2) :
    Laplacian.laplacian (fun y ↦ psiTot C kinv F N zeta Minv J (t, y)) (-x)
      = Laplacian.laplacian (fun y ↦ psiTot C kinv F N zeta Minv J (t, y)) x :=
  CascadeLemmaIMeansAux.laplacian_slice_even (psiTot_smooth C hOK hk hkap hJ hz hM)
    (psiTot_even C hP kinv N zeta Minv) ht x

/-- At each time before `T*`, the layer stream function has compact support in `x`. -/
private theorem psiTot_slice_compact (C : LevelData) {F : ℕ → Pair} {J : ℕ}
    (hOK : ∀ n, n ≤ J → C.LevelOK F n) {kinv : ℝ → ℝ} {kap : ℝ}
    (hk : TMem C.D (fun _ ↦ 1) kap 0 kinv)
    (hkap : 0 ≤ kap) (hJ : 2 * J + 1 ≤ C.rstar) (N : ℝ) (zeta : ℝ → R2) (Minv : ℝ → (R2 →L[ℝ] R2))
    (M : ℝ → (R2 →L[ℝ] R2)) (hMM : ∀ t ∈ C.D.I, ∀ a, M t (Minv t a) = a) {t : ℝ}
    (ht : t < C.S.Tstar) :
    HasCompactSupport (fun y ↦ psiTot C kinv F N zeta Minv J (t, y)) := by
  rcases le_or_gt t C.S.tin with h | h
  · exact AffineCore.Planar.Slab.hasCompactSupport_of_vanish (R := 0)
      (fun y _ ↦ psiTot_vanish C hOK hk hkap hJ N zeta Minv t h y)
  · exact CascadeLemmaIMeansAux.hasCompactSupport_of_vanish_tube (Minv t) (M t) (hMM t ⟨h.le, ht⟩)
      (fun x hx ↦ psiTot_support C hOK hk hkap hJ N zeta Minv t x hx)

/-- The layer vorticity has integral zero at each time before `T*`, being the Laplacian of a
compactly supported smooth function. -/
theorem integral_omegaTot_laplacian_eq_zero (C : LevelData) {F : ℕ → Pair} {J : ℕ}
    (hOK : ∀ n, n ≤ J → C.LevelOK F n) {kinv : ℝ → ℝ} {kap : ℝ}
    (hk : TMem C.D (fun _ ↦ 1) kap 0 kinv)
    (hkap : 0 ≤ kap) (hJ : 2 * J + 1 ≤ C.rstar) {N : ℝ} {zeta : ℝ → R2} {Minv : ℝ → (R2 →L[ℝ] R2)}
    (hz : ContDiffOn ℝ ∞ zeta C.D.cdom) (hM : ContDiffOn ℝ ∞ Minv C.D.cdom)
    (M : ℝ → (R2 →L[ℝ] R2)) (hMM : ∀ t ∈ C.D.I, ∀ a, M t (Minv t a) = a) {t : ℝ}
    (ht : t < C.S.Tstar) :
    ∫ x, Laplacian.laplacian (fun y ↦ psiTot C kinv F N zeta Minv J (t, y)) x = 0 :=
  AffineCore.Planar.Slab.integral_laplacian_eq_zero
    (CascadeLemmaIMeansAux.contDiff_slice (psiTot_smooth C hOK hk hkap hJ hz hM) ht)
    (WithTop.coe_le_coe.mpr le_top) (psiTot_slice_compact C hOK hk hkap hJ N zeta Minv M hMM ht)

/-- The Laplacian of a smooth compactly supported function is integrable. -/
private theorem integrable_laplacian_cli {ψ : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    MeasureTheory.Integrable (fun x ↦ Laplacian.laplacian ψ x) := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hfun : (fun x ↦ Laplacian.laplacian ψ x)
      = fun x ↦ BoussinesqBlowup.pd 0 (BoussinesqBlowup.pd 0 ψ) x +
        BoussinesqBlowup.pd 1 (BoussinesqBlowup.pd 1 ψ) x :=
    funext fun x ↦ AffineCore.Planar.Slab.laplacian_eq_pd_pd hψ h2 x
  have h11 : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by rw [one_add_one_eq_two]; exact h2
  have hs : ∀ j, ContDiff ℝ 1 (BoussinesqBlowup.pd j ψ) :=
    fun j ↦ AffineCore.Planar.Slab.pd_contDiff_of_le hψ h11 j
  have hcs : ∀ j, HasCompactSupport (BoussinesqBlowup.pd j ψ) :=
    fun j ↦ HasCompactSupport.partialDeriv hc j
  have hint : ∀ j, MeasureTheory.Integrable (fun x ↦
      BoussinesqBlowup.pd j (BoussinesqBlowup.pd j ψ) x) :=
    fun j ↦
      (AffineCore.Planar.Slab.pd_continuous (hs j) one_ne_zero j).integrable_of_hasCompactSupport
      (HasCompactSupport.partialDeriv (hcs j) j)
  rw [hfun]
  exact (hint 0).add (hint 1)

/-- The layer vorticity is integrable at each time before `T*`. -/
theorem integrable_omegaTot_laplacian (C : LevelData) {F : ℕ → Pair} {J : ℕ}
    (hOK : ∀ n, n ≤ J → C.LevelOK F n) {kinv : ℝ → ℝ} {kap : ℝ}
    (hk : TMem C.D (fun _ ↦ 1) kap 0 kinv)
    (hkap : 0 ≤ kap) (hJ : 2 * J + 1 ≤ C.rstar) {N : ℝ} {zeta : ℝ → R2} {Minv : ℝ → (R2 →L[ℝ] R2)}
    (hz : ContDiffOn ℝ ∞ zeta C.D.cdom) (hM : ContDiffOn ℝ ∞ Minv C.D.cdom)
    (M : ℝ → (R2 →L[ℝ] R2)) (hMM : ∀ t ∈ C.D.I, ∀ a, M t (Minv t a) = a) {t : ℝ}
    (ht : t < C.S.Tstar) :
    MeasureTheory.Integrable (fun x ↦
      Laplacian.laplacian (fun y ↦ psiTot C kinv F N zeta Minv J (t, y)) x) :=
  integrable_laplacian_cli
    (CascadeLemmaIMeansAux.contDiff_slice (psiTot_smooth C hOK hk hkap hJ hz hM) ht)
    (psiTot_slice_compact C hOK hk hkap hJ N zeta Minv M hMM ht)

/-- The lift of a function that vanishes before planting only depends on `ζ` and `Minv` on the
window. -/
private theorem natural_congr_cli {D : Frame} (N : ℝ) {zeta zeta' : ℝ → R2}
    {Minv Minv' : ℝ → (R2 →L[ℝ] R2)} {Φ : P3 → ℝ} (hΦ : ∀ x : P3, x.1 ≤ D.tin → Φ x = 0)
    (hz : ∀ t ∈ D.I, zeta t = zeta' t) (hM : ∀ t ∈ D.I, Minv t = Minv' t) :
    ∀ z : ℝ × R2, z.1 < D.Tstar → natural N zeta Minv Φ z = natural N zeta' Minv' Φ z := by
  intro z hzT
  rcases le_or_gt z.1 D.tin with h | h
  · change Φ (z.1, N * inner ℝ (zeta z.1) z.2, Minv z.1 z.2) =
        Φ (z.1, N * inner ℝ (zeta' z.1) z.2, Minv' z.1 z.2)
    rw [hΦ _ h, hΦ _ h]
  · have hI : z.1 ∈ D.I := ⟨h.le, hzT⟩
    change Φ (z.1, N * inner ℝ (zeta z.1) z.2, Minv z.1 z.2) =
        Φ (z.1, N * inner ℝ (zeta' z.1) z.2, Minv' z.1 z.2)
    rw [hz _ hI, hM _ hI]

/-- The layer temperature only depends on `ζ` and `Minv` on the window. -/
theorem thetaTot_congr_cli (C : LevelData) {F : ℕ → Pair} {J : ℕ} (hOK : ∀ n, n ≤ J → C.LevelOK F n)
    (hJ : 2 * J + 1 ≤ C.rstar) (N : ℝ) {zeta zeta' : ℝ → R2} {Minv Minv' : ℝ → (R2 →L[ℝ] R2)}
    (hz : ∀ t ∈ C.D.I, zeta t = zeta' t) (hM : ∀ t ∈ C.D.I, Minv t = Minv' t) :
    ∀ z : ℝ × R2, z.1 < C.S.Tstar → thetaTot F N zeta Minv J z = thetaTot F N zeta' Minv' J z :=
  natural_congr_cli N (Vsum_mem C hOK (r := 0) (by omega)).vanish hz hM

/-- The layer stream function only depends on `ζ` and `Minv` on the window. -/
theorem psiTot_congr_cli (C : LevelData) {F : ℕ → Pair} {J : ℕ} (hOK : ∀ n, n ≤ J → C.LevelOK F n)
    {kinv : ℝ → ℝ} {kap : ℝ} (hk : TMem C.D (fun _ ↦ 1) kap 0 kinv) (hkap : 0 ≤ kap)
    (hJ : 2 * J + 1 ≤ C.rstar) (N : ℝ) {zeta zeta' : ℝ → R2} {Minv Minv' : ℝ → (R2 →L[ℝ] R2)}
    (hz : ∀ t ∈ C.D.I, zeta t = zeta' t) (hM : ∀ t ∈ C.D.I, Minv t = Minv' t) :
    ∀ z : ℝ × R2, z.1 < C.S.Tstar →
      psiTot C kinv F N zeta Minv J z = psiTot C kinv F N zeta' Minv' J z :=
  natural_congr_cli N (PsiSum_mem C hOK hk hkap (by omega)).vanish hz hM

end AffineCore.Construction.Cascade.CascadeLemmaIAux
