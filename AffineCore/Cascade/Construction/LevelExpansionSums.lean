/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Levels
import AffineCore.Cascade.Framework.Operators
import AffineCore.Cascade.Construction.GradedSumCalculus

/-!
# The graded expansion of Lemma 5.5

The residuals `Planar.Etheta` and `Planar.Eomega` of a layer, in natural coordinates, are expanded
for the sums `V = ∑_(n ≤ J) V_n` and `Ψ = ∑_(n ≤ J) Ψ_n` of the levels. Each nonlinear and transport
term is a double sum over levels, and regrouped by grade it becomes the sum over `n ≤ 2J + 4` of the
sources `Stheta n` and `Somega n` (`sum_Stheta`, `sum_Somega`). With the principal equations of the
levels the sum collapses to the ramp term, the means of the sources up to `J` and the sources above
`J` (`gradedTheta_collapse`, `gradedOmega_collapse`), which is the residual formula of Lemma 5.5
(`Etheta_graded`, `Eomega_graded`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.LevelExpansionSums

open AffineCore.Cascade
open AffineCore.CascadeClasses
open AffineCore.Construction.Cascade.GradedSumCalculus

/-- The slow derivative `dA k` of `TwoScale` is `dd` along the letter `a k`. -/
theorem dA_eq (k : Fin 2) (Φ : P3 → ℝ) : TwoScale.dA k Φ = dd (Ltr.a k).vec Φ := by rfl

/-- A sum over `i ≤ A` of terms that vanish for `i > A` can be extended to `i ≤ K`. -/
private theorem sum_range_extend {M : Type*} [AddCommMonoid M] {A K : ℕ} (hAK : A ≤ K) (h : ℕ → M)
    (h0 : ∀ i, A < i → h i = 0) :
    ∑ i ∈ Finset.range (A + 1), h i = ∑ i ∈ Finset.range (K + 1), h i := by
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) (fun i hi hi' ↦ ?_)
  simp only [Finset.mem_range, not_lt] at hi hi'
  exact h0 i (by omega)

/-- A rectangular double sum over `i ≤ A`, `j ≤ B` of terms vanishing outside the rectangle equals
the sum over grades `g ≤ K` of the antidiagonal sums `∑_(i ≤ g) f i (g - i)`, when `A + B ≤ K`. -/
private theorem sum_rect_eq_sum_antidiag {M : Type*} [AddCommMonoid M] {A B K : ℕ} (hK : A + B ≤ K)
    (f : ℕ → ℕ → M) (hA : ∀ i j, A < i → f i j = 0) (hB : ∀ i j, B < j → f i j = 0) :
    ∑ i ∈ Finset.range (A + 1), ∑ j ∈ Finset.range (B + 1), f i j
      = ∑ g ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (g + 1), f i (g - i) := by
  have h1 : ∑ i ∈ Finset.range (A + 1), ∑ j ∈ Finset.range (B + 1), f i j
      = ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), f i j := by
    rw [sum_range_extend (show A ≤ K by omega) _
      (fun i hi ↦ Finset.sum_eq_zero (fun j _ ↦ hA i j hi))]
    exact Finset.sum_congr rfl
      (fun i _ ↦ sum_range_extend (show B ≤ K by omega) _ (fun j hj ↦ hB i j hj))
  rw [h1, sum_square_eq_sum_grade K f, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (K + 1)) (show K + 1 ≤ 2 * K + 1 by omega),
    ← Finset.range_eq_Ico]
  have h2 : ∑ g ∈ Finset.Ico (K + 1) (2 * K + 1), ∑ q ∈ gradePairs K g, f q.1 q.2 = 0 := by
    refine Finset.sum_eq_zero (fun g hg ↦ Finset.sum_eq_zero (fun q hq ↦ ?_))
    rw [Finset.mem_Ico] at hg
    rw [mem_gradePairs] at hq
    by_cases hi : A < q.1
    · exact hA _ _ hi
    · exact hB _ _ (by omega)
  rw [h2, add_zero]
  refine Finset.sum_congr rfl (fun g hg ↦ ?_)
  exact sum_gradePairs_of_le (by simpa [Nat.lt_succ_iff] using hg) f

/-- Reindexing `∑_(1 ≤ n ≤ K)` as `∑_(i < K)` of `h (i + 1)`. -/
private theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (K : ℕ) (h : ℕ → M) :
    ∑ n ∈ Finset.Icc 1 K, h n = ∑ i ∈ Finset.range K, h (i + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' h 0 K 1, zero_add, Finset.Ico_add_one_right_eq_Icc]

/-- Splitting off the first term of `∑_(i ≤ K) h (i + 1)`. -/
private theorem sum_range_succ_shift {M : Type*} [AddCommMonoid M] (K : ℕ) (h : ℕ → M) :
    ∑ i ∈ Finset.range (K + 1), h (i + 1) = h 1 + ∑ i ∈ Finset.range K, h (i + 2) := by
  rw [Finset.sum_range_succ' (fun i ↦ h (i + 1)), add_comm]

/-- The derivative of the zero function is zero. -/
private theorem dd_zeroFun (v : P3) : dd v (fun _ : P3 ↦ (0 : ℝ)) = fun _ ↦ 0 :=
  funext (fun x ↦ dd_const (0 : ℝ) v x)

/-- The derivative along `p⊥` of the zero function is zero. -/
private theorem dperp_zeroFun (p : R2) : dperp p (fun _ : P3 ↦ (0 : ℝ)) = fun _ ↦ 0 :=
  dd_zeroFun _

/-- The Jacobian with zero on the left vanishes. -/
private theorem Js_zeroFun_left (p : R2) (Φ : P3 → ℝ) : Js p (fun _ ↦ 0) Φ = fun _ ↦ 0 := by
  funext x
  simp [Js, dd_zeroFun, dperp_zeroFun]

/-- The Jacobian with zero on the right vanishes. -/
private theorem Js_zeroFun_right (p : R2) (Ψ : P3 → ℝ) : Js p Ψ (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x
  simp [Js, dd_zeroFun, dperp_zeroFun]

/-- The bracket with zero on the left vanishes. -/
private theorem brA_zeroFun_left (Φ : P3 → ℝ) : brA (fun _ ↦ 0) Φ = fun _ ↦ 0 := by
  funext x
  simp [brA, dd_zeroFun]

/-- The bracket with zero on the right vanishes. -/
private theorem brA_zeroFun_right (Ψ : P3 → ℝ) : brA Ψ (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x
  simp [brA, dd_zeroFun]

/-- `D1 cp` of zero is zero. -/
private theorem D1_zeroFun (cp : Fin 2 → ℝ → ℝ) : D1 cp (fun _ : P3 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  funext x
  simp [D1, dd_zeroFun]

/-- `DeltaM Cm` of zero is zero. -/
private theorem DeltaM_zeroFun (Cm : Fin 2 → Fin 2 → ℝ → ℝ) :
    DeltaM Cm (fun _ : P3 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  funext x
  simp [DeltaM, dd_zeroFun]

/-- On an open set, the Jacobian only depends on its second argument on that set. -/
private theorem Js_congr_right {U : Set P3} (hU : IsOpen U) {Φ Φ' : P3 → ℝ} (h : EqOn Φ Φ' U)
    (p : R2) (Ψ : P3 → ℝ) {x : P3} (hx : x ∈ U) : Js p Ψ Φ x = Js p Ψ Φ' x := by
  simp only [Js, dperp, dd_congr hU h _ hx]

/-- On an open set, the bracket only depends on its second argument on that set. -/
private theorem brA_congr_right {U : Set P3} (hU : IsOpen U) {Φ Φ' : P3 → ℝ} (h : EqOn Φ Φ' U)
    (Ψ : P3 → ℝ) {x : P3} (hx : x ∈ U) : brA Ψ Φ x = brA Ψ Φ' x := by
  simp only [brA, dd_congr hU h _ hx]

/-- The leading term `N² kap ∂_s² Φ` is smooth on the slab for smooth `kap` and `Φ`. -/
private theorem contDiffOn_carrierTerm {D : Frame} (N : ℝ) {kap : ℝ → ℝ}
    (hkap : ContDiffOn ℝ ∞ kap D.cdom) {Φ : P3 → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ D.slab) :
    ContDiffOn ℝ ∞ (fun y ↦ N ^ 2 * kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec Φ) y) D.slab := by
  have hU := D.isOpen_slab
  have hss : ContDiffOn ℝ ∞ (dd Ltr.s.vec (dd Ltr.s.vec Φ)) D.slab :=
    contDiffOn_dd hU (contDiffOn_dd hU hΦ _) _
  have h0 : ContDiffOn ℝ ∞ (fun y : P3 ↦ N ^ 2 * (kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec Φ) y))
      D.slab :=
    contDiffOn_const.mul (contDiffOn_tcoef_mul hkap hss)
  exact h0.congr (fun y _ ↦ by ring)

/-- The flat corrections are smooth on the slab when the stream functions are. -/
private theorem contDiffOn_Zflat {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair}
    (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom) (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)
    (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab) :
    ∀ q, ContDiffOn ℝ ∞ (Zflat L Y q) D.slab
  | 0 => by
    simp only [Zflat]
    exact contDiffOn_const
  | 1 => by
    simp only [Zflat]
    exact contDiffOn_const.mul (contDiffOn_D1 hcp (hP 0))
  | q + 2 => by
    simp only [Zflat]
    exact (contDiffOn_const.mul (contDiffOn_D1 hcp (hP (q + 1)))).add
      (contDiffOn_DeltaM hCm (hP q))

/-- The corrections `Zq` are smooth on the slab when the stream functions are. -/
private theorem contDiffOn_Zq {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair}
    (hkap : ContDiffOn ℝ ∞ L.kap D.cdom) (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom)
    (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)
    (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab) (q : ℕ) :
    ContDiffOn ℝ ∞ (Zq L Y q) D.slab := by
  unfold Zq
  exact (contDiffOn_carrierTerm L.N hkap (hP q)).add (contDiffOn_Zflat hcp hCm hP q)

/-- If the stream functions vanish above level `J`, the flat corrections vanish above `J + 2`. -/
private theorem Zflat_eq_zero_of_lt {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0) :
    ∀ q, J + 2 < q → Zflat L Y q = fun _ ↦ 0
  | 0 => fun h ↦ by omega
  | 1 => fun h ↦ by omega
  | q + 2 => fun h ↦ by
    funext x
    simp only [Zflat, hP0 (q + 1) (by omega), hP0 q (by omega), D1_zeroFun,
      DeltaM_zeroFun]
    simp

/-- If the stream functions vanish above level `J`, the corrections `Zq` vanish above `J + 2`. -/
private theorem Zq_eq_zero_of_lt {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0) {q : ℕ} (hq : J + 2 < q) :
    Zq L Y q = fun _ ↦ 0 := by
  funext x
  simp only [Zq, hP0 q (by omega), Zflat_eq_zero_of_lt hP0 q hq, dd_zeroFun]
  simp

/-- `levelSum Φ J` is the pointwise sum of `Φ i` over `i ≤ J`. -/
private theorem levelSum_eq (Φ : ℕ → P3 → ℝ) (J : ℕ) :
    levelSum Φ J = fun y ↦ ∑ i ∈ Finset.range (J + 1), Φ i y := rfl

/-- The sum of the flat corrections up to `K + 1` is `N ∑ D1 cp Ψ_q` over `q ≤ K` plus
`∑ DeltaM Cm Ψ_q` over `q < K`. -/
private theorem Zflat_sum (L : LayerCoeffs) (Y : ℕ → LevelPair) (x : P3) :
    ∀ K : ℕ, ∑ q ∈ Finset.range (K + 2), Zflat L Y q x
      = L.N * ∑ q ∈ Finset.range (K + 1), D1 L.cp (PsiLv L Y q) x
        + ∑ q ∈ Finset.range K, DeltaM L.Cm (PsiLv L Y q) x
  | 0 => by
    simp [Finset.sum_range_succ, Zflat]
  | K + 1 => by
    have e1 : ∑ q ∈ Finset.range (K + 1 + 2), Zflat L Y q x
        = ∑ q ∈ Finset.range (K + 2), Zflat L Y q x + Zflat L Y (K + 2) x :=
      Finset.sum_range_succ (fun q ↦ Zflat L Y q x) (K + 2)
    have e2 : ∑ q ∈ Finset.range (K + 1 + 1), D1 L.cp (PsiLv L Y q) x
        = ∑ q ∈ Finset.range (K + 1), D1 L.cp (PsiLv L Y q) x + D1 L.cp (PsiLv L Y (K + 1)) x :=
      Finset.sum_range_succ (fun q ↦ D1 L.cp (PsiLv L Y q) x) (K + 1)
    have e3 : ∑ q ∈ Finset.range (K + 1), DeltaM L.Cm (PsiLv L Y q) x
        = ∑ q ∈ Finset.range K, DeltaM L.Cm (PsiLv L Y q) x + DeltaM L.Cm (PsiLv L Y K) x :=
      Finset.sum_range_succ (fun q ↦ DeltaM L.Cm (PsiLv L Y q) x) K
    rw [e1, e2, e3, Zflat_sum L Y x K]
    simp only [Zflat]
    ring

/-- On the slab, the Laplacian in natural coordinates of `∑_(j ≤ J) Ψ_j` is the sum of the
corrections `Zq` up to `J + 2`. -/
private theorem Zq_sum_eqOn {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab)
    (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0) :
    EqOn (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (levelSum (PsiLv L Y) J)) y
        + L.N * D1 L.cp (levelSum (PsiLv L Y) J) y + DeltaM L.Cm (levelSum (PsiLv L Y) J) y)
      (fun y ↦ ∑ q ∈ Finset.range (J + 3), Zq L Y q y) D.slab := by
  intro y hy
  have hU := D.isOpen_slab
  have hPs : ∀ i ∈ Finset.range (J + 1), ContDiffOn ℝ ∞ (PsiLv L Y i) D.slab := fun i _ ↦ hP i
  simp only [levelSum_eq]
  rw [dd_dd_finsetSum_eqOn hU _ hPs _ _ hy, D1_finsetSum_eqOn L.cp _ hPs hy,
    DeltaM_finsetSum_eqOn L.Cm _ hPs hy]
  simp only [Zq, Finset.sum_add_distrib]
  rw [show J + 3 = (J + 1) + 2 from rfl, Zflat_sum L Y y (J + 1), Finset.sum_range_succ _ (J + 1),
    hP0 (J + 1) (by omega), D1_zeroFun, add_zero]
  have hc : ∑ q ∈ Finset.range (J + 1 + 2),
      L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (PsiLv L Y q)) y
      = ∑ q ∈ Finset.range (J + 1),
          L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (PsiLv L Y q)) y := by
    symm
    refine sum_range_extend (show J ≤ J + 2 by omega) _ (fun q hq ↦ ?_)
    simp [hP0 q hq, dd_zeroFun]
  rw [hc, ← Finset.mul_sum]
  ring

/-- On the slab the sum of the `termT1` over the levels is the background term of `∑ Ψ_j`. -/
private theorem sum_termT1 {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab)
    (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0) {z : P3} (hz : z ∈ D.slab) :
    ∑ i ∈ Finset.range (2 * J + 4), termT1 L Y (i + 1) z
      = -(dd (Ltr.a 1).vec (levelSum (PsiLv L Y) J) z) * L.Gt 0 z.1
        + dd (Ltr.a 0).vec (levelSum (PsiLv L Y) J) z * L.Gt 1 z.1 := by
  have hU := D.isOpen_slab
  have hPs : ∀ i ∈ Finset.range (J + 1), ContDiffOn ℝ ∞ (PsiLv L Y i) D.slab := fun i _ ↦ hP i
  rw [levelSum_eq, dd_finsetSum_eqOn hU _ hPs _ hz, dd_finsetSum_eqOn hU _ hPs _ hz,
    show 2 * J + 4 = 2 * J + 3 + 1 from rfl,
    ← sum_range_extend (show J ≤ 2 * J + 3 by omega) (fun i ↦ termT1 L Y (i + 1) z) ?_]
  · simp only [termT1, Nat.add_sub_cancel, neg_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.sum_mul]
  · intro i hi
    simp [termT1, hP0 i hi, dd_zeroFun]

/-- On the slab the sum of the `termT2` over the levels is `N Js p (∑ Ψ_j) (∑ V_j)`. -/
private theorem sum_termT2 {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hV : ∀ j, ContDiffOn ℝ ∞ (lvV Y j) D.slab) (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab)
    (hV0 : ∀ j, J < j → lvV Y j = fun _ ↦ 0) (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0)
    {z : P3} (hz : z ∈ D.slab) :
    ∑ i ∈ Finset.range (2 * J + 4), termT2 L Y (i + 1) z
      = L.N * Js L.p (levelSum (PsiLv L Y) J) (levelSum (lvV Y) J) z := by
  have hU := D.isOpen_slab
  have hPs : ∀ i ∈ Finset.range (J + 1), ContDiffOn ℝ ∞ (PsiLv L Y i) D.slab := fun i _ ↦ hP i
  have hVs : ∀ i ∈ Finset.range (J + 1), ContDiffOn ℝ ∞ (lvV Y i) D.slab := fun i _ ↦ hV i
  rw [levelSum_eq, levelSum_eq, Js_finsetSum_eqOn hU _ _ hPs hVs L.p hz]
  dsimp only
  rw [sum_rect_eq_sum_antidiag (show J + J ≤ 2 * J + 3 by omega)
      (fun i j ↦ Js L.p (PsiLv L Y i) (lvV Y j) z) ?_ ?_, Finset.mul_sum]
  · simp only [termT2, Nat.add_sub_cancel]
  · intro i j hi
    simp [hP0 i hi, Js_zeroFun_left]
  · intro i j hj
    simp [hV0 j hj, Js_zeroFun_right]

/-- On the slab the sum of the `termT3` over the levels is `brA (∑ Ψ_j) (∑ V_j)`. -/
private theorem sum_termT3 {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hV : ∀ j, ContDiffOn ℝ ∞ (lvV Y j) D.slab) (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab)
    (hV0 : ∀ j, J < j → lvV Y j = fun _ ↦ 0) (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0)
    {z : P3} (hz : z ∈ D.slab) :
    ∑ i ∈ Finset.range (2 * J + 3), termT3 L Y (i + 2) z
      = brA (levelSum (PsiLv L Y) J) (levelSum (lvV Y) J) z := by
  have hU := D.isOpen_slab
  have hPs : ∀ i ∈ Finset.range (J + 1), ContDiffOn ℝ ∞ (PsiLv L Y i) D.slab := fun i _ ↦ hP i
  have hVs : ∀ i ∈ Finset.range (J + 1), ContDiffOn ℝ ∞ (lvV Y i) D.slab := fun i _ ↦ hV i
  have e : ∀ g : ℕ, g + 2 - 1 = g + 1 := fun g ↦ rfl
  rw [levelSum_eq, levelSum_eq, brA_finsetSum_eqOn hU _ _ hPs hVs hz]
  dsimp only
  rw [sum_rect_eq_sum_antidiag (show J + J ≤ 2 * J + 2 by omega)
      (fun i j ↦ brA (PsiLv L Y i) (lvV Y j) z) ?_ ?_]
  · simp only [termT3, e, Nat.add_sub_cancel]
  · intro i j hi
    simp [hP0 i hi, brA_zeroFun_left]
  · intro i j hj
    simp [hV0 j hj, brA_zeroFun_right]

/-- `termT3` vanishes at level 1. -/
private theorem termT3_one (L : LayerCoeffs) (Y : ℕ → LevelPair) (z : P3) :
    termT3 L Y 1 z = 0 := by rfl

/-- On the slab, the time derivatives of the flat corrections add up to sums of `termU1` and
`termU2`. -/
private theorem dd_t_Zflat_sum {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair}
    (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom) (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)
    (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab) {z : P3} (hz : z ∈ D.slab) :
    ∀ K : ℕ, ∑ q ∈ Finset.range (K + 2), dd Ltr.t.vec (Zflat L Y q) z
      = ∑ q ∈ Finset.range (K + 1), termU1 L Y (q + 1) z
        + ∑ q ∈ Finset.range K, termU2 L Y (q + 2) z
  | 0 => by
    simp [Finset.sum_range_succ, Zflat, termU1, dd_zeroFun]
  | K + 1 => by
    have hU := D.isOpen_slab
    have e1 : ∑ q ∈ Finset.range (K + 1 + 2), dd Ltr.t.vec (Zflat L Y q) z
        = ∑ q ∈ Finset.range (K + 2), dd Ltr.t.vec (Zflat L Y q) z
          + dd Ltr.t.vec (Zflat L Y (K + 2)) z :=
      Finset.sum_range_succ (fun q ↦ dd Ltr.t.vec (Zflat L Y q) z) (K + 2)
    have e2 : ∑ q ∈ Finset.range (K + 1 + 1), termU1 L Y (q + 1) z
        = ∑ q ∈ Finset.range (K + 1), termU1 L Y (q + 1) z + termU1 L Y (K + 2) z :=
      Finset.sum_range_succ (fun q ↦ termU1 L Y (q + 1) z) (K + 1)
    have e3 : ∑ q ∈ Finset.range (K + 1), termU2 L Y (q + 2) z
        = ∑ q ∈ Finset.range K, termU2 L Y (q + 2) z + termU2 L Y (K + 2) z :=
      Finset.sum_range_succ (fun q ↦ termU2 L Y (q + 2) z) K
    have hd1 : DifferentiableAt ℝ (fun x ↦ L.N * D1 L.cp (PsiLv L Y (K + 1)) x) z :=
      (differentiableAt_of_contDiffOn hU (contDiffOn_D1 hcp (hP (K + 1))) hz).const_mul L.N
    have hd2 : DifferentiableAt ℝ (DeltaM L.Cm (PsiLv L Y K)) z :=
      differentiableAt_of_contDiffOn hU (contDiffOn_DeltaM hCm (hP K)) hz
    have e4 : dd Ltr.t.vec (Zflat L Y (K + 2)) z = termU1 L Y (K + 2) z + termU2 L Y (K + 2) z := by
      simp only [Zflat, termU1, termU2]
      exact dd_add' hd1 hd2 _
    rw [e1, e2, e3, e4, dd_t_Zflat_sum hcp hCm hP hz K]
    ring

/-- If the stream functions vanish above `J`, the sum of the `termU1` stops at level `J + 2`. -/
private theorem sum_termU1 {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0) (z : P3) :
    ∑ i ∈ Finset.range (2 * J + 4), termU1 L Y (i + 1) z
      = ∑ q ∈ Finset.range (J + 2), termU1 L Y (q + 1) z := by
  rw [show 2 * J + 4 = 2 * J + 3 + 1 from rfl, show J + 2 = (J + 1) + 1 from rfl]
  symm
  refine sum_range_extend (show J + 1 ≤ 2 * J + 3 by omega) _ (fun q hq ↦ ?_)
  simp only [termU1, Nat.add_sub_cancel, hP0 q (by omega), D1_zeroFun, mul_zero]
  exact dd_const _ _ _

/-- If the stream functions vanish above `J`, the sum of the `termU2` stops at level `J + 2`. -/
private theorem sum_termU2 {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0) (z : P3) :
    ∑ i ∈ Finset.range (2 * J + 3), termU2 L Y (i + 2) z
      = ∑ q ∈ Finset.range (J + 1), termU2 L Y (q + 2) z := by
  rw [show 2 * J + 3 = 2 * J + 2 + 1 from rfl]
  symm
  refine sum_range_extend (show J ≤ 2 * J + 2 by omega) _ (fun q hq ↦ ?_)
  simp only [termU2, hP0 q hq, DeltaM_zeroFun]
  exact dd_const _ _ _

/-- `termU2` vanishes at level 1. -/
private theorem termU2_one (L : LayerCoeffs) (Y : ℕ → LevelPair) (z : P3) :
    termU2 L Y 1 z = 0 := by rfl

/-- On the slab the sum of the `termU3` over the levels is the buoyancy term of `∑ V_j`. -/
private theorem sum_termU3 {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hV : ∀ j, ContDiffOn ℝ ∞ (lvV Y j) D.slab) (hV0 : ∀ j, J < j → lvV Y j = fun _ ↦ 0)
    {z : P3} (hz : z ∈ D.slab) :
    ∑ i ∈ Finset.range (2 * J + 4), termU3 L Y (i + 1) z
      = -(L.e1t 0 z.1 * dd (Ltr.a 0).vec (levelSum (lvV Y) J) z
          + L.e1t 1 z.1 * dd (Ltr.a 1).vec (levelSum (lvV Y) J) z) := by
  have hU := D.isOpen_slab
  have hVs : ∀ i ∈ Finset.range (J + 1), ContDiffOn ℝ ∞ (lvV Y i) D.slab := fun i _ ↦ hV i
  rw [levelSum_eq, dd_finsetSum_eqOn hU _ hVs _ hz, dd_finsetSum_eqOn hU _ hVs _ hz,
    show 2 * J + 4 = 2 * J + 3 + 1 from rfl,
    ← sum_range_extend (show J ≤ 2 * J + 3 by omega) (fun i ↦ termU3 L Y (i + 1) z) ?_]
  · simp only [termU3, Nat.add_sub_cancel, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, Finset.mul_sum]
  · intro i hi
    simp [termU3, hV0 i hi, dd_zeroFun]

/-- On the slab the sum of the `termU4` over the levels is `N Js p (∑ Ψ_j) (∑ Zq)`. -/
private theorem sum_termU4 {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hkap : ContDiffOn ℝ ∞ L.kap D.cdom) (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom)
    (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)
    (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab)
    (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0) {z : P3} (hz : z ∈ D.slab) :
    ∑ i ∈ Finset.range (2 * J + 4), termU4 L Y (i + 1) z
      = L.N * Js L.p (levelSum (PsiLv L Y) J)
          (fun y ↦ ∑ q ∈ Finset.range (J + 3), Zq L Y q y) z := by
  have hU := D.isOpen_slab
  have hPs : ∀ i ∈ Finset.range (J + 1), ContDiffOn ℝ ∞ (PsiLv L Y i) D.slab := fun i _ ↦ hP i
  have hZs : ∀ q ∈ Finset.range (J + 3), ContDiffOn ℝ ∞ (Zq L Y q) D.slab :=
    fun q _ ↦ contDiffOn_Zq hkap hcp hCm hP q
  rw [levelSum_eq, Js_finsetSum_eqOn hU _ _ hPs hZs L.p hz, show J + 3 = (J + 2) + 1 from rfl]
  dsimp only
  rw [sum_rect_eq_sum_antidiag (show J + (J + 2) ≤ 2 * J + 3 by omega)
      (fun i q ↦ Js L.p (PsiLv L Y i) (Zq L Y q) z) ?_ ?_, Finset.mul_sum]
  · simp only [termU4, Nat.add_sub_cancel]
  · intro i q hi
    simp [hP0 i hi, Js_zeroFun_left]
  · intro i q hq
    simp [Zq_eq_zero_of_lt hP0 hq, Js_zeroFun_right]

/-- On the slab the sum of the `termU5` over the levels is `brA (∑ Ψ_j) (∑ Zq)`. -/
private theorem sum_termU5 {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hkap : ContDiffOn ℝ ∞ L.kap D.cdom) (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom)
    (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)
    (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab)
    (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0) {z : P3} (hz : z ∈ D.slab) :
    ∑ i ∈ Finset.range (2 * J + 3), termU5 L Y (i + 2) z
      = brA (levelSum (PsiLv L Y) J) (fun y ↦ ∑ q ∈ Finset.range (J + 3), Zq L Y q y) z := by
  have hU := D.isOpen_slab
  have hPs : ∀ i ∈ Finset.range (J + 1), ContDiffOn ℝ ∞ (PsiLv L Y i) D.slab := fun i _ ↦ hP i
  have hZs : ∀ q ∈ Finset.range (J + 3), ContDiffOn ℝ ∞ (Zq L Y q) D.slab :=
    fun q _ ↦ contDiffOn_Zq hkap hcp hCm hP q
  have e : ∀ g : ℕ, g + 2 - 1 = g + 1 := fun g ↦ rfl
  rw [levelSum_eq, brA_finsetSum_eqOn hU _ _ hPs hZs hz, show J + 3 = (J + 2) + 1 from rfl]
  dsimp only
  rw [sum_rect_eq_sum_antidiag (show J + (J + 2) ≤ 2 * J + 2 by omega)
      (fun i q ↦ brA (PsiLv L Y i) (Zq L Y q) z) ?_ ?_]
  · simp only [termU5, e, Nat.add_sub_cancel]
  · intro i q hi
    simp [hP0 i hi, brA_zeroFun_left]
  · intro i q hq
    simp [Zq_eq_zero_of_lt hP0 hq, brA_zeroFun_right]

/-- `termU5` vanishes at level 1. -/
private theorem termU5_one (L : LayerCoeffs) (Y : ℕ → LevelPair) (z : P3) :
    termU5 L Y 1 z = 0 := by rfl

/-- On the slab, the time derivative of the Laplacian in natural coordinates of `∑ Ψ_j` splits into
the time derivatives of its leading term and of the corrections. -/
private theorem dd_t_carrier {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hkap : ContDiffOn ℝ ∞ L.kap D.cdom) (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom)
    (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)
    (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab)
    (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0) {z : P3} (hz : z ∈ D.slab) :
    dd Ltr.t.vec (fun y ↦
        L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (levelSum (PsiLv L Y) J)) y
          + L.N * D1 L.cp (levelSum (PsiLv L Y) J) y + DeltaM L.Cm (levelSum (PsiLv L Y) J) y) z
      = ∑ n ∈ Finset.range (J + 1),
          dd Ltr.t.vec
              (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (PsiLv L Y n)) y) z
        + ∑ i ∈ Finset.range (2 * J + 4), termU1 L Y (i + 1) z
        + ∑ i ∈ Finset.range (2 * J + 3), termU2 L Y (i + 2) z := by
  have hU := D.isOpen_slab
  rw [dd_congr hU (Zq_sum_eqOn hP hP0) _ hz,
    dd_finsetSum _
      (fun q _ ↦ differentiableAt_of_contDiffOn hU (contDiffOn_Zq hkap hcp hCm hP q) hz)]
  have split : ∀ q, dd Ltr.t.vec (Zq L Y q) z
      = dd Ltr.t.vec (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (PsiLv L Y q)) y) z
        + dd Ltr.t.vec (Zflat L Y q) z := by
    intro q
    unfold Zq
    exact dd_add' (differentiableAt_of_contDiffOn hU (contDiffOn_carrierTerm L.N hkap (hP q)) hz)
      (differentiableAt_of_contDiffOn hU (contDiffOn_Zflat hcp hCm hP q) hz) _
  simp only [split, Finset.sum_add_distrib]
  rw [show J + 3 = (J + 1) + 2 from rfl, dd_t_Zflat_sum hcp hCm hP hz (J + 1), sum_termU1 hP0 z,
    sum_termU2 hP0 z, ← sum_range_extend (show J ≤ J + 2 by omega) (fun q ↦ dd Ltr.t.vec
      (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (PsiLv L Y q)) y) z) ?_]
  · ring
  · intro q hq
    simp [hP0 q hq, dd_zeroFun]

/-- On the slab the sum of the temperature sources over `1 ≤ n ≤ 2J + 4` is the sum of the
background, fast transport and slow transport terms of the summed layer. -/
private theorem sum_Stheta {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hV : ∀ j, ContDiffOn ℝ ∞ (lvV Y j) D.slab) (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab)
    (hV0 : ∀ j, J < j → lvV Y j = fun _ ↦ 0) (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0)
    {z : P3} (hz : z ∈ D.slab) :
    ∑ n ∈ Finset.Icc 1 (2 * J + 4), Stheta L Y n z
      = -(dd (Ltr.a 1).vec (levelSum (PsiLv L Y) J) z) * L.Gt 0 z.1
          + dd (Ltr.a 0).vec (levelSum (PsiLv L Y) J) z * L.Gt 1 z.1
        + L.N * Js L.p (levelSum (PsiLv L Y) J) (levelSum (lvV Y) J) z
        + brA (levelSum (PsiLv L Y) J) (levelSum (lvV Y) J) z := by
  rw [sum_Icc_one_eq_sum_range]
  simp only [Stheta]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_termT1 hP hP0 hz,
    sum_termT2 hV hP hV0 hP0 hz, show 2 * J + 4 = 2 * J + 3 + 1 from rfl,
    sum_range_succ_shift (2 * J + 3) (fun n ↦ termT3 L Y n z), termT3_one, zero_add,
    sum_termT3 hV hP hV0 hP0 hz]

/-- On the slab the sum of the vorticity sources over `1 ≤ n ≤ 2J + 4` is the sum of the five kinds
of terms of the summed layer. -/
private theorem sum_Somega {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hkap : ContDiffOn ℝ ∞ L.kap D.cdom) (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom)
    (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)
    (hV : ∀ j, ContDiffOn ℝ ∞ (lvV Y j) D.slab) (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab)
    (hV0 : ∀ j, J < j → lvV Y j = fun _ ↦ 0) (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0)
    {z : P3} (hz : z ∈ D.slab) :
    ∑ n ∈ Finset.Icc 1 (2 * J + 4), Somega L Y n z
      = ∑ i ∈ Finset.range (2 * J + 4), termU1 L Y (i + 1) z
        + ∑ i ∈ Finset.range (2 * J + 3), termU2 L Y (i + 2) z
        + -(L.e1t 0 z.1 * dd (Ltr.a 0).vec (levelSum (lvV Y) J) z
            + L.e1t 1 z.1 * dd (Ltr.a 1).vec (levelSum (lvV Y) J) z)
        + L.N * Js L.p (levelSum (PsiLv L Y) J) (fun y ↦ ∑ q ∈ Finset.range (J + 3), Zq L Y q y) z
        + brA (levelSum (PsiLv L Y) J) (fun y ↦ ∑ q ∈ Finset.range (J + 3), Zq L Y q y) z := by
  rw [sum_Icc_one_eq_sum_range]
  simp only [Somega]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_termU3 hV hV0 hz, sum_termU4 hkap hcp hCm hP hP0 hz,
    show 2 * J + 4 = 2 * J + 3 + 1 from rfl,
    sum_range_succ_shift (2 * J + 3) (fun n ↦ termU2 L Y n z), termU2_one, zero_add,
    sum_range_succ_shift (2 * J + 3) (fun n ↦ termU5 L Y n z), termU5_one, zero_add,
    sum_termU5 hkap hcp hCm hP hP0 hz]

/-- On the slab, the temperature residual of the summed layer is the sum over levels of the
principal parts plus the sum of the temperature sources up to `2J + 4`. -/
private theorem expandTheta_graded {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hV : ∀ j, ContDiffOn ℝ ∞ (lvV Y j) D.slab) (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab)
    (hV0 : ∀ j, J < j → lvV Y j = fun _ ↦ 0) (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0)
    {z : P3} (hz : z ∈ D.slab) :
    dd Ltr.t.vec (levelSum (lvV Y) J) z
        + L.N * L.c1 z.1 * dd Ltr.s.vec (levelSum (PsiLv L Y) J) z
        + (-(dd (Ltr.a 1).vec (levelSum (PsiLv L Y) J) z) * L.Gt 0 z.1
          + dd (Ltr.a 0).vec (levelSum (PsiLv L Y) J) z * L.Gt 1 z.1)
        + L.N * Js L.p (levelSum (PsiLv L Y) J) (levelSum (lvV Y) J) z
        + brA (levelSum (PsiLv L Y) J) (levelSum (lvV Y) J) z
      = ∑ n ∈ Finset.range (J + 1),
          (dd Ltr.t.vec (lvV Y n) z + L.N * L.c1 z.1 * dd Ltr.s.vec (PsiLv L Y n) z)
        + ∑ n ∈ Finset.Icc 1 (2 * J + 4), Stheta L Y n z := by
  have hU := D.isOpen_slab
  have hPs : ∀ i ∈ Finset.range (J + 1), ContDiffOn ℝ ∞ (PsiLv L Y i) D.slab := fun i _ ↦ hP i
  have hVs : ∀ i ∈ Finset.range (J + 1), ContDiffOn ℝ ∞ (lvV Y i) D.slab := fun i _ ↦ hV i
  have eV : dd Ltr.t.vec (levelSum (lvV Y) J) z
      = ∑ n ∈ Finset.range (J + 1), dd Ltr.t.vec (lvV Y n) z :=
    dd_finsetSum_eqOn hU _ hVs _ hz
  have eP : dd Ltr.s.vec (levelSum (PsiLv L Y) J) z
      = ∑ n ∈ Finset.range (J + 1), dd Ltr.s.vec (PsiLv L Y n) z :=
    dd_finsetSum_eqOn hU _ hPs _ hz
  rw [sum_Stheta hV hP hV0 hP0 hz, eV, eP, Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-- On the slab, the vorticity residual of the summed layer is the sum over levels of the principal
parts plus the sum of the vorticity sources up to `2J + 4`. -/
private theorem expandOmega_graded {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (hkap : ContDiffOn ℝ ∞ L.kap D.cdom) (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom)
    (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)
    (hV : ∀ j, ContDiffOn ℝ ∞ (lvV Y j) D.slab) (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab)
    (hV0 : ∀ j, J < j → lvV Y j = fun _ ↦ 0) (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0)
    {z : P3} (hz : z ∈ D.slab) :
    dd Ltr.t.vec (fun y ↦
        L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (levelSum (PsiLv L Y) J)) y
          + L.N * D1 L.cp (levelSum (PsiLv L Y) J) y + DeltaM L.Cm (levelSum (PsiLv L Y) J) y) z
        + L.N * Js L.p (levelSum (PsiLv L Y) J)
            (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (levelSum (PsiLv L Y) J)) y
              + L.N * D1 L.cp (levelSum (PsiLv L Y) J) y + DeltaM L.Cm (levelSum (PsiLv L Y) J) y) z
        + brA (levelSum (PsiLv L Y) J)
            (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (levelSum (PsiLv L Y) J)) y
              + L.N * D1 L.cp (levelSum (PsiLv L Y) J) y + DeltaM L.Cm (levelSum (PsiLv L Y) J) y) z
        - L.N * L.c2 z.1 * dd Ltr.s.vec (levelSum (lvV Y) J) z
        - (L.e1t 0 z.1 * dd (Ltr.a 0).vec (levelSum (lvV Y) J) z
            + L.e1t 1 z.1 * dd (Ltr.a 1).vec (levelSum (lvV Y) J) z)
      = ∑ n ∈ Finset.range (J + 1),
          (dd Ltr.t.vec
              (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (PsiLv L Y n)) y) z
            - L.N * L.c2 z.1 * dd Ltr.s.vec (lvV Y n) z)
        + ∑ n ∈ Finset.Icc 1 (2 * J + 4), Somega L Y n z := by
  have hU := D.isOpen_slab
  have hVs : ∀ i ∈ Finset.range (J + 1), ContDiffOn ℝ ∞ (lvV Y i) D.slab := fun i _ ↦ hV i
  have eV : dd Ltr.s.vec (levelSum (lvV Y) J) z
      = ∑ n ∈ Finset.range (J + 1), dd Ltr.s.vec (lvV Y n) z :=
    dd_finsetSum_eqOn hU _ hVs _ hz
  rw [sum_Somega hkap hcp hCm hV hP hV0 hP0 hz, dd_t_carrier hkap hcp hCm hP hP0 hz,
    Js_congr_right hU (Zq_sum_eqOn hP hP0) L.p _ hz, brA_congr_right hU (Zq_sum_eqOn hP hP0) _ hz,
    eV, Finset.mul_sum, Finset.sum_sub_distrib]
  ring

/-- If `P n + S n = m n` for `1 ≤ n ≤ J`, then `∑_(n ≤ J) P n + ∑_(1 ≤ n ≤ 2J+4) S n` is
`P 0 + ∑_(1 ≤ n ≤ J) m n + ∑_(J < n ≤ 2J+4) S n`. -/
private theorem sum_principal_collapse (J : ℕ) (P S m : ℕ → ℝ)
    (h : ∀ n, 1 ≤ n → n ≤ J → P n + S n = m n) :
    ∑ n ∈ Finset.range (J + 1), P n + ∑ n ∈ Finset.Icc 1 (2 * J + 4), S n
      = P 0 + ∑ n ∈ Finset.Icc 1 J, m n + ∑ n ∈ Finset.Ioc J (2 * J + 4), S n := by
  have hsplit : ∑ n ∈ Finset.Icc 1 (2 * J + 4), S n
      = ∑ n ∈ Finset.Icc 1 J, S n + ∑ n ∈ Finset.Ioc J (2 * J + 4), S n := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.Icc_add_one_left_eq_Ioc, ← Finset.Ico_add_one_right_eq_Icc]
    exact (Finset.sum_Ico_consecutive S (by omega) (by omega)).symm
  have hm : ∑ n ∈ Finset.Icc 1 J, P n + ∑ n ∈ Finset.Icc 1 J, S n = ∑ n ∈ Finset.Icc 1 J, m n := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n hn ↦ ?_)
    rw [Finset.mem_Icc] at hn
    exact h n hn.1 hn.2
  rw [Finset.sum_range_succ', ← sum_Icc_one_eq_sum_range J P, hsplit]
  linear_combination hm

/-- With the principal temperature equations of the levels, the graded temperature residual is the
ramp source plus the `s` means of the sources up to `J` plus the sources from `J + 1` to `2J + 4`.
-/
private theorem gradedTheta_collapse {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ} {z : P3}
    (hθ : ∀ n : ℕ, 1 ≤ n → n ≤ J →
      dd Ltr.t.vec (lvV Y n) z + L.N * L.c1 z.1 * dd Ltr.s.vec (PsiLv L Y n) z
        = -(Pne (Stheta L Y n) z)) :
    ∑ n ∈ Finset.range (J + 1),
          (dd Ltr.t.vec (lvV Y n) z + L.N * L.c1 z.1 * dd Ltr.s.vec (PsiLv L Y n) z)
        + ∑ n ∈ Finset.Icc 1 (2 * J + 4), Stheta L Y n z
      = SthetaRamp L Y z + ∑ n ∈ Finset.Icc 1 J, smean (Stheta L Y n) z
        + ∑ g ∈ Finset.Ioc J (2 * J + 4), Stheta L Y g z := by
  rw [sum_principal_collapse J
    (fun n ↦ dd Ltr.t.vec (lvV Y n) z + L.N * L.c1 z.1 * dd Ltr.s.vec (PsiLv L Y n) z)
    (fun n ↦ Stheta L Y n z) (fun n ↦ smean (Stheta L Y n) z) ?_]
  · rfl
  · intro n h1 h2
    rw [hθ n h1 h2, neg_add_eq_sub]
    exact self_sub_Pne _ _

/-- With the principal vorticity equations of the levels, the graded vorticity residual is the ramp
source plus the `s` means of the sources up to `J` plus the sources from `J + 1` to `2J + 4`. -/
private theorem gradedOmega_collapse {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ} {z : P3}
    (hω : ∀ n : ℕ, 1 ≤ n → n ≤ J →
      dd Ltr.t.vec (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (PsiLv L Y n)) y) z
          - L.N * L.c2 z.1 * dd Ltr.s.vec (lvV Y n) z
        = -(Pne (Somega L Y n) z)) :
    ∑ n ∈ Finset.range (J + 1),
          (dd Ltr.t.vec
              (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (PsiLv L Y n)) y) z
            - L.N * L.c2 z.1 * dd Ltr.s.vec (lvV Y n) z)
        + ∑ n ∈ Finset.Icc 1 (2 * J + 4), Somega L Y n z
      = SomegaRamp L Y z + ∑ n ∈ Finset.Icc 1 J, smean (Somega L Y n) z
        + ∑ g ∈ Finset.Ioc J (2 * J + 4), Somega L Y g z := by
  rw [sum_principal_collapse J
    (fun n ↦ dd Ltr.t.vec
        (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (PsiLv L Y n)) y) z
      - L.N * L.c2 z.1 * dd Ltr.s.vec (lvV Y n) z)
    (fun n ↦ Somega L Y n z) (fun n ↦ smean (Somega L Y n) z) ?_]
  · rfl
  · intro n h1 h2
    rw [hω n h1 h2, neg_add_eq_sub]
    exact self_sub_Pne _ _

/-- The temperature residual `Planar.Etheta` in natural coordinates, written with the coefficients
`c1` and `Gt` of the layer. -/
private theorem Etheta_eq_expand (L : LayerCoeffs) (M Minv : ℝ → Mat2) (G : ℝ → R2) (V Ψ : P3 → ℝ)
    {z : P3} (hc1 : inner ℝ (Mat2.perp (TwoScale.covec (Minv z.1) L.p)) (G z.1) = L.c1 z.1)
    (hGt : ∀ k, (TwoScale.gTilde (M z.1) (G z.1)) k = L.Gt k z.1) :
    Planar.Etheta L.N M Minv L.p G V Ψ z
      = dd Ltr.t.vec V z + L.N * L.c1 z.1 * dd Ltr.s.vec Ψ z
        + (-(dd (Ltr.a 1).vec Ψ z) * L.Gt 0 z.1 + dd (Ltr.a 0).vec Ψ z * L.Gt 1 z.1)
        + L.N * Js L.p Ψ V z + brA Ψ V z := by
  simp only [Planar.Etheta, TwoScale.brN, hc1, hGt, TwoScale.dT, TwoScale.dS, dA_eq]
  ring

/-- The Laplacian in natural coordinates `DeltaNMAt` is `N² kap ∂_s² + N D1 cp + DeltaM Cm` when the
coefficients match the inverse flow map. -/
theorem DeltaNMAt_apply_of_coeffs (L : LayerCoeffs) (Minv : ℝ → Mat2) (Ψ : P3 → ℝ) {y : P3}
    (hkap : TwoScale.kappaOf (Minv y.1) L.p = L.kap y.1)
    (hcp : ∀ k, (TwoScale.metricC (Minv y.1) L.p) k = L.cp k y.1)
    (hCm : ∀ k l, (TwoScale.metricC (Minv y.1) (BoussinesqBlowup.e l)) k = L.Cm k l y.1) :
    TwoScale.DeltaNMAt L.N (Minv y.1) L.p Ψ y
      = L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec Ψ) y + L.N * D1 L.cp Ψ y
        + DeltaM L.Cm Ψ y := by
  simp only [TwoScale.DeltaNMAt, TwoScale.D1At, TwoScale.DeltaMAt, D1, DeltaM, hkap, hcp, hCm,
    TwoScale.dS, dA_eq, Fin.sum_univ_two]

/-- On an open set where `Ψ` vanishes, `DeltaNMAt` agrees with the coefficient form. -/
theorem DeltaNMAt_eqOn_of_vanish (L : LayerCoeffs) (Minv : ℝ → Mat2) {Ψ : P3 → ℝ} {W : Set P3}
    (hW : IsOpen W) (h0 : ∀ y ∈ W, Ψ y = 0) :
    EqOn (fun y ↦ TwoScale.DeltaNMAt L.N (Minv y.1) L.p Ψ y)
      (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec Ψ) y + L.N * D1 L.cp Ψ y
        + DeltaM L.Cm Ψ y) W := by
  have h1 : ∀ v, EqOn (dd v Ψ) (fun _ ↦ 0) W := fun v y hy ↦ by
    rw [dd_congr hW (fun x hx ↦ h0 x hx) v hy]
    exact dd_const _ _ _
  have h2 : ∀ v v', ∀ y ∈ W, dd v (dd v' Ψ) y = 0 := fun v v' y hy ↦ by
    rw [dd_congr hW (h1 v') v hy]
    exact dd_const _ _ _
  intro y hy
  simp only [TwoScale.DeltaNMAt, TwoScale.D1At, TwoScale.DeltaMAt, D1, DeltaM, TwoScale.dS, dA_eq,
    h2 _ _ y hy]
  simp

/-- The vorticity residual `Planar.Eomega` in natural coordinates, written with the coefficients
`c2` and `e1t` of the layer. -/
private theorem Eomega_eq_expand (L : LayerCoeffs) (Minv : ℝ → Mat2) (V Ψ : P3 → ℝ) {U : Set P3}
    (hU : IsOpen U) {z : P3} (hz : z ∈ U)
    (hΦ : EqOn (fun y ↦ TwoScale.DeltaNMAt L.N (Minv y.1) L.p Ψ y)
      (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec Ψ) y
        + L.N * D1 L.cp Ψ y + DeltaM L.Cm Ψ y) U)
    (hc2 : (TwoScale.covec (Minv z.1) L.p) 0 = L.c2 z.1)
    (he1 : ∀ k, (TwoScale.eTilde (Minv z.1) 0) k = L.e1t k z.1) :
    Planar.Eomega L.N Minv L.p V Ψ z
      = dd Ltr.t.vec (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec Ψ) y
            + L.N * D1 L.cp Ψ y + DeltaM L.Cm Ψ y) z
        + L.N * Js L.p Ψ (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec Ψ) y
            + L.N * D1 L.cp Ψ y + DeltaM L.Cm Ψ y) z
        + brA Ψ (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec Ψ) y
            + L.N * D1 L.cp Ψ y + DeltaM L.Cm Ψ y) z
        - L.N * L.c2 z.1 * dd Ltr.s.vec V z
        - (L.e1t 0 z.1 * dd (Ltr.a 0).vec V z + L.e1t 1 z.1 * dd (Ltr.a 1).vec V z) := by
  simp only [Planar.Eomega, TwoScale.brN, TwoScale.dT, TwoScale.dS, dA_eq, hc2, he1,
    Fin.sum_univ_two]
  rw [dd_congr hU hΦ _ hz, Js_congr_right hU hΦ L.p Ψ hz, brA_congr_right hU hΦ Ψ hz]
  ring

/-- The temperature part of Lemma 5.5 at one point: the residual `Planar.Etheta` of the summed layer
is the ramp source plus the means of the sources up to `J` plus the sources from `J + 1` to
`2J + 4`. -/
theorem Etheta_graded {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (M Minv : ℝ → Mat2) (G : ℝ → R2)
    (hV : ∀ j, ContDiffOn ℝ ∞ (lvV Y j) D.slab) (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab)
    (hV0 : ∀ j, J < j → lvV Y j = fun _ ↦ 0) (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0)
    {z : P3} (hz : z ∈ D.slab)
    (hc1 : inner ℝ (Mat2.perp (TwoScale.covec (Minv z.1) L.p)) (G z.1) = L.c1 z.1)
    (hGt : ∀ k, (TwoScale.gTilde (M z.1) (G z.1)) k = L.Gt k z.1)
    (hθ : ∀ n : ℕ, 1 ≤ n → n ≤ J →
      CascadeClasses.dd CascadeClasses.Ltr.t.vec (lvV Y n) z
          + L.N * L.c1 z.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y n) z
        = -(CascadeClasses.Pne (Stheta L Y n) z)) :
    Planar.Etheta L.N M Minv L.p G (levelSum (lvV Y) J) (levelSum (PsiLv L Y) J) z
      = SthetaRamp L Y z + ∑ n ∈ Finset.Icc 1 J, CascadeClasses.smean (Stheta L Y n) z
        + ∑ g ∈ Finset.Ioc J (2 * J + 4), Stheta L Y g z := by
  rw [Etheta_eq_expand L M Minv G _ _ hc1 hGt, expandTheta_graded hV hP hV0 hP0 hz]
  exact gradedTheta_collapse hθ

/-- The vorticity part of Lemma 5.5 at one point: the residual `Planar.Eomega` of the summed layer
is the ramp source plus the means of the sources up to `J` plus the sources from `J + 1` to
`2J + 4`. -/
theorem Eomega_graded {D : Frame} {L : LayerCoeffs} {Y : ℕ → LevelPair} {J : ℕ}
    (Minv : ℝ → Mat2) (hkap : ContDiffOn ℝ ∞ L.kap D.cdom)
    (hcp : ∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom) (hCm : ∀ k l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom)
    (hV : ∀ j, ContDiffOn ℝ ∞ (lvV Y j) D.slab) (hP : ∀ j, ContDiffOn ℝ ∞ (PsiLv L Y j) D.slab)
    (hV0 : ∀ j, J < j → lvV Y j = fun _ ↦ 0) (hP0 : ∀ j, J < j → PsiLv L Y j = fun _ ↦ 0)
    {z : P3} (hz : z ∈ D.slab) {U : Set P3} (hU : IsOpen U) (hzU : z ∈ U)
    (hΦ : EqOn (fun y ↦ TwoScale.DeltaNMAt L.N (Minv y.1) L.p (levelSum (PsiLv L Y) J) y)
      (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (levelSum (PsiLv L Y) J)) y
        + L.N * D1 L.cp (levelSum (PsiLv L Y) J) y + DeltaM L.Cm (levelSum (PsiLv L Y) J) y) U)
    (hc2 : (TwoScale.covec (Minv z.1) L.p) 0 = L.c2 z.1)
    (he1 : ∀ k, (TwoScale.eTilde (Minv z.1) 0) k = L.e1t k z.1)
    (hω : ∀ n : ℕ, 1 ≤ n → n ≤ J →
      CascadeClasses.dd CascadeClasses.Ltr.t.vec (fun y ↦ L.N ^ 2 * L.kap y.1
            * CascadeClasses.dd CascadeClasses.Ltr.s.vec
                (CascadeClasses.dd CascadeClasses.Ltr.s.vec (PsiLv L Y n)) y) z
          - L.N * L.c2 z.1 * CascadeClasses.dd CascadeClasses.Ltr.s.vec (lvV Y n) z
        = -(CascadeClasses.Pne (Somega L Y n) z)) :
    Planar.Eomega L.N Minv L.p (levelSum (lvV Y) J) (levelSum (PsiLv L Y) J) z
      = SomegaRamp L Y z + ∑ n ∈ Finset.Icc 1 J, CascadeClasses.smean (Somega L Y n) z
        + ∑ g ∈ Finset.Ioc J (2 * J + 4), Somega L Y g z := by
  rw [Eomega_eq_expand L Minv _ _ hU hzU hΦ hc2 he1,
    expandOmega_graded hkap hcp hCm hV hP hV0 hP0 hz]
  exact gradedOmega_collapse hω

end AffineCore.Construction.Cascade.LevelExpansionSums
