/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Assembled
public import AffineCore.Assembly.Statement.LayerFacts
import AffineCore.Cascade.Framework.Planar.SlabCalculus
import AffineCore.Skeleton.Framework.LemmaS.Facets
import AffineCore.Assembly.Construction.ForceNorms
import AffineCore.Assembly.Construction.OwnedForces
import AffineCore.Cascade.Proofs.Planar.SubstNormBounds

/-!
# Theorem 7.2 (b): the forces are summable in every norm

The tail `∑_m N_m^(-1/2)` is finite, and at every order the head and tail bounds of display (9) hold
for the temperature, velocity and vorticity forces with finite right sides
(`ForceNormBoundsStatement.proof`). At order `k'` the layers with `k_m < k'` are finitely many,
since `k_m → ∞`, and every other layer contributes at most `N_m^(-1/2)` by Lemma 5.3 (iii).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Assembly

open BoussinesqBlowup Planar Construction.Assembly.ForceNorms

namespace ForceNormBoundsStatement

/-- Splitting a series of nonnegative terms: if `c_m ≤ tail_m` whenever `p m` fails, the series of
`c` is at most the series over the `m` with `p m` plus the series of `tail`. -/
private theorem split {c tail : ℕ → ℝ≥0∞} (p : ℕ → Prop) [DecidablePred p]
    (hsmall : ∀ m : ℕ, 1 ≤ m → ¬ p m → c m ≤ tail m) :
    (∑' m : ℕ, if 1 ≤ m then c m else 0) ≤
      (∑' m : ℕ, if 1 ≤ m ∧ p m then c m else 0) + ∑' m : ℕ, if 1 ≤ m then tail m else 0 := by
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun m ↦ ?_
  by_cases hm : 1 ≤ m
  · by_cases hk : p m
    · simp only [hm, hk, and_self, ite_true]
      exact le_self_add
    · simp only [hm, hk, and_false, ite_true, ite_false, zero_add]
      exact hsmall m hm hk
  · simp [hm]

/-- If `p m` fails for all `m ≥ M` and each `c_m` is finite, the head series over the `m` with `p m`
is finite. -/
private theorem head_lt_top {c : ℕ → ℝ≥0∞} (p : ℕ → Prop) [DecidablePred p] {M : ℕ}
    (hM : ∀ m, M ≤ m → ¬ p m) (hc : ∀ m : ℕ, 1 ≤ m → c m < ⊤) :
    (∑' m : ℕ, if 1 ≤ m ∧ p m then c m else 0) < ⊤ := by
  have hzero : ∀ m ∉ Finset.range M, (if 1 ≤ m ∧ p m then c m else 0) = 0 := by grind
  rw [tsum_eq_sum hzero]
  refine ENNReal.sum_lt_top.mpr fun m _ ↦ ?_
  by_cases h : 1 ≤ m ∧ p m
  · rw [ite_eq_left h]; exact hc m h.1
  · rw [ite_eq_right h]; exact ENNReal.zero_lt_top

/-- The forces owned by layer `m` in the assembly are the cascade forces `layerFTheta`, `layerE` and
`layerFu`, once the layer fields are the level sums and the cascade forces are the owned residuals.
-/
private theorem transport {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    {θL ψL : ℕ → ℝ → R2 → ℝ} {m : ℕ} {L : Cascade.LayerCoeffs} {Y : ℕ → Cascade.LevelPair}
    (hθ : θL m = Fields.thetaOfLevels P N1 k S m (Cascade.lvV Y))
    (hψ : ψL m = Fields.psiOfLevels P N1 k S m (Cascade.PsiLv L Y))
    (howned : ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
      Cascade.layerFTheta P N1 k S m L Y t x =
          Planar.ownedTheta (Fields.thetaBelow P S θL m) (Fields.PsiBelow P S ψL m)
            (Cascade.layerTheta P N1 k S m Y) (Cascade.layerPsi P N1 k S m L Y) t x ∧
        Cascade.layerE P N1 k S m L Y t x =
          Planar.ownedOmega (Fields.thetaBelow P S θL m) (Fields.PsiBelow P S ψL m)
            (Cascade.layerTheta P N1 k S m Y) (Cascade.layerPsi P N1 k S m L Y) t x) :
    ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
      Fields.forceThetaLayer P S θL ψL m t x = Cascade.layerFTheta P N1 k S m L Y t x ∧
      Fields.forceOmegaLayer P S θL ψL m t x = Cascade.layerE P N1 k S m L Y t x ∧
      Fields.forceULayer P S θL ψL m t x = Cascade.layerFu P N1 k S m L Y t x := by
  intro t ht x
  obtain ⟨h1, h2⟩ := howned t ht x
  have e1 : Fields.forceThetaLayer P S θL ψL m t x =
      Planar.ownedTheta (Fields.thetaBelow P S θL m) (Fields.PsiBelow P S ψL m) (θL m)
        (ψL m) t x := rfl
  have e2 : Fields.forceOmegaLayer P S θL ψL m t x =
      Planar.ownedOmega (Fields.thetaBelow P S θL m) (Fields.PsiBelow P S ψL m) (θL m)
        (ψL m) t x := rfl
  have e3 : Fields.forceULayer P S θL ψL m t x =
      Planar.Rc P.phi0 (Fields.forceOmegaLayer P S θL ψL m t) x := rfl
  have eθ : θL m = Cascade.layerTheta P N1 k S m Y := hθ
  have eψ : ψL m = Cascade.layerPsi P N1 k S m L Y := hψ
  have hE : Fields.forceOmegaLayer P S θL ψL m t = Cascade.layerE P N1 k S m L Y t := by
    funext y
    obtain ⟨-, h2y⟩ := howned t ht y
    rw [h2y]
    change Planar.ownedOmega (Fields.thetaBelow P S θL m) (Fields.PsiBelow P S ψL m)
        (θL m) (ψL m) t y = _
    rw [eθ, eψ]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, h1, eθ, eψ]
  · rw [e2, h2, eθ, eψ]
  · rw [e3, hE]
    rfl

/-- From Lemma 3.1 (d): the velocity force of a layer has curl equal to its vorticity force, for a
smooth even vorticity force of mean zero supported in the ball of radius `1/4`. -/
private theorem curl (h31d : RotatedBogovskiiStatement) {P : DesignParams}
    (hP : P.Admissible) {N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {L : Cascade.LayerCoeffs} {Y : ℕ → Cascade.LevelPair}
    (hsE : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Cascade.layerE P N1 k S m L Y z.1 z.2)
      (Ico 0 S.Tstar ×ˢ univ))
    (hsupp : ∀ t ∈ Ico 0 S.Tstar, tsupport (Cascade.layerE P N1 k S m L Y t) ⊆
      Metric.closedBall (0 : R2) (1 / 4))
    (hev : Planar.EvenOn (Ico 0 S.Tstar) (Cascade.layerE P N1 k S m L Y))
    (hmean : ∀ t ∈ Ico 0 S.Tstar, ∫ x, Cascade.layerE P N1 k S m L Y t x = 0) :
    ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
      Cascade.layerE P N1 k S m L Y t x = curl2 (Cascade.layerFu P N1 k S m L Y t) x := by
  intro t ht x
  have hφ : IsUnitBump P.phi0 := ⟨hP.phi0_smooth, hP.phi0_radial, hP.phi0_support, hP.phi0_integral⟩
  have hsec : ContDiff ℝ 1 (Cascade.layerE P N1 k S m L Y t) :=
    (Slab.slice_contDiff hsE ht).of_le (WithTop.coe_le_coe.mpr le_top)
  have hvan : ∀ y : R2, (1 / 4 : ℝ) < ‖y‖ → Cascade.layerE P N1 k S m L Y t y = 0 := by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h := hsupp t ht hmem
    rw [Metric.mem_closedBall, dist_zero_right] at h
    linarith
  obtain ⟨-, hcurl, -, -⟩ :=
    h31d P.phi0 hφ 1 (1 / 4) (Cascade.layerE P N1 k S m L Y t) (by norm_num) hsec hvan
    (hev t ht) (hmean t ht)
  exact (hcurl le_rfl x).symm

/-- Part (b) for given fields, from part (a), `k_m → ∞` and the bound `N_m^(-1/2)` on the layer
forces in every order up to `k_m`. -/
private theorem of_inputs {P : DesignParams} (hP : P.Admissible)
    {N1 : ℝ} (hN1 : 1 < N1)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {S : SkeletonReadout} (hT : 0 < S.Tstar)
    {θL ψL : ℕ → ℝ → R2 → ℝ} (ha : ForceSplitting P S θL ψL)
    (hiii : ∀ m : ℕ, 1 ≤ m → ∀ k' : ℕ, k' ≤ k m →
      Planar.cnormST (Ico 0 S.Tstar) k' (Fields.forceThetaLayer P S θL ψL m)
          ≤ ENNReal.ofReal (N P N1 m ^ (-(1 / 2 : ℝ))) ∧
        ∀ i : Fin 2, Planar.cnormST (Ico 0 S.Tstar) k'
          (fun t x ↦ (Fields.forceULayer P S θL ψL m t x) i) ≤
            ENNReal.ofReal (N P N1 m ^ (-(1 / 2 : ℝ))))
    (hcurl : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
      Fields.forceOmegaLayer P S θL ψL m t x = curl2 (Fields.forceULayer P S θL ψL m t) x) :
    ForceNormBounds P N1 k S θL ψL := by
  have hS : Planar.IsTimeSlab (Ico 0 S.Tstar) :=
    Construction.Assembly.OwnedForces.isTimeSlab_Ico hT
  obtain ⟨htel, hfin, -, -, hsθb, hsEb, hsub, hbfin, hsL, hLfin⟩ := ha
  have htail := tsum_N_rpow_lt_top hP hN1
  refine ⟨htail, fun k' ↦ ?_⟩
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hk (k' + 1)
  have hfinθ : ∀ τ : ℝ, τ < S.Tstar → ∃ M : ℕ, ∀ m : ℕ, M < m → ∀ t ∈ Icc 0 τ, ∀ x : R2,
      Fields.forceThetaLayer P S θL ψL m t x = 0 := fun τ hτ ↦ by
    obtain ⟨M, hM⟩ := hfin τ hτ; exact ⟨M, fun m hm t ht x ↦ (hM m hm t ht x).1⟩
  have hfinE : ∀ τ : ℝ, τ < S.Tstar → ∃ M : ℕ, ∀ m : ℕ, M < m → ∀ t ∈ Icc 0 τ, ∀ x : R2,
      Fields.forceOmegaLayer P S θL ψL m t x = 0 := fun τ hτ ↦ by
    obtain ⟨M, hM⟩ := hfin τ hτ; exact ⟨M, fun m hm t ht x ↦ (hM m hm t ht x).2.1⟩
  have hfinu : ∀ i : Fin 2, ∀ τ : ℝ, τ < S.Tstar → ∃ M : ℕ, ∀ m : ℕ, M < m → ∀ t ∈ Icc 0 τ,
      ∀ x : R2, (Fields.forceULayer P S θL ψL m t x) i = 0 := fun i τ hτ ↦ by
    obtain ⟨M, hM⟩ := hfin τ hτ
    exact ⟨M, fun m hm t ht x ↦ by rw [(hM m hm t ht x).2.2]; rfl⟩
  refine ⟨⟨?_, fun i ↦ ?_⟩, ?_, fun i ↦ ?_, ?_, ?_⟩
  · exact cnormST_le_head_add_tail (fun t ht x ↦ (htel t ht x).1) hfinθ hsθb
      (fun m hm ↦ (hsL m hm).1) k' (fun m hm hk' ↦ (hiii m hm k' hk').1)
  · exact cnormST_le_head_add_tail (G := fun m t x ↦ (Fields.forceULayer P S θL ψL m t x) i)
      (fun t ht x ↦ (htel t ht x).2.2 i) (hfinu i) (hsub i) (fun m hm ↦ (hsL m hm).2.2 i) k'
      (fun m hm hk' ↦ (hiii m hm k' hk').2 i)
  · refine ENNReal.add_lt_top.mpr ⟨(hbfin k').1, ?_⟩
    exact tsum_head_lt_top hk k' (fun m hm ↦ (hLfin m hm k').1)
  · refine ENNReal.add_lt_top.mpr ⟨(hbfin k').2.2 i, ?_⟩
    exact tsum_head_lt_top hk k' (fun m hm ↦ (hLfin m hm k').2.2 i)
  · refine le_trans (cnormST_total_le (fun t ht x ↦ (htel t ht x).2.1) hfinE hsEb
      (fun m hm ↦ (hsL m hm).2.1) k') ?_
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    rw [← ENNReal.tsum_mul_left]
    have hsplit := split (c := fun m ↦ Planar.cnormST (Ico 0 S.Tstar) k'
        (Fields.forceOmegaLayer P S θL ψL m))
      (tail := fun m ↦ 2 * ENNReal.ofReal (N P N1 m ^ (-(1 / 2 : ℝ)))) (fun m ↦ k m < k' + 1)
      (fun m hm hkm ↦ ?_)
    · refine le_trans hsplit (add_le_add le_rfl (le_of_eq ?_))
      congr 1; funext m; by_cases hm : 1 ≤ m <;> simp [hm]
    · have hk' : k' + 1 ≤ k m := not_lt.mp hkm
      exact cnormST_curl2_le_two_mul hS (hsL m hm).2.2 (hcurl m hm) k'
        (fun i ↦ (hiii m hm (k' + 1) hk').2 i)
  · refine ENNReal.add_lt_top.mpr ⟨(hbfin k').2.1, ?_⟩
    exact head_lt_top (fun m ↦ k m < k' + 1) (M := M)
      (fun m hm ↦ not_lt.mpr (hM m hm)) (fun m hm ↦ (hLfin m hm k').2.1)

end ForceNormBoundsStatement

/-- Theorem 7.2 (b), from part (a), the cascade facts and Lemma 3.1 (d), for every readout in full
standing and layer fields in `LayersOf`. -/
theorem ForceNormBoundsStatement.proof (ha : ForceSplittingStatement) (hCF : CascadeFactsClosed)
    (h31d : RotatedBogovskiiStatement) : ForceNormBoundsStatement := by
  intro W A C P B ε N1 k S hStd θL ψL hL
  have hP : P.Admissible := hStd.budg.skel.admissible
  have hT : 0 < S.Tstar := LemmaS.LemmaSFacts.Tstar_pos hStd.budg.skel.facts
  have hN1 : 1 < N1 := one_lt_N1_of_nestingLarge hStd.budg.skel.valid hStd.nesting
  have hS : Planar.IsTimeSlab (Ico 0 S.Tstar) :=
    Construction.Assembly.OwnedForces.isTimeSlab_Ico hT
  have hlayer : ∀ m : ℕ, 1 ≤ m →
      (∀ k' : ℕ, k' ≤ k m →
        Planar.cnormST (Ico 0 S.Tstar) k' (Fields.forceThetaLayer P S θL ψL m)
            ≤ ENNReal.ofReal (N P N1 m ^ (-(1 / 2 : ℝ))) ∧
          ∀ i : Fin 2, Planar.cnormST (Ico 0 S.Tstar) k'
            (fun t x ↦ (Fields.forceULayer P S θL ψL m t x) i) ≤
              ENNReal.ofReal (N P N1 m ^ (-(1 / 2 : ℝ)))) ∧
      (∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
        Fields.forceOmegaLayer P S θL ψL m t x = curl2 (Fields.forceULayer P S θL ψL m t) x) := by
    intro m hm
    obtain ⟨L, Minv, ah, bh, Sc, Y, hSc, hpins, hY, hset, hθ, hψ⟩ := hL.2.2 m hm
    obtain ⟨hi, -, hiii⟩ :=
      hCF W A C P B ε N1 k S hStd θL ψL hL m hm L Minv ah bh Sc Y hSc hpins hY hset
    obtain ⟨-, -, -, -, -, -, -, hforces, howned⟩ := hi
    obtain ⟨⟨-, hsE, -, -⟩, ⟨-, hsupp⟩, ⟨-, -, hev⟩, hmean, -, -⟩ := hforces
    have hid := Assembly.ForceNormBoundsStatement.transport hθ hψ
      (fun t ht x ↦ ⟨(howned t ht x).1, (howned t ht x).2.1⟩)
    have hidθ : ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
        Fields.forceThetaLayer P S θL ψL m t x = Cascade.layerFTheta P N1 k S m L Y t x :=
      fun t ht x ↦ (hid t ht x).1
    have hidu : ∀ i : Fin 2, ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
        (Fields.forceULayer P S θL ψL m t x) i = (Cascade.layerFu P N1 k S m L Y t x) i :=
      fun i t ht x ↦ by rw [(hid t ht x).2.2]
    refine ⟨fun k' hk' ↦ ⟨?_, fun i ↦ ?_⟩, fun t ht x ↦ ?_⟩
    · rw [Planar.SubstNormBoundsStatement.e33_cnormST_congr hS hidθ k']
      exact le_trans le_self_add (hiii k' hk' 0)
    · rw [Planar.SubstNormBoundsStatement.e33_cnormST_congr hS (hidu i) k']
      exact le_trans le_add_self (hiii k' hk' i)
    · rw [(hid t ht x).2.1, (funext fun y ↦
          (hid t ht y).2.2 : Fields.forceULayer P S θL ψL m t = _)]
      exact Assembly.ForceNormBoundsStatement.curl h31d hP hsE (fun s hs ↦ (hsupp s hs).2) hev
        (fun s hs ↦ (hmean s hs).2) t ht x
  exact Assembly.ForceNormBoundsStatement.of_inputs hP hN1 hStd.kTendsto hT
      (ha W A C P B ε N1 k S hStd θL ψL hL)
    (fun m hm k' hk' ↦ (hlayer m hm).1 k' hk') (fun m hm ↦ (hlayer m hm).2)

end AffineCore.Assembly
