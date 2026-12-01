/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyTransverseNorms.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ActualNorms
public import Euler.Torus.Hierarchy.OscillatoryDerivativeEstimates
public import Euler.Torus.Hierarchy.PhysicalSupport
public import Euler.Torus.Hierarchy.TransverseCoframeRegularity
public import Euler.Torus.Hierarchy.TwistedSolves

/-!
# The weighted bound for the transverse solve, in the norms of the expansion

The selected solution `V` of the transverse equation `Vₜ + M V + κ ∂ₛ𝗽 = F`, `κ·V = 0`, and its
pressure `𝗽` are bounded by the source `F` in weighted norms.
`TorusEuler.HierarchyTwistedProfile.TransverseResult.norm_bound` gives
`‖V‖_[n],γ + freq ‖𝗽‖_[n],γ ≤ c ‖F‖_[n],γ` with an explicit `c`, if homogeneous solutions grow at
most like the weight `γ`. The source must vanish before `t₀` and outside a closed set of labels, and
the coefficients must be bounded. `TorusEuler.HierarchyTwistedProfile.physicalConstruct_oscSolve`
puts the bound into the recurrence between the levels, and `Euler.Torus.Hierarchy.TransverseBudgets`
uses that statement.

## Motivation

How large is the solution of the transverse equation `Vₜ + M V + κ ∂ₛ𝗽 = f`, `κ·V = 0`, with
zero initial value, and its pressure, in terms of the source `f`? Part (ii) of Lemma 5.3 of the
paper (estimate (5.21), Section 5.4) answers in the weighted norms:
`‖V‖_[n],γ + λ ‖𝗽‖_[n],γ ≤ C_n D^C ‖f‖_[n],γ`. This module proves the estimate for the solution
that the recursion selects at each level, with a constant that is written out in terms of bounds
for the coefficients, and states it as the line `osc ≤ K L · oscSource` of the recurrence between
the levels from which the bounds of Theorem 5.6 follow. In the proof of Theorem 1.1 these bounds
make the residual of each new approximate solution small.

## The idea

The plane perpendicular to `κ` depends on the label, so the equation is read in a fixed space
`U` of finite dimension through two fields of linear maps: a lift `J` and a pullback `R` with
`R J = Id`, `J R = Id - P_κ` and `∂ₜJ = M J`. Then `V = J v`, and `v` solves at each label and
phase the linear equation `vₜ = 𝒜 v + R f` with the generator `𝒜 = -2 R M J`, as in (5.18). Let
the source vanish before `t₀` and at the labels outside a closed set `S`, and let `γ` be a
positive weight on `[t₀, T]`. If every solution of the homogeneous equation at a label of `S`
satisfies `|y(v)|/γ(v) ≤ K |y(u)|/γ(u)` for `u ≤ v`, variation of constants bounds `v/γ` by
`K (T - t₀)` times the supremum of `R f/γ`. A derivative in label or phase of the equation adds
commutators with the derivatives of `𝒜`. If the weighted derivatives of positive order of `𝒜`
are at most `C` and `K (T - t₀) C ≤ Ccomm`, the bound holds at every order with a factor that
depends on `Ccomm` and on the order only. This is the mechanism of Lemma D.3. The pressure is
the phase primitive of mean zero of (5.16), `|κ|² ∂ₛ𝗽 = κ·f - 2 κ·M V`, so `λ 𝗽` is bounded by
the source and the velocity, as in (5.24).

For a parent, `U` is the plane perpendicular to the wave vector `k` at time zero, `J` is the
deformation restricted to this plane and `R` is the inverse deformation after the projection
off `κ`: the matrices `A_⊥` and `A_⊥^†` of the paper.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.transverseSolveNormConstant`: the constant of
  the estimate at order `n`, a polynomial in the duration, the stability constant `K`, the factor
  of `Ccomm` and the bounds `CJ`, `CR`, `CA`, `CB` of the lift, of the pullback and of the two
  coefficients of the pressure equation;
  `TorusEuler.HierarchyTwistedProfile.transverseVelocityWordConstant` is its part for the
  velocity.
* **family** `TorusEuler.HierarchyTwistedProfile.TransverseResult.norm_bound`: for a solution of
  the transverse equation with a source `F` of zero phase average that vanishes for `t < t₀` and
  at the labels outside a closed set `S`, `0 ≤ t₀ < T`, a weight `γ` that is positive and
  continuously differentiable on `[t₀, T]`, smooth `J` and `R` with the three identities above,
  bounds of order `n` for `J`, `R` and the two pressure coefficients, the stability with constant
  `K` at the labels of `S` and the commutator bound `K (T - t₀) C ≤ Ccomm`: the sum
  `‖V‖_[n],γ + freq ‖𝗽‖_[n],γ` is at most `‖F‖_[n],γ` times
  `transverseSolveNormConstant n (T - t₀) K Ccomm CJ CR CA CB`.
* **definition** `TorusEuler.HierarchyTwistedProfile.MeanCoefficients.transverseLift` and
  `TorusEuler.HierarchyTwistedProfile.MeanCoefficients.transversePullback`: the maps `J` and `R`
  of a parent.
* **family** `TorusEuler.HierarchyTwistedProfile.MeanCoefficients.transverseCoframe_data`: for
  the coefficient data of a parent with `κ = (D_a X)⁻ᵀ k` on `[t₀, T]`, these two maps are smooth
  on `[t₀, T] × ℝ³` and satisfy `∂ₜJ = M J`, `R J = Id`, `J R = Id - P_κ`, and `κ ≠ 0`.
* **family** `TorusEuler.HierarchyTwistedProfile.physicalConstruct_oscSolve`: for the expansion
  that the solvers over a parent build, with a leading pair and a switching term that vanish on
  the inactive region, and under the same hypotheses on the weight, the coefficients and the
  stability: if the constant above is at most `Krec * L`, then at order `n` and at each level
  `2 ≤ p ≤ P` the entry `osc` of the table of norms is at most `Krec * L` times the entry
  `oscSource`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.wordBound_of_amplitudeSeminorm` and
  `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm_le_of_wordBound`: the weighted norm of
  order `n` bounds every weighted derivative of order at most `n`, and a common bound `B` for
  these derivatives bounds the norm by `B` times the number of derivative words.

## Relations

The estimate for the forced equation in a fixed space is
`TorusEuler.oscillatoryVelocity_weightedWordBound`, and the estimate for the pressure is
`TorusEuler.oscillatoryPhasePressure_weightedWordBound`, both in
`Euler.Torus.Hierarchy.OscillatoryDerivativeEstimates`; `TransverseResult.norm_bound` applies them
to a solution `TorusEuler.HierarchyTwistedProfile.TransverseResult`
(`Euler.Torus.Hierarchy.TwistedSolves`). The norms are
`TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm` (`Euler.Torus.Hierarchy.ActualNorms`). The
smoothness of `J` and `R` is in `Euler.Torus.Hierarchy.TransverseCoframeRegularity`, and their
identities are `TorusEuler.LocalizedAmplitude.coframe_identities`. `physicalConstruct_oscSolve` is
`TransverseResult.norm_bound` for the source of level `p`, whose support is given by
`physicalConstruct_support_and_tail_on_inactive` (`Euler.Torus.Hierarchy.PhysicalSupport`).

`Euler.Torus.Hierarchy.TransverseBudgets` supplies the stability and the bounds for the
coefficients and concludes with `D ^ 20`
(`TorusEuler.HierarchyTwistedProfile.exists_physicalTransverseSolveBudget`). The entry bounded
here is the clause `oscSolve` of `TorusEuler.HierarchyNormRecurrence`
(`Euler.Torus.Hierarchy.LevelBounds`). `Euler.Torus.Paper.HierarchyInverse` uses
`TransverseResult.norm_bound` for Lemma 5.3 in the form of the paper.

## What stays open

The stability of the homogeneous equation at the labels of `S`, the bound for the derivatives of
the generator and the four coefficient bounds are hypotheses;
`Euler.Torus.Hierarchy.TransverseBudgets` proves them for a parent. The level `p = 1` is not
covered: the leading wave is not obtained from a transverse solve, and its size is the estimate
(5.22) of the paper, proved elsewhere. The norms are supremum norms; no Hölder norm of the
oscillations is estimated.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

section WordNorm

variable {T : ℝ} {k : Vec3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual measured source controls every normalized derivative word: for a twisted profile
`f`, a weight `γ` that is continuous and positive on `[t₀, T]` and every order `n`, each weighted
derivative of order at most `n` of `f/γ`, at every time of `[t₀, T]`, has norm at most
`‖f‖_[n],γ`. This turns the norm of a source into the pointwise form in which the estimates of
the transverse equation are stated. Each derivative is one term of the sum that defines the
norm. -/
theorem wordBound_of_amplitudeSeminorm
    (hT : 0 < T) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) {γ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (ℓ h : ℝ) (n : ℕ) (f : HierarchyTwistedProfile T k E) :
    HierarchyRelayWordBound ℓ h n (amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos f)
      (weightedSlices (Icc t₀ T) (fun t => (γ t)⁻¹) f) := by
  obtain ⟨B, hb⟩ := inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hγ hpos
  rw [amplitudeSeminorm_apply]
  exact hierarchyRelayWordBound_of_finiteNorm fun w _ =>
    hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h False w f (Icc_subset_Icc_left ht₀) _ hb

/-- Bound the exact sum of derivative seminorms by a common word bound: if every weighted
derivative of order at most `n` of `f/γ` has norm at most `B` on `[t₀, T]`, then `‖f‖_[n],γ` is at
most `B` times the number of sorted derivative words of order at most `n`. This is the converse
of `wordBound_of_amplitudeSeminorm`, up to that number, and it returns the pointwise estimates of
the transverse equation to the norms of the expansion. -/
theorem amplitudeSeminorm_le_of_wordBound
    (hT : 0 < T) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) {γ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    {ℓ h B : ℝ} {n : ℕ} {f : HierarchyTwistedProfile T k E}
    (hB : HierarchyRelayWordBound ℓ h n B (weightedSlices (Icc t₀ T) (fun t => (γ t)⁻¹) f)) :
    amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos f ≤
      (hierarchyAdmissibleWords (Fin 4) n).card * B := by
  rw [amplitudeSeminorm_apply]
  exact hB.finiteNorm_le

/-- Multiplying the output by the carrier before measuring its words
bounds the carrier-weighted seminorm of the original output. -/
theorem freq_mul_amplitudeSeminorm_le_of_wordBound
    (hT : 0 < T) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) {γ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    {ℓ h B freq : ℝ} {n : ℕ} {f : HierarchyTwistedProfile T k E}
    (hfreq : 0 ≤ freq)
    (hB : HierarchyRelayWordBound ℓ h n B
      (fun (t : Icc t₀ T) p => (γ t)⁻¹ • freq • f.val.val.val (t, p))) :
    freq * amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos f ≤
      (hierarchyAdmissibleWords (Fin 4) n).card * B := by
  have hb : HierarchyRelayWordBound ℓ h n B
      (weightedSlices (Icc t₀ T) (fun t => (γ t)⁻¹) (freq • f)) := hB
  have h := amplitudeSeminorm_le_of_wordBound hT ht₀ htT hγ hpos hb
  rwa [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hfreq] at h

end WordNorm

section SelectedSolve

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)

/-- The per-word velocity constant from the fixed-plane solve and the two coframes. -/
def transverseVelocityWordConstant (n : ℕ) (duration K Ccomm CJ CR : ℝ) : ℝ :=
  (2 : ℝ) ^ n * CJ * (linearODEWordFactor Ccomm n * (K * (duration * ((2 : ℝ) ^ n * CR))))

/-- The selected oscillatory inverse constant in the sum of velocity and
carrier-weighted pressure seminorms. With `V` the constant `transverseVelocityWordConstant` of
the velocity and `count` the number of sorted derivative words of order at most `n`, it is
`count * (V + 2 * count * (2 ^ n * CA * V + 2 ^ n * CB))`. The first term bounds the velocity;
the second bounds the frequency times the pressure, through the two coefficients of the
pressure equation (5.16) with bounds `CA` and `CB`. It is the constant `C_n D^C` of the estimate
(5.21) of the paper before the bounds for a parent are inserted;
`transverseSolveNormConstant_scaled_le` then gives `D ^ 20`. -/
def transverseSolveNormConstant (n : ℕ) (duration K Ccomm CJ CR CA CB : ℝ) : ℝ :=
  let V := transverseVelocityWordConstant n duration K Ccomm CJ CR
  let count : ℝ := (hierarchyAdmissibleWords (Fin 4) n).card
  count * (V + 2 * (count * ((2 : ℝ) ^ n * CA * V + (2 : ℝ) ^ n * CB)))

private theorem contDiff_pressureCoefficients {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {M : P → Vec3 →L[ℝ] Vec3} {κ : P → Vec3}
    (hM : ContDiff ℝ ∞ M) (hκ : ContDiff ℝ ∞ κ) (hn : ∀ p, κ p ≠ 0) :
    ContDiff ℝ ∞ (fun p => hierarchyRelayPressureAmplitudeCoefficient (M p) (κ p)) ∧
      ContDiff ℝ ∞ (fun p => hierarchyRelayPressureSourceCoefficient (κ p)) := by
  let L : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ := innerSL ℝ
  have hL : ContDiff ℝ ∞ (fun p => L (κ p)) := L.contDiff.comp hκ
  have hInv : ContDiff ℝ ∞ (fun p => (‖κ p‖ ^ 2)⁻¹) :=
    (hκ.norm_sq ℝ).inv fun p => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn p))
  exact ⟨((contDiff_const (c := (-2 : ℝ))).mul hInv).smul (hL.clm_comp hM), hInv.smul hL⟩

set_option maxHeartbeats 1800000 in
/-- The actual selected velocity and pressure satisfy the quantitative
inverse estimate in the measured active-slab seminorm. The positive
coefficient-word bound enters only through its dimensionless budget. In detail: let `r` be a
solution of the transverse equation with source `F`, where `F` has zero phase average and
vanishes for `t < t₀` and at the labels outside a closed set `S`, `0 ≤ t₀ < T`. Let `γ` be
positive on `[t₀, T]` with a continuous derivative. Let `J` and `R` be smooth fields of linear
maps on `[t₀, T] × ℝ³`, into and from a space `U` of finite dimension, with `∂ₜJ = M J`,
`R J = Id` and `J R = Id - P_κ`, and let `κ` not vanish. Let the weighted derivatives of order at
most `n` of `J`, of `R` and of the two coefficients of the pressure equation, with `κ` divided
by `freq > 0`, be at most `CJ`, `CR`, `CA`, `CB`. Assume that at every label of `S` each solution
`y` of the homogeneous equation `yₜ = 𝒜 y`, `𝒜 = -2 R M J`, satisfies
`|y v| / γ v ≤ K * (|y u| / γ u)` for `t₀ ≤ u ≤ v ≤ T`, and that the weighted derivatives of
positive order at most `n` of `𝒜` are at most `C` there, with `K * (T - t₀) * C ≤ Ccomm`. Then
`‖V‖_[n],γ + freq * ‖𝗽‖_[n],γ` is at most
`transverseSolveNormConstant n (T - t₀) K Ccomm CJ CR CA CB` times `‖F‖_[n],γ`. This is part (ii)
of Lemma 5.3 of the paper with the constant written out; the bound for the correctors of each
level and the statement in the paper's form are obtained from it. The proof shows that the
velocity vanishes at `t₀`, applies the weighted estimate for the forced equation in the space
`U` to get the velocity, and the estimate for the phase primitive to get the pressure. -/
theorem TransverseResult.norm_bound
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {hT : 0 < T} {G M : MP} {κ F : VP} (r : TransverseResult hT G M κ F)
    (d : TransverseCoefficients M κ)
    (hFavg : (twistedHierarchyOperators hT G M κ).average F = 0) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ < T)
    {S : Set Vec3} (hS : IsClosed S)
    (hF : ∀ t ∈ Icc 0 T, ∀ a s, t < t₀ ∨ a ∉ S → F.val.val.val (t, a, s) = 0)
    {γ dγ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc t₀ T))
    (hγ₀ : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγt : ∀ t ∈ Icc t₀ T, HasDerivWithinAt γ (dγ t) (Icc t₀ T) t)
    (hdγ : ContinuousOn dγ (Icc t₀ T))
    {J : ℝ → Vec3 → U →L[ℝ] Vec3} {R : ℝ → Vec3 → Vec3 →L[ℝ] U}
    (hJ : ContDiffOn ℝ ∞ (Function.uncurry J) (Icc t₀ T ×ˢ univ))
    (hR : ContDiffOn ℝ ∞ (Function.uncurry R) (Icc t₀ T ×ˢ univ))
    (hJt : ∀ a t, t ∈ Icc t₀ T →
      HasDerivWithinAt (fun u => J u a) ((d.strain t a).comp (J t a)) (Icc t₀ T) t)
    (hRJ : ∀ a t, t ∈ Icc t₀ T → (R t a).comp (J t a) = .id ℝ U)
    (hJR : ∀ a t, t ∈ Icc t₀ T →
      (J t a).comp (R t a) = oscillatoryTransverseProjection (d.covector t a))
    {ℓ h freq K C Ccomm CJ CR CA CB : ℝ} {n : ℕ}
    (hfreq : 0 < freq) (hK : 0 ≤ K) (hC : 0 ≤ C) (hbudget : K * (T - t₀) * C ≤ Ccomm)
    (hκne : ∀ a t, t ∈ Icc t₀ T → d.covector t a ≠ 0)
    (hJB : HierarchyRelayWordBound ℓ h n CJ (fun (t : Icc t₀ T) p => J t p.1))
    (hRB : HierarchyRelayWordBound ℓ h n CR (fun (t : Icc t₀ T) p => R t p.1))
    (hCAB : HierarchyRelayWordBound ℓ h n CA (fun (t : Icc t₀ T) p =>
      hierarchyRelayPressureAmplitudeCoefficient (d.strain t p.1) (freq⁻¹ • d.covector t p.1)))
    (hCBB : HierarchyRelayWordBound ℓ h n CB (fun (t : Icc t₀ T) p =>
      hierarchyRelayPressureSourceCoefficient (freq⁻¹ • d.covector t p.1))) :
    let A (t : ℝ) (p : Vec3 × ℝ) := fixedTransverseGenerator (d.strain t p.1) (J t p.1) (R t p.1)
    let Wv := amplitudeSeminorm (E := Vec3) (k := k) False ℓ h n hT ht₀ htT.le γ hγ hγ₀
    let Wp := amplitudeSeminorm (E := ℝ) (k := k) False ℓ h n hT ht₀ htT.le γ hγ hγ₀
    (∀ p : Vec3 × ℝ, p.1 ∈ S → ∀ y : ℝ → U,
      (∀ u ∈ Icc t₀ T, HasDerivWithinAt y (A u p (y u)) (Icc t₀ T) u) →
      ∀ u ∈ Icc t₀ T, ∀ v ∈ Icc u T, ‖y v‖ / γ v ≤ K * (‖y u‖ / γ u)) →
    (∀ w ∈ hierarchyAdmissibleWords (Fin 4) n, w ≠ [] → ∀ p : Vec3 × ℝ, p.1 ∈ S →
      ∀ t ∈ Icc t₀ T, ‖phaseOperatorWord (hierarchyMixedDirection ℓ h) w (A t) p‖ ≤ C) →
    Wv r.output.V + freq * Wp r.output.p ≤
      transverseSolveNormConstant n (T - t₀) K Ccomm CJ CR CA CB * Wv F := by
  let I := Icc t₀ T
  let V (t : ℝ) (p : Vec3 × ℝ) := r.output.V.val.val.val (t,p)
  let Q (t : ℝ) (p : Vec3 × ℝ) := r.output.p.val.val.val (t,p)
  let f (t : ℝ) (p : Vec3 × ℝ) := F.val.val.val (t,p)
  let q (t : ℝ) (p : Vec3 × ℝ) := deriv (fun s => Q t (p.1,s)) p.2
  let κn (t : ℝ) (a : Vec3) := freq⁻¹ • d.covector t a
  let Wv := amplitudeSeminorm (E := Vec3) (k := k) False ℓ h n hT ht₀ htT.le γ hγ hγ₀
  let H := Wv F
  let VC := transverseVelocityWordConstant n (T - t₀) K Ccomm CJ CR
  let PC := 2 * ((hierarchyAdmissibleWords (Fin 4) n).card *
    ((2 : ℝ) ^ n * CA * VC + (2 : ℝ) ^ n * CB))
  have hI : I ⊆ Icc 0 T := Icc_subset_Icc_left ht₀
  have hS' : IsClosed (S ×ˢ (univ : Set ℝ)) := hS.prod isClosed_univ
  dsimp only
  intro hStable hCoeff
  have hvS : ContDiffOn ℝ ∞ (Function.uncurry V) (I ×ˢ univ) :=
    (HierarchySmoothProfile.smooth r.output.V.val.val).mono (prod_mono hI le_rfl)
  have hfS : ContDiffOn ℝ ∞ (Function.uncurry f) (I ×ˢ univ) :=
    (HierarchySmoothProfile.smooth F.val.val).mono (prod_mono hI le_rfl)
  have hMc := d.strain_smooth.mono (prod_mono hI (Subset.rfl : (univ : Set Vec3) ⊆ univ))
  -- the velocity vanishes at `t₀`: initial condition if `t₀ = 0`, support of the source otherwise
  have hzeroV : V t₀ = 0 := by
    funext p
    rcases ht₀.eq_or_lt with h0 | h0
    · exact (congrArg (fun t : ℝ => V t p) h0).symm.trans (r.velocity_initial p.1 p.2)
    · have hz := r.inactive t₀ S hF
      have hz' : EqOn r.output.V.val.val.val 0 (hierarchyInactiveRegion T t₀ S) :=
        fun x hx => (hz x.1 hx.1.1 x.2.1 x.2.2 hx.2).1
      exact HierarchySmoothProfile.eq_zero_at_activation r.output.V.val.val h0 htT.le hz' p.1 p.2
  -- the equation of the velocity on `[t₀, T]`, and its constraint `κ·V = 0`
  have hvEq (p : Vec3 × ℝ) (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (fun u => V u p) (f t p - d.strain t p.1 (V t p) -
        q t p • d.covector t p.1) I t := by
    have he := (r.velocity_equation t (hI ht) p.1 p.2).mono hI
    rw [d.strain_value _ ⟨hI ht, mem_univ _⟩, d.covector_value _ ⟨hI ht, mem_univ _⟩] at he
    exact he
  have hvκ (p : Vec3 × ℝ) (t : ℝ) (ht : t ∈ I) :
      ⟪d.covector t p.1, V t p⟫_ℝ = 0 := by
    have he := r.transverse t (hI ht) p.1 p.2
    rwa [d.covector_value _ ⟨hI ht, mem_univ _⟩] at he
  have hfOff (p : Vec3 × ℝ) (hp : p ∉ S ×ˢ (univ : Set ℝ)) (t : ℝ) (ht : t ∈ I) : f t p = 0 :=
    hF t (hI ht) p.1 p.2 (Or.inr fun ha => hp ⟨ha, mem_univ _⟩)
  have hFB : HierarchyRelayWordBound ℓ h n H (fun (t : I) p => (γ t)⁻¹ • f t p) :=
    wordBound_of_amplitudeSeminorm hT ht₀ htT.le hγ hγ₀ ℓ h n F
  -- the weighted bound for the velocity, from the estimate for the forced equation in `U`
  have hvB' := oscillatoryVelocity_weightedWordBound
    (J := J) (R := R) (M := d.strain) (κ := d.covector) (V := V) (f := f) (q := q)
    (S := S ×ˢ (univ : Set ℝ)) n htT hK hC hbudget hS' hJ hR hMc hfS hvS hzeroV
    hJt hRJ hJR hvEq hvκ hfOff hγ₀ hγt hdγ hJB hRB hFB
    (fun p hp => hStable p hp.1) (fun w hw hn p hp => hCoeff w hw hn p hp.1)
  have hvB : HierarchyRelayWordBound ℓ h n (VC * H) (fun (t : I) p => (γ t)⁻¹ • V t p) := by
    convert hvB' using 1
    unfold VC transverseVelocityWordConstant
    ring
  have hVnorm := amplitudeSeminorm_le_of_wordBound hT ht₀ htT.le hγ hγ₀
    (f := r.output.V) hvB
  -- the two coefficients of the pressure equation (5.16) are smooth
  let pA (t : I) (p : Vec3 × ℝ) :=
    hierarchyRelayPressureAmplitudeCoefficient (d.strain t p.1) (κn t p.1)
  let pB (t : I) (p : Vec3 × ℝ) := hierarchyRelayPressureSourceCoefficient (κn t p.1)
  have hCs (t : I) : ContDiff ℝ ∞ (pA t) ∧ ContDiff ℝ ∞ (pB t) := by
    have hms : ContDiff ℝ ∞ (d.strain t) := contDiffOn_univ.mp
      (hMc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property, mem_univ _⟩))
    have hks : ContDiff ℝ ∞ (d.covector t) := contDiffOn_univ.mp
      (d.covector_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ _ => ⟨hI t.property, mem_univ _⟩))
    exact contDiff_pressureCoefficients (hms.comp contDiff_fst) ((hks.comp contDiff_fst).const_smul _)
      (fun p => smul_ne_zero (inv_ne_zero hfreq.ne') (hκne p.1 t t.property))
  have hFslice (t : I) : ContDiff ℝ ∞ (f t) := HierarchySmoothProfile.contDiff_labelPhase_slice F.val.val (hI t.property)
  have hVslice (t : I) : ContDiff ℝ ∞ (V t) :=
    HierarchySmoothProfile.contDiff_labelPhase_slice r.output.V.val.val (hI t.property)
  have hVmean (t : I) (a : Vec3) : phaseMean (fun s => V t (a,s)) = 0 := by
    have he := congrArg (fun v : VP => v.val.val.val (t,a,0)) r.output.average_V
    change (HierarchySmoothProfile.profilePhaseAverage hT r.output.V.val.val).val (t,a,0) = 0 at he
    rwa [HierarchySmoothProfile.profilePhaseAverage_apply hT _ ⟨hI t.property, mem_univ _⟩] at he
  have hFmean (t : I) (a : Vec3) : phaseMean (fun s => f t (a,s)) = 0 := by
    have he := congrArg (fun v : VP => v.val.val.val (t,a,0)) hFavg
    change (HierarchySmoothProfile.profilePhaseAverage hT F.val.val).val (t,a,0) = 0 at he
    rwa [HierarchySmoothProfile.profilePhaseAverage_apply hT _ ⟨hI t.property, mem_univ _⟩] at he
  -- the weighted bound for the frequency times the pressure, a phase primitive of mean zero
  have hpB := oscillatoryPhasePressure_weightedWordBound
    (T := I) (M := fun t => d.strain t) (κ := fun t => κn t) (V := fun t => V t) (f := fun t => f t)
    (g := fun t => γ t) hfreq hVslice hFslice (fun t a => HierarchyPeriodicProfile.phasePeriodic r.output.V.val t a)
    (fun t a => HierarchyPeriodicProfile.phasePeriodic F.val t a) hVmean hFmean (fun t => (hCs t).1) (fun t => (hCs t).2)
    hCAB hCBB hvB hFB
  have hPressureEq (t : I) (p : Vec3 × ℝ) :
      Q t p = oscillatoryPhasePressure (d.strain t p.1) (freq • κn t p.1)
        (fun s => f t (p.1,s)) (fun s => V t (p.1,s)) p.2 := by
    have hq := r.pressure_value t (hI t.property) p.1 p.2
    rw [d.strain_value _ ⟨hI t.property, mem_univ _⟩, d.covector_value _ ⟨hI t.property, mem_univ _⟩] at hq
    simpa only [κn, smul_smul, mul_inv_cancel₀ hfreq.ne', one_smul] using hq
  have hpB' : HierarchyRelayWordBound ℓ h n (PC * H)
      (fun (t : I) p => (γ t)⁻¹ • freq • Q t p) := by
    convert hpB using 1
    · unfold PC
      ring
    · funext t p
      rw [hPressureEq]
  have hnormP := freq_mul_amplitudeSeminorm_le_of_wordBound hT ht₀ htT.le hγ hγ₀
    (f := r.output.p) hfreq.le hpB'
  -- add the bounds for the velocity and for the pressure
  refine (add_le_add hVnorm hnormP).trans_eq ?_
  unfold transverseSolveNormConstant
  dsimp only [VC, PC, H, Wv]
  ring

end SelectedSolve

section PhysicalCoframe

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)
local notation "Plane" => transversePlane k

/-- The parent deformation lifts the fixed launch plane into the moving
transverse plane: at time `t` and label `a` it is the deformation `D_a X(t, a)` restricted to the
plane perpendicular to `k`. Its image is the plane perpendicular to `κ(t, a)`. This is the
matrix `A_⊥` of Section 5.4 of the paper, without a choice of basis of the plane; a transverse
velocity is written `V = A_⊥ v` with it. -/
noncomputable def MeanCoefficients.transverseLift {G M : MP} (d : MeanCoefficients G M)
    (t : ℝ) (a : Vec3) : Plane →L[ℝ] Vec3 :=
  LocalizedAmplitude.coframeLift k (d.deformation (t, toUnitTorus a))

/-- The inverse parent deformation reads the coordinates of the transverse
projection in the fixed launch plane: at time `t` and label `a` it projects a vector off
`κ(t, a)` and applies the inverse deformation, which lands in the plane perpendicular to `k`.
This is the matrix `A_⊥^†` of Section 5.4 of the paper; it gives the coordinates `v = A_⊥^† V` of a
transverse velocity and the source `ψ = A_⊥^† f` of the coordinate equation (5.18). -/
noncomputable def MeanCoefficients.transversePullback {G M : MP} (d : MeanCoefficients G M)
    (t : ℝ) (a : Vec3) : Vec3 →L[ℝ] Plane :=
  LocalizedAmplitude.coframePullback k (d.inverse (t, toUnitTorus a))

set_option maxHeartbeats 900000 in
/-- The actual coframes from the parent hypotheses satisfy the two projection
identities and the time equation used by the fixed-plane inverse. In detail: for the coefficient
data `d` and `osc` of a parent, `0 ≤ t₀`, and a wave vector with
`κ(t, a) = (D_a X(t, a))⁻ᵀ k` on `[t₀, T]`, the lift `J = d.transverseLift` and the pullback
`R = d.transversePullback` are smooth on `[t₀, T] × ℝ³`, and for every label and every time of
`[t₀, T]`: `∂ₜJ = M J`, `R J = Id` on the fixed plane, `J R = Id - P_κ`, and `κ ≠ 0`. These are
the facts `∂ₜA_⊥ = M A_⊥`, `A_⊥^† A_⊥ = Id` and `A_⊥ A_⊥^† = Id - P_κ` that the paper uses to pass
to the coordinate equation (5.18); `physicalConstruct_oscSolve` and the growth bound of
`Euler.Torus.Hierarchy.TransverseBudgets` start from them. The proof takes the time equation
from the equation of the deformation and the two identities from the fact that the deformation
and its inverse are inverse to each other. -/
theorem MeanCoefficients.transverseCoframe_data
    {G M : MP} {κ : VP} (d : MeanCoefficients G M) (osc : TransverseCoefficients M κ)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hκ : ∀ a t, t ∈ Icc t₀ T → osc.covector t a = (d.inverse (t, toUnitTorus a)).adjoint k) :
    let J := d.transverseLift
    let R := d.transversePullback
    ContDiffOn ℝ ∞ (Function.uncurry J) (Icc t₀ T ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry R) (Icc t₀ T ×ˢ univ) ∧
      (∀ a t, t ∈ Icc t₀ T →
        HasDerivWithinAt (fun u => J u a) ((osc.strain t a).comp (J t a)) (Icc t₀ T) t) ∧
      (∀ a t, t ∈ Icc t₀ T → (R t a).comp (J t a) = ContinuousLinearMap.id ℝ Plane) ∧
      (∀ a t, t ∈ Icc t₀ T →
        (J t a).comp (R t a) = oscillatoryTransverseProjection (osc.covector t a)) ∧
      ∀ a t, t ∈ Icc t₀ T → osc.covector t a ≠ 0 := by
  let I := Icc t₀ T
  let S := I ×ˢ (univ : Set Vec3)
  let F (p : ℝ × Vec3) := d.deformation (p.1, toUnitTorus p.2)
  let G' (p : ℝ × Vec3) := d.inverse (p.1, toUnitTorus p.2)
  have hI : I ⊆ Icc 0 T := Icc_subset_Icc_left ht₀
  have hFc : ContDiffOn ℝ ∞ F S := d.deformation_smooth.mono (prod_mono hI le_rfl)
  have hGc : ContDiffOn ℝ ∞ G' S := by
    have hi : ContDiffOn ℝ ∞ (fun p : ℝ × Vec3 => (p.1,p.2,(0 : ℝ))) S :=
      contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const)
    refine ((HierarchySmoothProfile.smooth G.val.val).comp hi
      (fun p hp => ⟨hI hp.1, mem_univ _⟩)).congr ?_
    intro p hp
    exact (d.inverse_value (p.1,p.2,0) ⟨hI hp.1, mem_univ _⟩).symm
  have hn (a : Vec3) (t : ℝ) (ht : t ∈ I) : osc.covector t a ≠ 0 := by
    have hc := osc.covector_ne_zero t (hI ht) a
    rwa [osc.covector_value (t,a,0) ⟨hI ht, mem_univ _⟩] at hc
  refine ⟨LocalizedAmplitude.contDiffOn_coframeLift k hFc,
    LocalizedAmplitude.contDiffOn_coframePullback k hGc
      (fun p hp => (hκ p.2 p.1 hp.1) ▸ hn p.2 p.1 hp.1),
    ?_, ?_, ?_, hn⟩
  · intro a t ht
    have hx : (t,a,(0 : ℝ)) ∈ hierarchyProfileSlab T := ⟨hI ht, mem_univ _⟩
    have hs : d.strain (t,toUnitTorus a) = osc.strain t a :=
      (d.strain_value _ hx).symm.trans (osc.strain_value _ hx)
    have hd := (d.deformation_equation (toUnitTorus a) t (hI ht)).mono hI
    rw [hs] at hd
    exact LocalizedAmplitude.coframeLift_hasDerivWithinAt k
      (F := fun u => d.deformation (u,toUnitTorus a)) (M := fun u => osc.strain u a)
      (I := I) (t := t) hd
  · intro a t ht
    exact (LocalizedAmplitude.coframe_identities k (d.inverse_left (toUnitTorus a) t (hI ht))
      (d.inverse_right (toUnitTorus a) t (hI ht))).1
  · intro a t ht
    rw [hκ a t ht]
    exact (LocalizedAmplitude.coframe_identities k (d.inverse_left (toUnitTorus a) t (hI ht))
      (d.inverse_right (toUnitTorus a) t (hI ht))).2

set_option maxHeartbeats 1600000 in
/-- The `oscSolve` inequality for each order and correction level of the
actual selected physical hierarchy. The budget compares the explicit
coefficient estimate with the constant used in the norm recurrence. In detail: let the expansion
of depth `P ≥ 1` be built by the solvers over a parent on `[0, T]`, `T ≤ 1`, with coefficient
data `mean` and `osc`, from a leading pair and a switching term that vanish on the inactive
region (`t < t₀`, or label outside the closed set `S`), `0 ≤ t₀ < T`. Let `γ` be positive on
`[t₀, T]` with a continuous derivative, let `κ = (D_a X)⁻ᵀ k` on `[t₀, T]`, and let the bounds
`CJ`, `CR`, `CA`, `CB`, the stability with constant `K` and the commutator bound with `C` and
`Ccomm` hold as in `TransverseResult.norm_bound`, for the lift and the pullback of the parent.
If `transverseSolveNormConstant n (T - t₀) K Ccomm CJ CR CA CB ≤ Krec * L`, then for every level
`2 ≤ p ≤ P` the entry `osc n p` of the table of norms, which is
`‖V_p‖_[n],γ + freq * ‖𝗽_p‖_[n],γ`, is at most `Krec * L` times the entry `oscSource n p`, the
norm `‖·‖_[n],γ` of the source of the transverse equation of level `p`. This is the clause
`oscSolve` of the recurrence between the levels. The proof identifies `V_p` and `𝗽_p` with the
selected transverse solution of that source, takes the support of the source from
`physicalConstruct_support_and_tail_on_inactive`, and applies `TransverseResult.norm_bound`. -/
theorem physicalConstruct_oscSolve
    (hT : 0 < T) (hT₁ : T ≤ 1) (G M : MP) (κ : VP)
    (mean : MeanCoefficients G M) (osc : TransverseCoefficients M κ)
    {P p : ℕ} (hP : 1 ≤ P) (hp : p ∈ Finset.Icc 2 P)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ < T) {S : Set Vec3} (hS : IsClosed S)
    (completionSwitch parentResidual : VP)
    (hR : (twistedHierarchyOperators hT G M κ).average parentResidual = parentResidual)
    (leading : HierarchyTransverseOutput (twistedHierarchyOperators hT G M κ))
    (hLeadingV : EqOn leading.V.val.val.val 0 (hierarchyInactiveRegion T t₀ S))
    (hLeadingp : EqOn leading.p.val.val.val 0 (hierarchyInactiveRegion T t₀ S))
    (hSwitch : EqOn completionSwitch.val.val.val 0 (hierarchyInactiveRegion T t₀ S))
    (hκ : ∀ a t, t ∈ Icc t₀ T →
      osc.covector t a = (mean.inverse (t, toUnitTorus a)).adjoint k)
    {γ dγ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc t₀ T))
    (hγ₀ : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγt : ∀ t ∈ Icc t₀ T, HasDerivWithinAt γ (dγ t) (Icc t₀ T) t)
    (hdγ : ContinuousOn dγ (Icc t₀ T))
    {ℓ h freq K C Ccomm CJ CR CA CB Krec L : ℝ} {n : ℕ}
    (hfreq : 0 < freq) (hK : 0 ≤ K) (hC : 0 ≤ C) (hbudget : K * (T - t₀) * C ≤ Ccomm)
    (hNumerical : transverseSolveNormConstant n (T - t₀) K Ccomm CJ CR CA CB ≤ Krec * L)
    (hJB : HierarchyRelayWordBound ℓ h n CJ (fun (t : Icc t₀ T) u => mean.transverseLift t u.1))
    (hRB : HierarchyRelayWordBound ℓ h n CR (fun (t : Icc t₀ T) u => mean.transversePullback t u.1))
    (hCAB : HierarchyRelayWordBound ℓ h n CA (fun (t : Icc t₀ T) u =>
      hierarchyRelayPressureAmplitudeCoefficient (osc.strain t u.1) (freq⁻¹ • osc.covector t u.1)))
    (hCBB : HierarchyRelayWordBound ℓ h n CB (fun (t : Icc t₀ T) u =>
      hierarchyRelayPressureSourceCoefficient (freq⁻¹ • osc.covector t u.1))) :
    let A := twistedHierarchyOperators hT G M κ
    let u := (physicalSolvers hT hT₁ G M κ mean osc).construct P completionSwitch parentResidual hR leading
    let s := actualMeasuredLevels A u P completionSwitch parentResidual freq hfreq.le
      ℓ h hT ht₀ htT.le γ hγ hγ₀
    let Af (t : ℝ) (q : Vec3 × ℝ) :=
      fixedTransverseGenerator (osc.strain t q.1) (mean.transverseLift t q.1) (mean.transversePullback t q.1)
    (∀ q : Vec3 × ℝ, q.1 ∈ S → ∀ y : ℝ → Plane,
      (∀ t ∈ Icc t₀ T, HasDerivWithinAt y (Af t q (y t)) (Icc t₀ T) t) →
      ∀ t ∈ Icc t₀ T, ∀ v ∈ Icc t T, ‖y v‖ / γ v ≤ K * (‖y t‖ / γ t)) →
    (∀ w ∈ hierarchyAdmissibleWords (Fin 4) n, w ≠ [] → ∀ q : Vec3 × ℝ, q.1 ∈ S →
      ∀ t ∈ Icc t₀ T, ‖phaseOperatorWord (hierarchyMixedDirection ℓ h) w (Af t) q‖ ≤ C) →
    s.osc n p ≤ Krec * L * s.oscSource n p := by
  let solvers := physicalSolvers hT hT₁ G M κ mean osc
  let A := twistedHierarchyOperators hT G M κ
  let u := solvers.construct P completionSwitch parentResidual hR leading
  let H := A.sourceBeforeMean u P completionSwitch p
  let f := -(H - A.average H) - hierarchyAdvectionAtLevel P 1 p (A.meanPhaseProduct u)
  let W := amplitudeSeminorm (E := Vec3) (k := k) False ℓ h n hT ht₀ htT.le γ hγ hγ₀
  let Q := amplitudeSeminorm (E := ℝ) (k := k) False ℓ h n hT ht₀ htT.le γ hγ hγ₀
  dsimp only
  intro hStable hCoeff
  obtain ⟨hf, hv, hq⟩ := solvers.construct_transverse_selected hp completionSwitch parentResidual hR leading
  let r := solveTransverse hT G M κ osc f hf
  have hv' : u.V p = r.output.V := hv
  have hq' : u.p p = r.output.p := hq
  obtain ⟨_, hs, _⟩ := physicalConstruct_support_and_tail_on_inactive
    hT hT₁ hS G M κ mean osc hP completionSwitch parentResidual hR leading hLeadingV hLeadingp hSwitch
  have hfs : ∀ t ∈ Icc 0 T, ∀ a s, t < t₀ ∨ a ∉ S → f.val.val.val (t,a,s) = 0 := by
    intro t ht a s hInactive
    exact (hs p hp) (x := (t,a,s)) ⟨⟨ht, mem_univ _⟩, hInactive⟩
  obtain ⟨hJ, hR', hJt, hRJ, hJR, hn⟩ := mean.transverseCoframe_data osc ht₀ hκ
  have hnorm := r.norm_bound osc hf ht₀ htT hS hfs hγ hγ₀ hγt hdγ hJ hR' hJt hRJ hJR
    hfreq hK hC hbudget hn hJB hRB hCAB hCBB hStable hCoeff
  have hp₁ : p ≠ 1 := by have := (Finset.mem_Icc.mp hp).1; omega
  change W (u.V p) + freq * Q (u.p p) ≤ Krec * L * (if p = 1 then 0 else W f)
  rw [hv', hq', ite_eq_right hp₁]
  exact hnorm.trans (mul_le_mul_of_nonneg_right hNumerical (apply_nonneg W f))

end PhysicalCoframe

end TorusEuler.HierarchyTwistedProfile
