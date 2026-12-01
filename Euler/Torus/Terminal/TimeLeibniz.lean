/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalTimeLeibniz.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.TimeJetNorms

/-!
# The Leibniz rule in time for profiles, and product estimates in the norms `J_q`

A product estimate for profiles holds with the same constant in the norms that add the time
derivatives with the weights `Tⁱ/i!`.
`TorusEuler.HierarchyTwistedProfile.timeJetSeminorm_pointwiseBilinear_le`: for a continuous bilinear
`B`, if `NG(B(u,v)) ≤ C NE(u) NF(v)` for all `u`, `v`, with `C ≥ 0`, then `B(f,g)` satisfies it in
the norms `timeJetSeminorm hT q` built on `NG`, `NE`, `NF`. The proof uses the Leibniz rule in time,
`TorusEuler.HierarchyTwistedProfile.timeJet_pointwiseBilinear`, and the convolution inequality of
`Euler.Torus.Terminal.TimeJetNorms`. `Euler.Torus.Terminal.HierarchyLinearTime` uses it, and
`Euler.Torus.Terminal.HierarchyNonlinearTime` uses the form with weights in time,
`TorusEuler.HierarchyTwistedProfile.timeJetSeminorm_boundedWeight_bilinear_le`.

## Motivation

The sources of the expansion are products: of two profiles, or of a coefficient and a profile.
The paper bounds them by the product estimate (D.4) of Lemma D.1. The auxiliary note on terminal
smoothness says, in the paragraph on the two inverses in Section 2, that Lemma D.1 holds for the
norms `J_q(f) = ∑_{i ≤ q} Tⁱ ‖∂ₜ^i f‖ / i!` with the same costs, because the factors `1/i!` turn the
Leibniz rule in time into a convolution. Is this true for the profiles of the library, with the
time derivative at a fixed label and a fixed phase and with the weight of the weighted norm
applied after the differentiation? This module proves it. The module serves the
auxiliary theorem on terminal smoothness, not Theorem 1.1.

## The idea

A product of two profiles is, at each point `(t, a, s)`, a fixed bilinear map applied to the
values of the two profiles. The time derivative of a profile is a derivative in the fixed
direction `(1, 0, 0)` of these variables, so the product rule holds, and by induction the time
derivative of order `n` of a product is the binomial sum of the products of the time derivatives
of orders `i` and `n - i`. If the product estimate holds for all pairs of profiles with a
constant `C`, it holds in particular for each pair of time derivatives. The convolution
inequality for the factorial weights then gives `J_q(f g) ≤ C J_q(f) J_q(g)` with the same `C`.
The weights in time of the norms of Appendix D multiply the time derivative after it is taken,
and the estimate (D.4) is used at each time order with the weights unchanged, so no derivative
of a weight appears.

## Main results

* **lemma** `TorusEuler.HierarchyTwistedProfile.timeJet_applyField`: for a profile `A` of linear
  maps and a profile `f`, the time derivative of order `n` of `A f` is
  `∑_{i ≤ n} C(n, i) (∂ₜ^i A)(∂ₜ^(n-i) f)`.
* **definition** `TorusEuler.HierarchyTwistedProfile.pointwiseBilinear`: the profile
  `(t, a, s) ↦ B(f(t, a, s), g(t, a, s))` for a continuous bilinear map `B` and two profiles.
* **lemma** `TorusEuler.HierarchyTwistedProfile.timeJetSeminorm_pointwiseBilinear_le`: if
  `N_G(B(u, v)) ≤ C N_E(u) N_F(v)` for all profiles `u`, `v`, with `C ≥ 0`, then
  `J_q(B(f, g)) ≤ C J_q(f) J_q(g)` for the norms `J_q` built on the three seminorms.
* **lemma** `TorusEuler.HierarchyTwistedProfile.timeJetSeminorm_applyField_le`: the same for the
  application of a profile of linear maps to a profile.
* **lemma** `TorusEuler.HierarchyTwistedProfile.timeJetSeminorm_boundedWeight_bilinear_le`: the
  product estimate (D.4) in the norms `J_q`. For weights in time with `τ_fg = τ_f τ_g` on a set of
  times, the norm `J_q` of order `n` of `B(f, g)` with the weight `τ_fg` is at most `N 2ⁿ · 2 ‖B‖`
  times the product of the norms `J_q` of order `n` of `f` with the weight `τ_f` and of `g` with the
  weight `τ_g`, where `N` is the number of words of length at most `n`.

## Relations

The norms are `TorusEuler.HierarchyTwistedProfile.timeJetSeminorm` and the convolution inequality
is `TorusEuler.HierarchyTwistedProfile.timeJetSeminorm_bilinear_le_of_jetwise_le`
(`Euler.Torus.Terminal.TimeJetNorms`). The product estimate at a fixed time order is
`TorusEuler.HierarchyTwistedProfile.boundedWeightSeminorm_bilinear_le`
(`Euler.Torus.Hierarchy.ActualNorms`), which the last lemma extends to the time derivatives. The
time derivative of a profile is `TorusEuler.HierarchyTwistedProfile.timeJet`
(`Euler.Torus.Terminal.ProfileTimeDerivatives`).

`timeJetSeminorm_applyField_le` is used in `Euler.Torus.Terminal.TransverseTime` for the
transverse equation, `timeJetSeminorm_pointwiseBilinear_le` in
`Euler.Torus.Terminal.HierarchyLinearTime`, and `timeJetSeminorm_boundedWeight_bilinear_le` in
`Euler.Torus.Terminal.HierarchyNonlinearTime` for the quadratic sources.

## What stays open

The module proves product estimates only. The other operations of Lemma D.1 commute with the
time derivative. The derivatives in the label and the phase are treated in
`Euler.Torus.Terminal.ProfileTimeDerivatives`, the phase average and the phase primitive in
`Euler.Torus.Terminal.HierarchyPhaseTime`.
-/

@[expose] public section

open ContinuousLinearMap Finset Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3} {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- At a point of the slab, the value of the profile `map L f` is the continuous linear map `L`
applied to the value of `f`. -/
theorem map_eval (L : E →L[ℝ] F) (f : HierarchyTwistedProfile T k E)
    {x : HierarchyProfilePoint} (hx : x ∈ hierarchyProfileSlab T) :
    (map L f).val.val.val x = L (f.val.val.val x) := by
  rw [map_val, HierarchyPeriodicProfile.map_val, HierarchySmoothProfile.map_apply _ _ hx]

/-- The derivative of a profile in a fixed direction of time, label and phase commutes with the
composition with a continuous linear map `L`. -/
theorem directionDerivative_map (hT : 0 < T) (v : HierarchyProfilePoint)
    (L : E →L[ℝ] F) (f : HierarchyTwistedProfile T k E) :
    directionDerivative hT v (map L f) = map L (directionDerivative hT v f) := by
  apply HierarchyTwistedProfile.ext
  intro x hx
  let S := hierarchyProfileSlab T
  have hf := ((HierarchySmoothProfile.smooth f.val.val).differentiableOn (by simp) x hx).hasFDerivWithinAt
  rw [directionDerivative_apply hT v _ hx, map_eval _ _ hx, directionDerivative_apply hT v f hx,
    fderivWithin_congr' (show EqOn (map L f).val.val.val (fun y => L (f.val.val.val y)) S
      from fun _ hy => map_eval L f hy) hx]
  exact congrArg (fun D : HierarchyProfilePoint →L[ℝ] F => D v)
    ((L.hasFDerivAt.comp_hasFDerivWithinAt x hf).fderivWithin (uniqueDiffOn_hierarchyProfileSlab hT x hx))

/-- The time derivative of every order of a profile commutes with the composition with a
continuous linear map `L`: `∂ₜ^i (L f) = L (∂ₜ^i f)`. -/
theorem timeJet_map (hT : 0 < T) (i : ℕ)
    (L : E →L[ℝ] F) (f : HierarchyTwistedProfile T k E) :
    timeJet hT i (map L f) = map L (timeJet hT i f) := by
  induction i with
  | zero => rfl
  | succ n ih => rw [timeJet_succ, timeJet_succ, ih, directionDerivative_map hT (1, 0, 0)]

/-- The product rule for a derivative in a fixed direction: for a profile `A` of linear maps and
a profile `f`, the derivative of `A f` in the direction `v` is `(∂ᵥA) f + A (∂ᵥf)`. -/
theorem directionDerivative_applyField (hT : 0 < T) (v : HierarchyProfilePoint)
    (A : HierarchyTwistedProfile T k (E →L[ℝ] F)) (f : HierarchyTwistedProfile T k E) :
    directionDerivative hT v (applyField A f) =
      applyField (directionDerivative hT v A) f + applyField A (directionDerivative hT v f) := by
  apply HierarchyTwistedProfile.ext
  intro x hx
  let S := hierarchyProfileSlab T
  have hA := ((HierarchySmoothProfile.smooth A.val.val).differentiableOn (by simp) x hx).hasFDerivWithinAt
  have hf := ((HierarchySmoothProfile.smooth f.val.val).differentiableOn (by simp) x hx).hasFDerivWithinAt
  rw [directionDerivative_apply hT v _ hx,
    fderivWithin_congr' (show EqOn (applyField A f).val.val.val
      (fun y => A.val.val.val y (f.val.val.val y)) S from fun _ hy => applyField_eval A f hy) hx,
    (hA.clm_apply hf).fderivWithin (uniqueDiffOn_hierarchyProfileSlab hT x hx)]
  change _ = (applyField (directionDerivative hT v A) f).val.val.val x +
    (applyField A (directionDerivative hT v f)).val.val.val x
  simp only [add_apply, ContinuousLinearMap.comp_apply, flip_apply, applyField_eval _ _ hx,
    directionDerivative_apply _ _ _ hx, add_comm]

/-- The product rule in time: for a profile `A` of linear maps and a profile `f`,
`∂ₜ(A f) = (∂ₜA) f + A (∂ₜf)`, with the time derivative at a fixed label and a fixed phase. -/
theorem timeDerivative_applyField (hT : 0 < T)
    (A : HierarchyTwistedProfile T k (E →L[ℝ] F)) (f : HierarchyTwistedProfile T k E) :
    timeDerivative hT (applyField A f) =
      applyField (timeDerivative hT A) f + applyField A (timeDerivative hT f) :=
  directionDerivative_applyField hT (1, 0, 0) A f

/-- The exact binomial Leibniz expansion for time-dependent coefficients.

For a profile `A` of continuous linear maps and a profile `f` on the slab `[0, T]`, `T > 0`, and
every order `n`: the time derivative of order `n` of the profile `A f` is the sum over `i ≤ n` of
the binomial coefficient `C(n, i)` times `(∂ₜ^i A)(∂ₜ^(n-i) f)`. The time derivatives are at a fixed
label and a fixed phase.

The product estimates in the norms `J_q` of the auxiliary note are derived from this identity.
The proof is an induction on `n` with the product rule in time and Pascal's rule. -/
theorem timeJet_applyField (hT : 0 < T) (n : ℕ)
    (A : HierarchyTwistedProfile T k (E →L[ℝ] F)) (f : HierarchyTwistedProfile T k E) :
    timeJet hT n (applyField A f) = ∑ i ∈ range (n + 1),
      n.choose i • applyField (timeJet hT i A) (timeJet hT (n - i) f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [timeJet_succ, ih, map_sum,
      sum_choose_succ_nsmul (fun i j => applyField (timeJet hT i A) (timeJet hT j f)) n]
    simp only [map_nsmul, timeDerivative_applyField, nsmul_add, sum_add_distrib, ← timeJet_succ]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hn : n - i + 1 = n + 1 - i := by
      have := mem_range.mp hi
      omega
    rw [hn]

/-- Apply a fixed continuous bilinear map to two slab profiles. For a continuous bilinear map `B`
and profiles `f`, `g`, this is the profile whose value at a point `(t, a, s)` of the slab is
`B (f(t, a, s)) (g(t, a, s))`. It is linear in each profile. The products in the sources of the
expansion are of this form. -/
def pointwiseBilinear (B : E →L[ℝ] F →L[ℝ] G) :
    HierarchyTwistedProfile T k E →ₗ[ℝ] HierarchyTwistedProfile T k F →ₗ[ℝ]
      HierarchyTwistedProfile T k G :=
  applyField.comp (map B)

/-- At a point of the slab, the value of `pointwiseBilinear B f g` is `B` applied to the values of
`f` and `g` at that point. -/
theorem pointwiseBilinear_eval (B : E →L[ℝ] F →L[ℝ] G)
    (f : HierarchyTwistedProfile T k E) (g : HierarchyTwistedProfile T k F)
    {x : HierarchyProfilePoint} (hx : x ∈ hierarchyProfileSlab T) :
    (pointwiseBilinear B f g).val.val.val x = B (f.val.val.val x) (g.val.val.val x) := by
  rw [pointwiseBilinear, LinearMap.comp_apply, applyField_eval _ _ hx, map_eval _ _ hx]

/-- The Leibniz rule in time for a bilinear product of two profiles: the time derivative of order
`n` of `B(f, g)` is the sum over `i ≤ n` of `C(n, i)` times `B(∂ₜ^i f, ∂ₜ^(n-i) g)`. -/
theorem timeJet_pointwiseBilinear (hT : 0 < T) (n : ℕ) (B : E →L[ℝ] F →L[ℝ] G)
    (f : HierarchyTwistedProfile T k E) (g : HierarchyTwistedProfile T k F) :
    timeJet hT n (pointwiseBilinear B f g) = ∑ i ∈ range (n + 1),
      n.choose i • pointwiseBilinear B (timeJet hT i f) (timeJet hT (n - i) g) := by
  simp only [pointwiseBilinear, LinearMap.comp_apply, timeJet_applyField, timeJet_map]

/-- A Leibniz expansion and the corresponding spatial norm bound give the
same bound in the factorial time norm.

Let `B` be an operation that sends two profiles to a profile, and let `f`, `g`, `v` be profiles
with seminorms `NE`, `NF`, `NG`. Assume that for every `n ≤ q` the time derivative of order `n` of
`v` is the binomial sum of the profiles `B(∂ₜ^i f, ∂ₜ^(n-i) g)`, and that for all `i ≤ n ≤ q`
`NG(B(∂ₜ^i f, ∂ₜ^(n-i) g)) ≤ C · NE(∂ₜ^i f) · NF(∂ₜ^(n-i) g)`, with `C ≥ 0`. Then
`timeJetSeminorm hT q NG v ≤ C · timeJetSeminorm hT q NE f · timeJetSeminorm hT q NF g`. The two
product estimates below are instances. The proof applies the triangle inequality to the
binomial sum and then the convolution inequality for the factorial weights. -/
theorem timeJetSeminorm_bilinear_le_of_identity
    (hT : 0 < T) (q : ℕ)
    (NE : Seminorm ℝ (HierarchyTwistedProfile T k E))
    (NF : Seminorm ℝ (HierarchyTwistedProfile T k F))
    (NG : Seminorm ℝ (HierarchyTwistedProfile T k G))
    (f : HierarchyTwistedProfile T k E) (g : HierarchyTwistedProfile T k F)
    (v : HierarchyTwistedProfile T k G)
    (B : HierarchyTwistedProfile T k E → HierarchyTwistedProfile T k F →
      HierarchyTwistedProfile T k G)
    {C : ℝ} (hC : 0 ≤ C)
    (hJet : ∀ n ≤ q, timeJet hT n v = ∑ i ∈ range (n + 1),
      n.choose i • B (timeJet hT i f) (timeJet hT (n - i) g))
    (hBound : ∀ n ≤ q, ∀ i ≤ n,
      NG (B (timeJet hT i f) (timeJet hT (n - i) g)) ≤
        C * (NE (timeJet hT i f) * NF (timeJet hT (n - i) g))) :
    timeJetSeminorm hT q NG v ≤ C * (timeJetSeminorm hT q NE f * timeJetSeminorm hT q NF g) := by
  refine timeJetSeminorm_bilinear_le_of_jetwise_le hT q NE NF NG f g _ hC fun n hn => ?_
  rw [hJet n hn]
  refine (Finset.map_sum_le_sum NG _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul_eq_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hBound n hn i (Nat.lt_succ_iff.mp (mem_range.mp hi))) (Nat.cast_nonneg _)

/-- Every fixed spatial bilinear estimate lifts to the factorial time norm
with the original cost.

Let `B` be a continuous bilinear map and `NE`, `NF`, `NG` seminorms on the profiles with values in
its three spaces. If `NG(B(u, v)) ≤ C · NE(u) · NF(v)` for all profiles `u` and `v`, with `C ≥ 0`,
then for all profiles `f`, `g` and every time order `q`,
`timeJetSeminorm hT q NG (B(f, g)) ≤ C · timeJetSeminorm hT q NE f · timeJetSeminorm hT q NF g`.

So a product estimate of Appendix D of the paper holds in the norms `J_q` of the auxiliary note
with the same constant. The proof combines the Leibniz rule for `B(f, g)` with
`timeJetSeminorm_bilinear_le_of_identity`. -/
theorem timeJetSeminorm_pointwiseBilinear_le
    (hT : 0 < T) (q : ℕ) (B : E →L[ℝ] F →L[ℝ] G)
    (NE : Seminorm ℝ (HierarchyTwistedProfile T k E))
    (NF : Seminorm ℝ (HierarchyTwistedProfile T k F))
    (NG : Seminorm ℝ (HierarchyTwistedProfile T k G))
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (u : HierarchyTwistedProfile T k E) (v : HierarchyTwistedProfile T k F),
      NG (pointwiseBilinear B u v) ≤ C * (NE u * NF v))
    (f : HierarchyTwistedProfile T k E) (g : HierarchyTwistedProfile T k F) :
    timeJetSeminorm hT q NG (pointwiseBilinear B f g) ≤
      C * (timeJetSeminorm hT q NE f * timeJetSeminorm hT q NF g) :=
  timeJetSeminorm_bilinear_le_of_identity hT q NE NF NG f g _ (fun u v => pointwiseBilinear B u v) hC
    (fun n _ => timeJet_pointwiseBilinear hT n B f g) (fun _ _ _ _ => h _ _)

/-- The time Leibniz bound for a profile of continuous linear maps applied
to a profile.

Let `NA`, `NE`, `NF` be seminorms on the profiles of linear maps, on the profiles they act on and
on the profiles of their values. If `NF(A f) ≤ C · NA(A) · NE(f)` for all `A` and `f`, with `C ≥ 0`,
then for all `A`, `f` and every time order `q`,
`timeJetSeminorm hT q NF (A f) ≤ C · timeJetSeminorm hT q NA A · timeJetSeminorm hT q NE f`.

The time bound for the transverse equation uses it for the products of the coefficients of the
equation with the solution and with the source. The proof combines `timeJet_applyField` with
`timeJetSeminorm_bilinear_le_of_identity`. -/
theorem timeJetSeminorm_applyField_le (hT : 0 < T) (q : ℕ)
    (NA : Seminorm ℝ (HierarchyTwistedProfile T k (E →L[ℝ] F)))
    (NE : Seminorm ℝ (HierarchyTwistedProfile T k E))
    (NF : Seminorm ℝ (HierarchyTwistedProfile T k F))
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : HierarchyTwistedProfile T k (E →L[ℝ] F)) (f : HierarchyTwistedProfile T k E),
      NF (applyField A f) ≤ C * (NA A * NE f))
    (A : HierarchyTwistedProfile T k (E →L[ℝ] F)) (f : HierarchyTwistedProfile T k E) :
    timeJetSeminorm hT q NF (applyField A f) ≤
      C * (timeJetSeminorm hT q NA A * timeJetSeminorm hT q NE f) :=
  timeJetSeminorm_bilinear_le_of_identity hT q NA NE NF A f _ (fun u v => applyField u v) hC
    (fun n _ => timeJet_applyField hT n A f) (fun _ _ _ _ => h _ _)

/-- The actual Appendix D coefficient bounds, with time multipliers applied
after differentiation, hold with the original spatial cost.

Let `B` be a continuous bilinear map, `S ⊆ [0, T]` a set of times and `τf`, `τg`, `τfg` weights that
are bounded on `S` and satisfy `τfg = τf · τg` on `S`. Write `Nf`, `Ng`, `Nfg` for the seminorms of
order `n` of Appendix D of the paper with these weights, over the times of `S`. Then for all
profiles `f`, `g` and every time order `q`, the norm `timeJetSeminorm hT q Nfg` of `B(f, g)` is at
most `N · 2ⁿ · 2 ‖B‖` times the product of `timeJetSeminorm hT q Nf f` and
`timeJetSeminorm hT q Ng g`, where `N` is the number of words of length at most `n` in the four
letters of the derivatives in label and phase.

This is the product estimate (D.4) of the paper in the norms `J_q`, with the constant of (D.4),
and the bounds for the quadratic sources of the expansion in these norms use it. The weights
multiply each time derivative after it is taken. The proof applies
`timeJetSeminorm_pointwiseBilinear_le` to the product estimate at a fixed time order. -/
theorem timeJetSeminorm_boundedWeight_bilinear_le
    (B : E →L[ℝ] F →L[ℝ] G) (holder : Prop) (ℓ h : ℝ) (n q : ℕ)
    (hT : 0 < T) {S : Set ℝ} (hS : S ⊆ Icc 0 T)
    (τf τg τfg : ℝ → ℝ) {Cf Cg Cfg : ℝ}
    (hf : ∀ t ∈ S, ‖τf t‖ ≤ Cf) (hg : ∀ t ∈ S, ‖τg t‖ ≤ Cg)
    (hfg : ∀ t ∈ S, ‖τfg t‖ ≤ Cfg)
    (hWeight : ∀ t ∈ S, τfg t = τf t * τg t)
    (f : HierarchyTwistedProfile T k E) (g : HierarchyTwistedProfile T k F) :
    let Nf := boundedWeightSeminorm holder ℓ h n hT hS τf hf
    let Ng := boundedWeightSeminorm holder ℓ h n hT hS τg hg
    let Nfg := boundedWeightSeminorm holder ℓ h n hT hS τfg hfg
    timeJetSeminorm hT q Nfg (pointwiseBilinear B f g) ≤
      ((hierarchyAdmissibleWords (Fin 4) n).card * (2 : ℝ) ^ n * (2 * ‖B‖)) *
        (timeJetSeminorm hT q Nf f * timeJetSeminorm hT q Ng g) := by
  intro Nf Ng Nfg
  refine timeJetSeminorm_pointwiseBilinear_le hT q B Nf Ng Nfg (by positivity) ?_ f g
  intro u v
  have hBounds := boundedWeightSeminorm_bilinear_le B holder ℓ h n hT hS τf τg τfg
    hf hg hfg hWeight u v (pointwiseBilinear B u v)
    (fun t ht x => pointwiseBilinear_eval B u v ⟨hS ht, mem_univ x⟩)
  simpa only [Nf, Ng, Nfg, mul_assoc] using hBounds

end

end TorusEuler.HierarchyTwistedProfile
