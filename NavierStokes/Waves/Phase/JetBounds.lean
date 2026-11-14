/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Normed.PiLp.CompareExp

public import NavierStokes.Analysis.Calculus.JetBounds
public import NavierStokes.Waves.Primary.Dynamics.ODE
public import NavierStokes.Profiles.Heat.ViscousPropagator

/-!
# Polynomial jets of the phase geometry

Lemma 7.1 states that all fixed mixed derivatives of `n_Φ` and of the frames of (7.7), (7.8), in
the slow and pulse coordinates, have polynomial bounds in `S*`, uniformly over labels. The class
`PolynomialJets D f` expresses this: a family `f i` indexed by labels `i` (band,
representative, rounded frequency), smooth on open chart domains, whose derivatives of each
order `≤ N` are bounded by `C · S*^m` with `C, m` independent of `i`. The class is closed under
sums, bilinear maps, affine changes of variable, and composition with a fixed smooth function on
a compact range (the quantitative chain rule). From this, the normal (7.4), its pulse
derivative, the moving-frame quantities, the reference eigenbasis, and the full modal
coefficient of `PrimaryODE` all have polynomial jets, once the normal is close to its reference
value as in (7.9).

## Main definitions

* `Domain`: open chart domains indexed by labels.
* `PolynomialJets`: families with derivatives bounded by `C · S*^m`.
* `PhaseFamily`: the phase data along the labels.
* `FrameJets`: polynomial jets for the frames of (7.7), (7.8).

## Main results

* `PolynomialJets.compact_comp`: the quantitative chain rule.
* `PhaseFamily.polynomial_jets`: polynomial jets of the normal and its pulse derivative.
* `frameJets_ofNormalLocal`, `PhaseFamily.frameData_jets_of_phase_comparison`: polynomial jets
  of the frames once the normal is close to its reference.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.1: the polynomial bounds in `S*` for the derivatives of `n_Φ` and of the frames (7.7) and
  (7.8).
-/

public section

open NavierStokes.PhaseCalculus (Slow)

noncomputable section

namespace NavierStokes.PhaseJetBounds

open Set
open scoped Topology ContDiff InnerProductSpace

/-- A family of open chart domains, with a slow scale at least one. -/
structure Domain (ι E : Type*) [NormedAddCommGroup E] where
  /-- The slow scale `S*` of each label. -/
  scale : ι → ℝ
  /-- The open chart domain of each label. -/
  carrier : ι → Set E
  /-- Each domain is open. -/
  isOpen : ∀ i, IsOpen (carrier i)
  /-- `S* ≥ 1`. -/
  one_le_scale : ∀ i, 1 ≤ scale i

/-- `f i` is smooth on each domain, and for every `N` there are `C ≥ 1` and `m` with
`‖Dᵏ f i‖ ≤ C S*^m` for all `k ≤ N` and all labels `i`. -/
structure PolynomialJets {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Domain ι E) (f : ι → E → F) : Prop where
  /-- Each member is smooth on its domain. -/
  smooth : ∀ i, ContDiffOn ℝ ∞ (f i) (D.carrier i)
  /-- Uniform polynomial bounds on all jets of order at most `N`. -/
  bound : ∀ N : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∃ m : ℕ,
    ∀ i, JetBounds.FiniteJetBound N (f i) (D.carrier i) (C * D.scale i ^ m)

section Calculus

variable {ι E F G H : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {D : Domain ι E}

/-- Polynomial jets pass to a family equal on each domain. -/
theorem PolynomialJets.congr {f g : ι → E → F} (hf : PolynomialJets D f)
    (hfg : ∀ i, EqOn (f i) (g i) (D.carrier i)) : PolynomialJets D g := by
  refine ⟨fun i ↦ (hf.smooth i).congr (fun x hx ↦ (hfg i hx).symm), ?_⟩
  intro N
  obtain ⟨C, hC, m, hm⟩ := hf.bound N
  refine ⟨C, hC, m, ?_⟩
  intro i n hn x hx
  have he := iteratedFDerivWithin_congr (𝕜 := ℝ) (hfg i) hx n
  rw [iteratedFDerivWithin_of_isOpen n (D.isOpen i) hx,
    iteratedFDerivWithin_of_isOpen n (D.isOpen i) hx] at he
  rw [← he]
  exact hm i n hn x hx

/-- Label-dependent constants bounded by `C S*^m` have polynomial jets. -/
theorem PolynomialJets.const (c : ι → F) {C : ℝ} {m : ℕ} (hC : 1 ≤ C)
    (hc : ∀ i, ‖c i‖ ≤ C * D.scale i ^ m) :
    PolynomialJets D (fun i _ ↦ c i) := by
  refine ⟨fun _ ↦ contDiffOn_const, fun _ ↦ ⟨C, hC, m, ?_⟩⟩
  intro i n hn x _
  cases n with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hc i
  | succ n =>
      rw [iteratedFDeriv_succ_const]
      simp only [Pi.zero_apply, norm_zero]
      exact mul_nonneg (le_trans zero_le_one hC)
        (pow_nonneg (le_trans zero_le_one (D.one_le_scale i)) _)

/-- Uniformly bounded label-dependent constants have polynomial jets. -/
theorem PolynomialJets.const_uniform (c : ι → F) {C : ℝ} (hC : 1 ≤ C)
    (hc : ∀ i, ‖c i‖ ≤ C) : PolynomialJets D (fun i _ ↦ c i) :=
  PolynomialJets.const c hC (m := 0) (by simpa using hc)

/-- A fixed constant has polynomial jets. -/
theorem PolynomialJets.const_fixed (c : F) : PolynomialJets D (fun _ _ ↦ c) :=
  PolynomialJets.const_uniform _ (le_max_left 1 ‖c‖) (fun _ ↦ le_max_right _ _)

/-- Composition with a fixed continuous linear map. -/
theorem PolynomialJets.clm {f : ι → E → F} (hf : PolynomialJets D f)
    (L : F →L[ℝ] G) : PolynomialJets D (fun i x ↦ L (f i x)) := by
  refine ⟨fun i ↦ L.contDiff.comp_contDiffOn (hf.smooth i), ?_⟩
  intro N
  obtain ⟨C, hC, m, hm⟩ := hf.bound N
  refine ⟨(‖L‖ + 1) * C, ?_, m, ?_⟩
  · nlinarith [norm_nonneg L]
  intro i n hn x hx
  have he := L.iteratedFDeriv_comp_left
    ((hf.smooth i).contDiffAt ((D.isOpen i).mem_nhds hx))
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  change ‖iteratedFDeriv ℝ n (L ∘ f i) x‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ n (f i) x‖ := L.norm_compContinuousMultilinearMap_le _
    _ ≤ ‖L‖ * (C * D.scale i ^ m) :=
      mul_le_mul_of_nonneg_left (hm i n hn x hx) (norm_nonneg L)
    _ ≤ (‖L‖ + 1) * C * D.scale i ^ m := by
      have := pow_nonneg (le_trans zero_le_one (D.one_le_scale i)) m
      nlinarith

/-- Sums. -/
theorem PolynomialJets.add {f g : ι → E → F}
    (hf : PolynomialJets D f) (hg : PolynomialJets D g) :
    PolynomialJets D (fun i x ↦ f i x + g i x) := by
  refine ⟨fun i ↦ (hf.smooth i).add (hg.smooth i), ?_⟩
  intro N
  obtain ⟨A, hA, a, ha⟩ := hf.bound N
  obtain ⟨B, hB, b, hb⟩ := hg.bound N
  refine ⟨A + B, by linarith, a + b, ?_⟩
  intro i
  apply (JetBounds.FiniteJetBound.add (D.isOpen i)
    ((hf.smooth i).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl N)) ((hg.smooth i).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl N))
    (ha i) (hb i)).mono
  have hsa := pow_le_pow_right₀ (D.one_le_scale i) (Nat.le_add_right a b)
  have hsb := pow_le_pow_right₀ (D.one_le_scale i) (Nat.le_add_left b a)
  nlinarith

/-- Negation. -/
theorem PolynomialJets.neg {f : ι → E → F} (hf : PolynomialJets D f) :
    PolynomialJets D (fun i x ↦ -f i x) := by
  simpa using hf.clm (-ContinuousLinearMap.id ℝ F)

/-- Differences. -/
theorem PolynomialJets.sub {f g : ι → E → F}
    (hf : PolynomialJets D f) (hg : PolynomialJets D g) :
    PolynomialJets D (fun i x ↦ f i x - g i x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Pairs. -/
theorem PolynomialJets.pair {f : ι → E → F} {g : ι → E → G}
    (hf : PolynomialJets D f) (hg : PolynomialJets D g) :
    PolynomialJets D (fun i x ↦ (f i x, g i x)) := by
  simpa using (hf.clm (ContinuousLinearMap.inl ℝ F G)).add
    (hg.clm (ContinuousLinearMap.inr ℝ F G))

/-- Images under a fixed continuous bilinear map, by the Leibniz rule. -/
theorem PolynomialJets.bilinear {f : ι → E → F} {g : ι → E → G}
    (hf : PolynomialJets D f) (hg : PolynomialJets D g)
    (B : F →L[ℝ] G →L[ℝ] H) :
    PolynomialJets D (fun i x ↦ B (f i x) (g i x)) := by
  refine ⟨fun i ↦ B.isBoundedBilinearMap.contDiff.comp_contDiffOn
    ((hf.smooth i).prodMk (hg.smooth i)), ?_⟩
  intro N
  obtain ⟨A, hA, a, ha⟩ := hf.bound N
  obtain ⟨C, hC, c, hc⟩ := hg.bound N
  refine ⟨(‖B‖ + 1) * 2 ^ N * A * C, ?_, a + c, ?_⟩
  · have hpow : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    have hba : 1 ≤ (‖B‖ + 1) * 2 ^ N := one_le_mul_of_one_le_of_one_le
      (by nlinarith [norm_nonneg B]) hpow
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hba hA) hC
  intro i
  apply (JetBounds.FiniteJetBound.bilinear B (D.isOpen i)
    ((hf.smooth i).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl N)) ((hg.smooth i).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl N))
    (ha i) (hc i)).mono
  rw [pow_add]
  have hs := le_trans zero_le_one (D.one_le_scale i)
  have ha0 : 0 ≤ A := le_trans zero_le_one hA
  have hc0 : 0 ≤ C := le_trans zero_le_one hC
  nlinarith [mul_nonneg (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N)
    (mul_nonneg (mul_nonneg ha0 hc0) (mul_nonneg (pow_nonneg hs a) (pow_nonneg hs c)))]

/-- Products of scalar families. -/
theorem PolynomialJets.mul {f g : ι → E → ℝ}
    (hf : PolynomialJets D f) (hg : PolynomialJets D g) :
    PolynomialJets D (fun i x ↦ f i x * g i x) := by
  simpa using hf.bilinear hg (ContinuousLinearMap.mul ℝ ℝ)

/-- Scalar multiples. -/
theorem PolynomialJets.smul {f : ι → E → ℝ} {g : ι → E → F}
    (hf : PolynomialJets D f) (hg : PolynomialJets D g) :
    PolynomialJets D (fun i x ↦ f i x • g i x) := by
  simpa using hf.bilinear hg (ContinuousLinearMap.lsmul ℝ ℝ)

/-- Directional derivatives along a fixed vector. -/
theorem PolynomialJets.directional {f : ι → E → F} (hf : PolynomialJets D f) (v : E) :
    PolynomialJets D (fun i x ↦ fderiv ℝ (f i) x v) :=
  have hd : PolynomialJets D (fun i ↦ fderiv ℝ (f i)) :=
    ⟨fun i ↦ (hf.smooth i).fderiv_of_isOpen (D.isOpen i) (by simp), fun N ↦
      have ⟨C, hC, m, hm⟩ := hf.bound (N + 1)
      ⟨C, hC, m, fun i ↦ (hm i).fderiv⟩⟩
  hd.clm (ContinuousLinearMap.apply ℝ F v)

/-- An affine map `L x + c i`, bounded by `C S*^m` on the domains, has polynomial jets; only its
value and first derivative are nonzero. -/
theorem PolynomialJets.affine (L : E →L[ℝ] F) (c : ι → F) {C : ℝ} {m : ℕ}
    (hC : 1 ≤ C) (hv : ∀ i, ∀ x ∈ D.carrier i, ‖L x + c i‖ ≤ C * D.scale i ^ m) :
    PolynomialJets D (fun i x ↦ L x + c i) := by
  refine ⟨fun _ ↦ L.contDiff.contDiffOn.add contDiffOn_const, ?_⟩
  intro N
  refine ⟨C + ‖L‖, by nlinarith [norm_nonneg L], m, ?_⟩
  intro i n hn x hx
  have hs : 1 ≤ D.scale i ^ m := one_le_pow₀ (D.one_le_scale i)
  have hfd : _root_.fderiv ℝ (fun y ↦ L y + c i) = fun _ ↦ L := by
    funext y
    exact (L.hasFDerivAt.add_const (c i)).fderiv
  cases n with
  | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (hv i x hx).trans (by nlinarith [norm_nonneg L])
  | succ n =>
      rw [← norm_iteratedFDeriv_fderiv, hfd]
      cases n with
      | zero =>
          rw [norm_iteratedFDeriv_zero]
          nlinarith [norm_nonneg L]
      | succ n =>
          rw [iteratedFDeriv_succ_const]
          simp only [Pi.zero_apply, norm_zero]
          positivity

/-- `‖Dⁿ(f(L · + c))(x)‖ ≤ ‖Dⁿf(Lx + c)‖ ‖L‖ⁿ`: translations cost nothing. -/
theorem norm_jet_comp_affine {f : F → G} {U : Set F}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (L : E →L[ℝ] F) (c : F) {x : E} (hx : L x + c ∈ U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f (L y + c)) x‖ ≤
      ‖iteratedFDeriv ℝ n f (L x + c)‖ * ‖L‖ ^ n := by
  let g := fun y ↦ f (y + c)
  have hs : IsOpen ((fun y : F ↦ y + c) ⁻¹' U) := hU.preimage (continuous_id.add continuous_const)
  have hg : ContDiffOn ℝ ∞ g ((fun y : F ↦ y + c) ⁻¹' U) :=
    hf.comp (contDiffOn_id.add contDiffOn_const) (fun _ hy ↦ hy)
  have he := JetBounds.norm_jet_comp_linear hs hg L hx n
  simpa only [g, Function.comp_def, iteratedFDeriv_comp_add_right] using he

/-- Precomposition with an affine map into the domains of another family with the same scales. -/
theorem PolynomialJets.precomp_affine {D' : Domain ι F} {f : ι → F → G}
    (hf : PolynomialJets D' f) (L : E →L[ℝ] F) (c : ι → F)
    (hscale : ∀ i, D'.scale i = D.scale i)
    (hmap : ∀ i, ∀ x ∈ D.carrier i, L x + c i ∈ D'.carrier i) :
    PolynomialJets D (fun i x ↦ f i (L x + c i)) := by
  refine ⟨fun i ↦ (hf.smooth i).comp
    (L.contDiff.contDiffOn.add contDiffOn_const) (hmap i), ?_⟩
  intro N
  obtain ⟨C, hC, m, hm⟩ := hf.bound N
  refine ⟨C * (‖L‖ + 1) ^ N, one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ (by nlinarith [norm_nonneg L])), m, ?_⟩
  intro i n hn x hx
  have hp : ‖L‖ ^ n ≤ (‖L‖ + 1) ^ N :=
    (pow_le_pow_left₀ (norm_nonneg L) (by linarith) n).trans
      (pow_le_pow_right₀ (by nlinarith [norm_nonneg L]) hn)
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (f i) (L x + c i)‖ * ‖L‖ ^ n :=
      norm_jet_comp_affine (D'.isOpen i) (hf.smooth i) L (c i) (hmap i x hx) n
    _ ≤ (C * D'.scale i ^ m) * (‖L‖ + 1) ^ N :=
      mul_le_mul (hm i n hn _ (hmap i x hx)) hp (by positivity)
        (by have := le_trans zero_le_one (D'.one_le_scale i); positivity)
    _ = _ := by rw [hscale]; ring

/-- Quantitative chain rule: if `f i` maps into a fixed compact set `K` inside the domain of a
fixed smooth `g`, then `g ∘ f i` has polynomial jets. Compactness is used only for `g`. -/
theorem PolynomialJets.compact_comp {f : ι → E → F} (hf : PolynomialJets D f)
    {g : F → G} {U K : Set F} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hmap : ∀ i, MapsTo (f i) (D.carrier i) K) :
    PolynomialJets D (fun i x ↦ g (f i x)) := by
  have hmapU (i) : MapsTo (f i) (D.carrier i) U := fun x hx ↦ hKU (hmap i hx)
  refine ⟨fun i ↦ hg.comp (hf.smooth i) (hmapU i), ?_⟩
  intro N
  obtain ⟨A, hA, m, ha⟩ := hf.bound N
  obtain ⟨C, hC, hc⟩ := JetBounds.compact_jet_bound hU hg hK hKU N
  refine ⟨(N.factorial : ℝ) * C * A ^ N, ?_, m * N, ?_⟩
  · have hfac : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_pos N
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hfac hC) (one_le_pow₀ hA)
  intro i n hn x hx
  have hs : 1 ≤ D.scale i ^ m := one_le_pow₀ (D.one_le_scale i)
  have hD : 1 ≤ A * D.scale i ^ m := one_le_mul_of_one_le_of_one_le hA hs
  have h := norm_iteratedFDerivWithin_comp_le hg (hf.smooth i)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
    hU.uniqueDiffOn (D.isOpen i).uniqueDiffOn (hmapU i) hx
    (C := C) (D := A * D.scale i ^ m) (fun k hk ↦ ?_) (fun k hk hkn ↦ ?_)
  · rw [iteratedFDerivWithin_of_isOpen n (D.isOpen i) hx] at h
    change ‖iteratedFDeriv ℝ n (g ∘ f i) x‖ ≤ _
    calc
      _ ≤ (n.factorial : ℝ) * C * (A * D.scale i ^ m) ^ n := h
      _ ≤ (N.factorial : ℝ) * C * (A * D.scale i ^ m) ^ N := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.factorial_le hn) (le_trans zero_le_one hC)
        · exact pow_le_pow_right₀ hD hn
        · positivity
        · positivity
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  · rw [iteratedFDerivWithin_of_isOpen k hU (hmapU i hx)]
    exact hc k (hk.trans hn) (f i x) (hmap i hx)
  · rw [iteratedFDerivWithin_of_isOpen k (D.isOpen i) hx]
    exact (ha i k (hkn.trans hn) x hx).trans
      (by simpa using pow_le_pow_right₀ hD hk)

end Calculus

section Algebra

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {D : Domain ι E}

/-- Inner products. -/
theorem PolynomialJets.inner {f g : ι → E → F}
    (hf : PolynomialJets D f) (hg : PolynomialJets D g) :
    PolynomialJets D (fun i x ↦ ⟪f i x, g i x⟫_ℝ) :=
  hf.bilinear hg (innerSL ℝ)

/-- Squared norms. -/
private theorem PolynomialJets.norm_sq {f : ι → E → F} (hf : PolynomialJets D f) :
    PolynomialJets D (fun i x ↦ ‖f i x‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using hf.inner hf

/-- Natural powers. -/
theorem PolynomialJets.pow {f : ι → E → ℝ} (hf : PolynomialJets D f) (n : ℕ) :
    PolynomialJets D (fun i x ↦ f i x ^ n) := by
  induction n with
  | zero => simpa using (PolynomialJets.const_fixed (D := D) (1 : ℝ))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- Division by a fixed constant. -/
theorem PolynomialJets.div_const {f : ι → E → ℝ} (hf : PolynomialJets D f) (c : ℝ) :
    PolynomialJets D (fun i x ↦ f i x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (PolynomialJets.const_fixed c⁻¹)

/-- Reciprocals of a scalar family with `b ≤ |f| ≤ M` uniformly. -/
theorem PolynomialJets.inv {f : ι → E → ℝ} (hf : PolynomialJets D f)
    {b M : ℝ} (hb : 0 < b)
    (hlower : ∀ i, ∀ x ∈ D.carrier i, b ≤ |f i x|)
    (hupper : ∀ i, ∀ x ∈ D.carrier i, |f i x| ≤ M) :
    PolynomialJets D (fun i x ↦ (f i x)⁻¹) := by
  let K : Set ℝ := Metric.closedBall 0 M ∩ {r | b ≤ |r|}
  have hK : IsCompact K := (isCompact_closedBall 0 M).inter_right
    (isClosed_le continuous_const continuous_abs)
  have hKU : K ⊆ {r : ℝ | r ≠ 0} := by grind
  apply hf.compact_comp (isClosed_singleton.isOpen_compl)
    (contDiffOn_id.inv (fun _ h ↦ h)) hK hKU
  intro i x hx
  exact ⟨by
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hupper i x hx,
    hlower i x hx⟩

end Algebra

/-- Normals with nonzero tangential part, where the frame (7.7) is defined. -/
private def regularNormals : Set ℝ^3 := {n | MovingFrameODE.tail n ≠ 0}

/-- Normals with `|n| ≤ M` and `|n_tan| ≥ b`, a compact subset of `regularNormals`. -/
private def normalRange (b M : ℝ) : Set ℝ^3 :=
  Metric.closedBall 0 M ∩ {n | b ≤ ‖MovingFrameODE.tail n‖}

section Phase

variable {ι : Type*}

/-- The product of slow domains with pulse intervals `V i`, keeping the scales. -/
noncomputable def Domain.slot (D : Domain ι Slow) (V : ι → Set ℝ) (hV : ∀ i, IsOpen (V i)) :
    Domain ι (Slow × ℝ) where
  scale := D.scale
  carrier i := D.carrier i ×ˢ V i
  isOpen i := (D.isOpen i).prod (hV i)
  one_le_scale := D.one_le_scale

/-- A slow family, viewed on the slot domain, keeps polynomial jets. -/
theorem PolynomialJets.lift_slot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Domain ι Slow} {f : ι → Slow → F} (hf : PolynomialJets D f)
    (V : ι → Set ℝ) (hV : ∀ i, IsOpen (V i)) :
    PolynomialJets (D.slot V hV) (fun i z ↦ f i z.1) := by
  simpa only [ContinuousLinearMap.coe_fst', add_zero] using
    hf.precomp_affine (D := D.slot V hV) (ContinuousLinearMap.fst ℝ Slow ℝ)
      (fun _ ↦ 0) (fun _ ↦ rfl) (fun _ _ hz ↦ by simpa using hz.1)

/-- Two scalar families assemble into a plane-valued one. -/
private theorem PolynomialJets.vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Domain ι E} {f g : ι → E → ℝ}
    (hf : PolynomialJets D f) (hg : PolynomialJets D g) :
    PolynomialJets D (fun i x ↦ (!₂[f i x, g i x] : ℝ^2)) :=
  (hf.pair hg).clm MovingFrameODE.pairCLM

/-- Three scalar families assemble into a space-valued one. -/
private theorem PolynomialJets.vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Domain ι E} {f g h : ι → E → ℝ}
    (hf : PolynomialJets D f) (hg : PolynomialJets D g) (hh : PolynomialJets D h) :
    PolynomialJets D (fun i x ↦ (!₂[f i x, g i x, h i x] : ℝ^3)) :=
  (hf.pair (hg.vec2 hh)).clm MovingFrameODE.packCLM

/-- Per-label phase data for (7.3). The wave numbers are constants of the label and are not
differentiated; `p` may be the rounded frequency of `PhaseEstimates`. -/
structure PhaseFamily (ι : Type*) where
  /-- The small parameter `ε`. -/
  epsilon : ι → ℝ
  /-- The angular wave number `p`. -/
  p : ι → ℝ
  /-- The axial wave number `p_z`. -/
  pz : ι → ℝ
  /-- The radial offset `x₀`. -/
  x0 : ι → ℝ
  /-- The angle at which the normal is evaluated. -/
  theta : ι → ℝ
  /-- The base angular frequency `F`. -/
  F : ι → Slow → ℝ
  /-- The base axial frequency `G`. -/
  G : ι → Slow → ℝ

/-- The phase normal `n_Φ` of (7.4) on slot coordinates `(slow, v)`. -/
noncomputable def PhaseFamily.normal (a : PhaseFamily ι) (i : ι) (z : Slow × ℝ) : ℝ^3 :=
  PhaseCalculus.phaseNormal (a.epsilon i) (a.p i) (a.pz i) (a.x0 i) (a.F i) (a.G i)
    (z.1, (a.theta i, z.2))

/-- The pulse derivative `n_Φ'`. -/
noncomputable def PhaseFamily.velocity (a : PhaseFamily ι) (i : ι) (z : Slow × ℝ) : ℝ^3 :=
  PhaseCalculus.normalSlotDerivative (a.epsilon i) (a.p i) (a.pz i) (a.F i) (a.G i) z.1

/-- The base shear vector `(RF_R, G_R)`. -/
noncomputable def PhaseFamily.shear (a : PhaseFamily ι) (i : ι) (z : Slow × ℝ) : ℝ^2 :=
  PhaseEstimates.shearVector (a.F i) (a.G i) z.1

/-- If `F, G` have polynomial jets, the radius stays in an annulus `r ≤ |R| ≤ M`, and the pulse
coordinate is `O(S*)`, then `n_Φ`, `n_Φ'` and the shear have polynomial jets. -/
theorem PhaseFamily.polynomial_jets (a : PhaseFamily ι) (D : Domain ι Slow)
    (V : ι → Set ℝ) (hV : ∀ i, IsOpen (V i))
    (hF : PolynomialJets D a.F) (hG : PolynomialJets D a.G)
    {r M : ℝ} (hr : 0 < r) (hM : 1 ≤ M)
    (hconstant : ∀ i, |a.epsilon i| ≤ M ∧ |a.p i| ≤ M ∧ |a.pz i| ≤ M ∧ |a.x0 i| ≤ M)
    (heps : ∀ i, a.epsilon i ≠ 0)
    (hR : ∀ i, ∀ q ∈ D.carrier i, r ≤ |q.1| ∧ |q.1| ≤ M)
    (hslot : ∀ i, ∀ v ∈ V i, |v| ≤ M * D.scale i) :
    PolynomialJets (D.slot V hV) a.normal ∧
      PolynomialJets (D.slot V hV) a.velocity ∧
      PolynomialJets (D.slot V hV) a.shear := by
  have hpε : PolynomialJets (D.slot V hV) (fun i _ ↦ a.epsilon i) :=
    PolynomialJets.const_uniform _ hM (fun i ↦ by simpa using (hconstant i).1)
  have hpp : PolynomialJets (D.slot V hV) (fun i _ ↦ a.p i) :=
    PolynomialJets.const_uniform _ hM (fun i ↦ by simpa using (hconstant i).2.1)
  have hppz : PolynomialJets (D.slot V hV) (fun i _ ↦ a.pz i) :=
    PolynomialJets.const_uniform _ hM (fun i ↦ by simpa using (hconstant i).2.2.1)
  have hpx : PolynomialJets (D.slot V hV) (fun i _ ↦ a.x0 i) :=
    PolynomialJets.const_uniform _ hM (fun i ↦ by simpa using (hconstant i).2.2.2)
  have hpR : PolynomialJets D (fun _ q ↦ q.1) := by
    simpa only [ContinuousLinearMap.coe_fst', add_zero] using
      (PolynomialJets.affine (D := D) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
        (fun _ ↦ 0) (m := 0) hM (fun i q hq ↦ by simpa using (hR i q hq).2))
  have hpRi := (hpR.inv hr (fun i q hq ↦ (hR i q hq).1)
    (fun i q hq ↦ (hR i q hq).2)).lift_slot V hV
  have hpv : PolynomialJets (D.slot V hV) (fun _ z ↦ z.2) := by
    simpa only [ContinuousLinearMap.coe_snd', add_zero] using
      (PolynomialJets.affine (D := D.slot V hV) (ContinuousLinearMap.snd ℝ Slow ℝ)
        (fun _ ↦ 0) (m := 1) hM (fun i z hz ↦ by simpa [Domain.slot] using hslot i z.2 hz.2))
  have hFR := (hF.directional (1, (0, 0))).lift_slot V hV
  have hGR := (hG.directional (1, (0, 0))).lift_slot V hV
  have hFZ := (hF.directional (0, (1, 0))).lift_slot V hV
  have hGZ := (hG.directional (0, (1, 0))).lift_slot V hV
  -- The explicit normal (7.4) has no inverse power of `ε`, unlike the phase (7.3).
  have hexp : PolynomialJets (D.slot V hV) fun i z ↦ PhaseEstimates.explicitNormal (a.epsilon i)
      (a.p i) (a.pz i) (a.x0 i) z.1.1 z.2 (fderiv ℝ (a.F i) z.1 (1, (0, 0)))
      (fderiv ℝ (a.G i) z.1 (1, (0, 0))) (fderiv ℝ (a.F i) z.1 (0, (1, 0)))
      (fderiv ℝ (a.G i) z.1 (0, (1, 0))) := by
    simpa only [PhaseEstimates.explicitNormal, div_eq_mul_inv] using
      (hpx.sub (hpv.mul ((hpp.mul hFR).add (hppz.mul hGR)))).vec3 (hpp.mul hpRi)
        (hppz.sub ((hpε.mul hpv).mul ((hpp.mul hFZ).add (hppz.mul hGZ))))
  refine ⟨hexp.congr fun i z hz ↦ (PhaseCalculus.phaseNormal_formula (a.epsilon i) (a.p i)
      (a.pz i) (a.x0 i) (a.F i) (a.G i) (z.1, (a.theta i, z.2)) (heps i)
      (((hF.smooth i).contDiffAt ((D.isOpen i).mem_nhds hz.1)).differentiableAt (by simp))
      (((hG.smooth i).contDiffAt ((D.isOpen i).mem_nhds hz.1)).differentiableAt (by simp))).symm,
    ?_, ((hpR.lift_slot V hV).mul hFR).vec2 hGR⟩
  unfold PhaseFamily.velocity PhaseCalculus.normalSlotDerivative PhaseCalculus.slowR
    PhaseCalculus.slowZ
  simpa only [neg_mul] using
    ((hpp.mul hFR).add (hppz.mul hGR)).neg.vec3 (PolynomialJets.const_fixed 0)
      (hpε.mul ((hpp.mul hFZ).add (hppz.mul hGZ))).neg

end Phase

section Coefficients

variable {ι : Type*} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable {D : Domain ι (Q × ℝ)}

/-- Polynomial jets of every component of a `PrimaryODE.FrameData` family, together with the
nonvanishing of the eigenvector entry. `frameJets_ofNormalLocal` proves them from the jets of
the normal. -/
structure FrameJets (D : Domain ι (Q × ℝ)) (d : ι → PrimaryODE.FrameData Q) : Prop where
  /-- The tangential length. -/
  beta : PolynomialJets D (fun i ↦ (d i).beta)
  /-- Its pulse derivative. -/
  betaDot : PolynomialJets D (fun i ↦ (d i).betaDot)
  /-- The radial slope. -/
  rho : PolynomialJets D (fun i ↦ (d i).rho)
  /-- Its pulse derivative. -/
  rhoDot : PolynomialJets D (fun i ↦ (d i).rhoDot)
  /-- The frame rotation speed. -/
  rotation : PolynomialJets D (fun i ↦ (d i).rotation)
  /-- The base angular frequency. -/
  F : PolynomialJets D (fun i ↦ (d i).F)
  /-- The base shear vector. -/
  shear : PolynomialJets D (fun i ↦ (d i).shear)
  /-- The first frame vector. -/
  K : PolynomialJets D (fun i z ↦ (d i).frame z 0)
  /-- The second frame vector. -/
  N : PolynomialJets D (fun i z ↦ (d i).frame z 1)
  /-- `(1 + s_a²)⁻¹`. -/
  invDenom : PolynomialJets D (fun i z ↦ (1 + (d i).rho z ^ 2)⁻¹)
  /-- The reference eigenvalue. -/
  eigenvalue : PolynomialJets D (fun i ↦ (d i).eigenvalue)
  /-- The reference eigenvector entry. -/
  eigenvector : PolynomialJets D (fun i ↦ (d i).eigenvector)
  /-- Its reciprocal. -/
  invEigenvector : PolynomialJets D (fun i z ↦ ((d i).eigenvector z)⁻¹)
  /-- The pulse derivative rate of the eigenvector. -/
  eigenRate : PolynomialJets D (fun i ↦ (d i).eigenRate)
  /-- The viscosity coefficient. -/
  viscosity : PolynomialJets D (fun i ↦ (d i).viscosity)
  /-- The eigenvector entry never vanishes. -/
  eigenvector_ne_zero : ∀ i, ∀ z ∈ D.carrier i, (d i).eigenvector z ≠ 0

/-- Frame data with polynomial jets is smooth on each domain. -/
theorem FrameJets.smoothOn {d : ι → PrimaryODE.FrameData Q} (h : FrameJets D d) (i : ι) :
    (d i).SmoothOn (D.carrier i) := by
  refine ⟨h.beta.smooth i, h.betaDot.smooth i, h.rho.smooth i, h.rhoDot.smooth i,
    h.rotation.smooth i, h.F.smooth i, h.shear.smooth i, ?_, h.eigenvalue.smooth i,
    h.eigenvector.smooth i, h.eigenRate.smooth i, h.viscosity.smooth i, h.eigenvector_ne_zero i⟩
  intro k
  fin_cases k
  · exact h.K.smooth i
  · exact h.N.smooth i

/-- The four entries of the modal error matrix `E` of (7.10) have polynomial jets, from those of
the frame error coefficients `errorA`, `errorB`, `errorC`. -/
theorem FrameJets.modal_errors {d : ι → PrimaryODE.FrameData Q} (h : FrameJets D d) :
    PolynomialJets D (fun i ↦ (d i).error11) ∧
    PolynomialJets D (fun i ↦ (d i).error12) ∧
    PolynomialJets D (fun i ↦ (d i).error21) ∧
    PolynomialJets D (fun i ↦ (d i).error22) := by
  have hNt := h.N.clm (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have h2F := (PolynomialJets.const_fixed (D := D) (2 : ℝ)).mul h.F
  have hA : PolynomialJets D (fun i ↦ (d i).errorA) := by
    unfold PrimaryODE.FrameData.errorA
    simpa only [PrimaryODE.FrameData.errorA, MovingFrameODE.coeff11, div_eq_mul_inv] using
      (h.rho.mul ((h.K.inner h.shear).sub h.rhoDot)).mul h.invDenom
  have hB : PolynomialJets D (fun i ↦ (d i).errorB) := by
    unfold PrimaryODE.FrameData.errorB
    simpa only [PrimaryODE.FrameData.errorB, MovingFrameODE.coeff12,
      PiLp.proj_apply, div_eq_mul_inv] using ((h2F.mul hNt).sub
        (h.rho.mul h.rotation)).mul h.invDenom |>.sub (h.eigenvalue.mul h.invEigenvector)
  have hC : PolynomialJets D (fun i ↦ (d i).errorC) := by
    unfold PrimaryODE.FrameData.errorC
    simpa only [PrimaryODE.FrameData.errorC, MovingFrameODE.coeff21, PiLp.proj_apply] using
      (((h2F.mul hNt).add (h.N.inner h.shear)).neg.add (h.rho.mul h.rotation)).sub
        (h.eigenvalue.mul h.eigenvector)
  have hb := h.eigenvector.mul hB
  have hc := hC.mul h.invEigenvector
  unfold PrimaryODE.FrameData.error11 PrimaryODE.FrameData.error12 PrimaryODE.FrameData.error21
    PrimaryODE.FrameData.error22
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [MovingFrameODE.modal11, div_eq_mul_inv] using
      (((hA.add hb).add hc).sub h.eigenRate).div_const 2
  · simpa only [MovingFrameODE.modal12, div_eq_mul_inv] using
      (((hA.sub hb).add hc).add h.eigenRate).div_const 2
  · simpa only [MovingFrameODE.modal21, div_eq_mul_inv] using
      (((hA.add hb).sub hc).add h.eigenRate).div_const 2
  · simpa only [MovingFrameODE.modal22, div_eq_mul_inv] using
      (((hA.sub hb).sub hc).sub h.eigenRate).div_const 2

/-- The modal coefficient matrix of harmonic `j` has polynomial jets. -/
theorem FrameJets.coefficient {d : ι → PrimaryODE.FrameData Q} (h : FrameJets D d) (j : ℤ) :
    PolynomialJets D (fun i ↦ (d i).coefficient j) := by
  obtain ⟨h11, h12, h21, h22⟩ := h.modal_errors
  have hd := (PolynomialJets.const_fixed (D := D) ((j : ℝ) ^ 2)).mul h.viscosity
  have hh := (((((h.eigenvalue.sub hd).add h11).smul
    (PolynomialJets.const_fixed (GrowingMode.modalOperator 0 0 1 0 0 0))).add
      (h12.smul (PolynomialJets.const_fixed (GrowingMode.modalOperator 0 0 0 1 0 0)))).add
        (h21.smul (PolynomialJets.const_fixed (GrowingMode.modalOperator 0 0 0 0 1 0)))).add
          (((h.eigenvalue.neg.sub hd).add h22).smul
            (PolynomialJets.const_fixed (GrowingMode.modalOperator 0 0 0 0 0 1)))
  apply hh.congr
  intro i z _
  ext w k
  fin_cases k <;> simp [PrimaryODE.FrameData.coefficient, PrimaryODE.FrameData.damping,
    GrowingMode.modalOperator]

/-- Projecting a source with polynomial jets onto the frame and converting to the eigenbasis
keeps polynomial jets. -/
theorem FrameJets.forcing {d : ι → PrimaryODE.FrameData Q} (h : FrameJets D d)
    {f : ι → Q × ℝ → ℝ^3} (hf : PolynomialJets D f) :
    PolynomialJets D (fun i ↦ (d i).forcing (f i)) := by
  have ht : PolynomialJets D (fun i x ↦ MovingFrameODE.tail (f i x)) :=
    hf.clm MovingFrameODE.tailCLM
  have hr := hf.clm (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0)
  have hx : PolynomialJets D (fun i ↦ (d i).forceX (f i)) := by
    unfold PrimaryODE.FrameData.forceX
    simpa only [PrimaryODE.FrameData.forceX, PiLp.proj_apply, div_eq_mul_inv] using
      ((hr.sub (h.rho.mul (h.K.inner ht))).neg.mul h.invDenom)
  have hy : PolynomialJets D (fun i ↦ (d i).forceY (f i)) := (h.N.inner ht).neg
  have hdiv := hy.mul h.invEigenvector
  unfold PrimaryODE.FrameData.forcing
  simpa only [PrimaryODE.FrameData.forcing, div_eq_mul_inv] using
    ((hx.add hdiv).div_const 2).vec2 ((hx.sub hdiv).div_const 2)

/-- The frame data `PrimaryODE.FrameData.ofNormalLocal` built from a normal with polynomial jets
and `|n| ≤ M`, `|n_tan| ≥ b`, together with reference data with polynomial jets and a
separated eigenvector entry, has `FrameJets`. -/
private theorem frameJets_ofNormalLocal
    {n nDot : ι → Q × ℝ → ℝ^3} {F : ι → Q × ℝ → ℝ} {g : ι → Q × ℝ → ℝ^2}
    {lam h rate ν : ι → Q × ℝ → ℝ}
    (hn : PolynomialJets D n) (hd : PolynomialJets D nDot)
    (hF : PolynomialJets D F) (hg : PolynomialJets D g)
    (hlam : PolynomialJets D lam) (hh : PolynomialJets D h)
    (hrate : PolynomialJets D rate) (hν : PolynomialJets D ν)
    {b M bh H : ℝ} (hb : 0 < b) (hbh : 0 < bh)
    (hnlow : ∀ i, ∀ z ∈ D.carrier i, b ≤ ‖MovingFrameODE.tail (n i z)‖)
    (hnup : ∀ i, ∀ z ∈ D.carrier i, ‖n i z‖ ≤ M)
    (hhlow : ∀ i, ∀ z ∈ D.carrier i, bh ≤ |h i z|)
    (hhup : ∀ i, ∀ z ∈ D.carrier i, |h i z| ≤ H) :
    FrameJets D (fun i ↦ PrimaryODE.FrameData.ofNormalLocal
      (n i) (nDot i) (F i) (g i) (lam i) (h i) (rate i) (ν i)) := by
  have hmap (i) : MapsTo (n i) (D.carrier i) (normalRange b M) := fun x hx ↦
    ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hnup i x hx, hnlow i x hx⟩
  have comp {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : ℝ^3 → G}
      (hg : ContDiffOn ℝ ∞ g regularNormals) : PolynomialJets D (fun i x ↦ g (n i x)) :=
    hn.compact_comp (isClosed_singleton.isOpen_compl.preimage MovingFrameODE.tailCLM.continuous)
      hg ((isCompact_closedBall 0 M).inter_right
        (isClosed_le continuous_const MovingFrameODE.tailCLM.continuous.norm))
      (fun _ hz ↦ norm_pos_iff.mp (hb.trans_le hz.2)) hmap
  have hs : ContDiffOn ℝ ∞ MovingFrameODE.normalScale regularNormals := fun z hz ↦
    (MovingFrameODE.contDiffAt_normalScale contDiffAt_id hz).contDiffWithinAt
  have hr : ContDiffOn ℝ ∞ MovingFrameODE.radialSlope regularNormals := fun z hz ↦
    (MovingFrameODE.contDiffAt_radialSlope contDiffAt_id hz).contDiffWithinAt
  have hdinv : ContDiffOn ℝ ∞ (fun z ↦ (1 + MovingFrameODE.radialSlope z ^ 2)⁻¹)
      regularNormals := (contDiffOn_const.add (hr.pow 2)).inv (fun z _ ↦ by positivity)
  have pscale := comp hs
  have pinv := comp (g := fun z ↦ (MovingFrameODE.normalScale z)⁻¹)
    (hs.inv fun z hz ↦ (MovingFrameODE.normalScale_pos hz).ne')
  have prho := comp hr
  have pdenom := comp hdinv
  have pk := comp (g := MovingFrameODE.normalDirection) fun z hz ↦
    (MovingFrameODE.contDiffAt_normalDirection contDiffAt_id hz).contDiffWithinAt
  have pn := pk.clm MovingFrameODE.quarterTurn
  have pt : PolynomialJets D (fun i x ↦ MovingFrameODE.tail (n i x)) :=
    hn.clm MovingFrameODE.tailCLM
  have ptd : PolynomialJets D (fun i x ↦ MovingFrameODE.tail (nDot i x)) :=
    hd.clm MovingFrameODE.tailCLM
  have prd := hd.clm (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0)
  have psd : PolynomialJets D (fun i x ↦ PhaseEstimates.scaleDerivative (n i x) (nDot i x)) := by
    simpa only [PhaseEstimates.scaleDerivative, div_eq_mul_inv]
      using (pt.inner ptd).mul pinv
  have prhod : PolynomialJets D (fun i x ↦ PhaseEstimates.slopeDerivative (n i x) (nDot i x)) := by
    simpa only [PhaseEstimates.slopeDerivative, PiLp.proj_apply, div_eq_mul_inv]
      using (prd.sub (prho.mul psd)).mul pinv
  have pkd : PolynomialJets D (fun i x ↦ PhaseEstimates.directionDerivative (n i x)
    (nDot i x)) := by
    simpa only [PhaseEstimates.directionDerivative]
      using pinv.smul (ptd.sub (psd.smul pk))
  have hne (i) (z) (hz : z ∈ D.carrier i) : MovingFrameODE.tail (n i z) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le hb (hnlow i z hz))
  refine ⟨pscale, psd, prho, prhod, (pn.inner pkd), hF, hg,
    ?_, ?_, pdenom, hlam, hh, hh.inv hbh hhlow hhup, hrate, hν.mul hn.norm_sq, ?_⟩
  · apply pk.congr
    intro i z hz
    simp only [PrimaryODE.FrameData.ofNormalLocal, PrimaryODE.localFrame_eq (hne i z hz),
      MovingFrameODE.normalFrame_zero]
  · apply pn.congr
    intro i z hz
    simp only [PrimaryODE.FrameData.ofNormalLocal, PrimaryODE.localFrame_eq (hne i z hz),
      MovingFrameODE.normalFrame_one]
  · exact fun i z hz he ↦ not_le.2 hbh
      ((hhlow i z hz).trans_eq (by rw [show h i z = 0 from he, abs_zero]))

/-- Jets in the parameter `p` at fixed pulse time `v` share one constant and one power of `S*`,
independent of `v`. -/
theorem PolynomialJets.parameter_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → Q × ℝ → F} (hf : PolynomialJets D f) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ m : ℕ, ∀ i p v, (p, v) ∈ D.carrier i →
      ∀ k ≤ N, ‖iteratedFDeriv ℝ k (fun q ↦ f i (q, v)) p‖ ≤ C * D.scale i ^ m := by
  obtain ⟨C, hC, m, hm⟩ := hf.bound N
  let L := ContinuousLinearMap.inl ℝ Q ℝ
  refine ⟨C * (‖L‖ + 1) ^ N,
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by nlinarith [norm_nonneg L])), m, ?_⟩
  intro i p v hp k hk
  have hmap : L p + (0, v) ∈ D.carrier i := by simpa [L] using hp
  have hjet := norm_jet_comp_affine (D.isOpen i) (hf.smooth i) L (0, v) hmap k
  have hfac : ‖L‖ ^ k ≤ (‖L‖ + 1) ^ N :=
    (pow_le_pow_left₀ (norm_nonneg L) (by linarith) k).trans
      (pow_le_pow_right₀ (by nlinarith [norm_nonneg L]) hk)
  calc
    _ ≤ ‖iteratedFDeriv ℝ k (f i) (p, v)‖ * ‖L‖ ^ k := by simpa [L] using hjet
    _ ≤ (C * D.scale i ^ m) * (‖L‖ + 1) ^ N :=
      mul_le_mul (hm i k hk (p, v) hp) hfac (by positivity)
        (by have := le_trans zero_le_one (D.one_le_scale i); positivity)
    _ = _ := by ring

end Coefficients

section ReferenceBounds

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Domain ι E}

omit [NormedSpace ℝ E] in
/-- From the comparison `|n - (Bs, BK)| ≤ δ ≤ B/2` with `2b ≤ B ≤ M` and `|s| ≤ M`, the normal
satisfies `|n_tan| ≥ b` and `|n| ≤ M² + 3M`, the compact-range inputs of
`frameJets_ofNormalLocal`. -/
theorem normal_range_of_reference_close {n : ι → E → ℝ^3}
    (B : ι → ℝ) (K : ι → ℝ^2) (s δ : ι → E → ℝ)
    {b M : ℝ} (hb : 0 < b) (hM : 1 ≤ M)
    (hB : ∀ i, 2 * b ≤ B i ∧ B i ≤ M) (hK : ∀ i, ‖K i‖ = 1)
    (hs : ∀ i, ∀ z ∈ D.carrier i, |s i z| ≤ M)
    (hδ : ∀ i, ∀ z ∈ D.carrier i, δ i z ≤ B i / 2)
    (hclose : ∀ i, ∀ z ∈ D.carrier i,
      ‖n i z - MovingFrameODE.pack (B i * s i z) (B i • K i)‖ ≤ δ i z) :
    (∀ i, ∀ z ∈ D.carrier i, b ≤ ‖MovingFrameODE.tail (n i z)‖) ∧
      (∀ i, ∀ z ∈ D.carrier i, ‖n i z‖ ≤ M ^ 2 + 3 * M) := by
  have hBpos (i) : 0 < B i := lt_of_lt_of_le (by linarith) (hB i).1
  constructor
  · intro i z hz
    have h := (PhaseEstimates.normal_lower_bounds (hBpos i) (hK i) (hδ i z hz) (hclose i z hz)).1
    change b ≤ MovingFrameODE.normalScale (n i z)
    linarith [(hB i).1]
  · intro i z hz
    have hc (k : Fin 2) : |K i k| ≤ 1 := by
      simpa only [Real.norm_eq_abs, hK i] using PiLp.norm_apply_le (K i) k
    have href : ‖MovingFrameODE.pack (B i * s i z) (B i • K i)‖ ≤ M ^ 2 + 2 * M := by
      have hh := (PiLp.norm_le_sum_norm (MovingFrameODE.pack (B i * s i z) (B i • K i))).trans_eq
        (Fin.sum_univ_three _)
      change ‖MovingFrameODE.pack (B i * s i z) (B i • K i)‖ ≤
        |B i * s i z| + |B i * K i 0| + |B i * K i 1| at hh
      simp only [abs_mul, abs_of_pos (hBpos i)] at hh
      have h1 := mul_le_mul (hB i).2 (hs i z hz) (abs_nonneg _) (by linarith : 0 ≤ M)
      have h2 := mul_le_mul (hB i).2 (hc 0) (abs_nonneg _) (by linarith : 0 ≤ M)
      have h3 := mul_le_mul (hB i).2 (hc 1) (abs_nonneg _) (by linarith : 0 ≤ M)
      nlinarith
    have hh := norm_sub_le_norm_sub_add_norm_sub (n i z)
      (MovingFrameODE.pack (B i * s i z) (B i • K i)) 0
    simp only [sub_zero] at hh
    linarith [hclose i z hz, hδ i z hz, (hB i).2]

/-- `1 ≤ √(1+s²) ≤ 1 + |s|`. -/
theorem radius_bounds (s : ℝ) : 1 ≤ Real.sqrt (1 + s ^ 2) ∧
    Real.sqrt (1 + s ^ 2) ≤ 1 + |s| := by
  have hpos := Real.sqrt_nonneg (1 + s ^ 2)
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity)
  constructor <;> nlinarith [sq_nonneg s, sq_abs s, abs_nonneg s]

end ReferenceBounds

section ReferenceJets

variable {ι Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable {D : Domain ι (Q × ℝ)}

/-- The reference eigenvalue `λ(v)` of (7.10), the reference profile and its rate have polynomial
jets, and the profile is bounded above and away from zero. The four parameters are constants
of the label, and `|u/L| S* ≤ M` is the slot-length bound. -/
private theorem reference_jets (lam c0 u ell : ι → ℝ)
    {M b : ℝ} (hM : 1 ≤ M) (hb : 0 < b)
    (hlam : ∀ i, |lam i| ≤ M) (hc : ∀ i, b ≤ |c0 i| ∧ |c0 i| ≤ M)
    (hu : ∀ i, |u i| ≤ M) (hrate : ∀ i, |u i / ell i| * D.scale i ≤ M)
    (hslot : ∀ i, ∀ z ∈ D.carrier i, |z.2| ≤ M * D.scale i) :
    PolynomialJets D (fun i z ↦ ViscousPropagator.referenceEigenvalue (lam i) (u i) (ell i) z.2) ∧
    PolynomialJets D (fun i z ↦ PrimaryODE.referenceProfile (c0 i) (u i) (ell i) z.2) ∧
    PolynomialJets D (fun i z ↦ PrimaryODE.referenceProfileRate (u i) (ell i) z.2) ∧
    (∀ i, ∀ z ∈ D.carrier i, b ≤ |PrimaryODE.referenceProfile (c0 i) (u i) (ell i) z.2|) ∧
    (∀ i, ∀ z ∈ D.carrier i,
      |PrimaryODE.referenceProfile (c0 i) (u i) (ell i) z.2| ≤ M * (1 + M + M ^ 2)) := by
  have hq (i) : |u i / ell i| ≤ M := by
    nlinarith [hrate i, D.one_le_scale i, abs_nonneg (u i / ell i)]
  have pu := PolynomialJets.const_uniform (D := D) u hM (fun i ↦ by simpa using hu i)
  have pq := PolynomialJets.const_uniform (D := D) (fun i ↦ u i / ell i) hM
    (fun i ↦ by simpa only [Real.norm_eq_abs] using hq i)
  have plam := PolynomialJets.const_uniform (D := D) lam hM (fun i ↦ by simpa using hlam i)
  have pc := PolynomialJets.const_uniform (D := D) c0 hM (fun i ↦ by simpa using (hc i).2)
  have pv : PolynomialJets D (fun _ z ↦ z.2) := by
    simpa only [ContinuousLinearMap.coe_snd', add_zero] using
      (PolynomialJets.affine (D := D) (ContinuousLinearMap.snd ℝ Q ℝ)
        (fun _ ↦ 0) (m := 1) hM (fun i z hz ↦ by simpa using hslot i z hz))
  have heq (i) (z : Q × ℝ) : u i / 2 + (u i / ell i) * z.2 =
      PulseGrowth.slotMagnitude (u i) (ell i) z.2 := by
    unfold PulseGrowth.slotMagnitude
    ring
  have ps : PolynomialJets D (fun i z ↦ PulseGrowth.slotMagnitude (u i) (ell i) z.2) :=
    ((pu.div_const 2).add (pq.mul pv)).congr (fun i z _ ↦ heq i z)
  have hsb (i) (z : Q × ℝ) (hz : z ∈ D.carrier i) :
      |PulseGrowth.slotMagnitude (u i) (ell i) z.2| ≤ M + M ^ 2 := by
    rw [← heq i z]
    have h1 : |u i / 2| ≤ M := by rw [abs_div]; norm_num; linarith [hu i]
    have h2 : |(u i / ell i) * z.2| ≤ M ^ 2 := by
      rw [abs_mul]
      have hh := mul_le_mul_of_nonneg_left (hslot i z hz) (abs_nonneg (u i / ell i))
      have hh' := mul_le_mul_of_nonneg_right (hrate i) (show 0 ≤ M by linarith)
      nlinarith
    exact (abs_add_le _ _).trans (by linarith)
  have comp {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g univ) :
      PolynomialJets D fun i z ↦ g (PulseGrowth.slotMagnitude (u i) (ell i) z.2) :=
    ps.compact_comp isOpen_univ hg (isCompact_closedBall 0 (M + M ^ 2)) (subset_univ _)
      fun i z hz ↦ by
        simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hsb i z hz
  have hg : ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) univ :=
    (contDiffOn_const.add (contDiffOn_id.pow 2)).sqrt (fun x _ ↦ by positivity)
  have pr := comp hg
  have pri := comp (g := fun x ↦ (Real.sqrt (1 + x ^ 2))⁻¹)
    (hg.inv (fun x _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'))
  have pdi := comp (g := fun x ↦ (1 + x ^ 2)⁻¹)
    ((contDiffOn_const.add (contDiffOn_id.pow 2)).inv (fun x _ ↦ by positivity))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [ViscousPropagator.referenceEigenvalue, div_eq_mul_inv] using plam.mul pri
  · exact pc.mul pr
  · simpa only [PrimaryODE.referenceProfileRate, div_eq_mul_inv] using (ps.mul pq).mul pdi
  · intro i z _
    have h := (radius_bounds (PulseGrowth.slotMagnitude (u i) (ell i) z.2)).1
    simp only [PrimaryODE.referenceProfile, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [(hc i).1, abs_nonneg (c0 i)]
  · intro i z hz
    have h := (radius_bounds (PulseGrowth.slotMagnitude (u i) (ell i) z.2)).2.trans
      (add_le_add_right (hsb i z hz) 1)
    simp only [PrimaryODE.referenceProfile, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hh := mul_le_mul (hc i).2 h (Real.sqrt_nonneg _) (show 0 ≤ M by linarith)
    nlinarith

end ReferenceJets

section Assembly

variable {ι : Type*}

/-- The frame data of a phase family: the frame from `n_Φ` and `n_Φ'`, with the reference
eigenvalue and profile of the label. -/
noncomputable def PhaseFamily.frameData (a : PhaseFamily ι)
    (lam c0 u ell ν : ι → ℝ) (i : ι) : PrimaryODE.FrameData Slow :=
  PrimaryODE.FrameData.ofNormalLocal (a.normal i) (a.velocity i)
    (fun z ↦ a.F i z.1) (a.shear i)
    (fun z ↦ ViscousPropagator.referenceEigenvalue (lam i) (u i) (ell i) z.2)
    (fun z ↦ PrimaryODE.referenceProfile (c0 i) (u i) (ell i) z.2)
    (fun z ↦ PrimaryODE.referenceProfileRate (u i) (ell i) z.2)
    (fun _ ↦ ν i)

/-- The frame data of a phase family has polynomial jets, given jets of the base, bounds on the
label constants, and the zeroth-order comparison `|n_Φ - B_s(s, K)| ≤ δ ≤ B/2` from
`PhaseEstimates.phaseNormal_estimates`. The lower bound on `|n_tan|` is derived here. -/
theorem PhaseFamily.frameData_jets_of_phase_comparison
    (a : PhaseFamily ι) (D : Domain ι Slow) (V : ι → Set ℝ) (hV : ∀ i, IsOpen (V i))
    (lam c0 u ell ν B : ι → ℝ) (K : ι → ℝ^2) (s δ : ι → Slow × ℝ → ℝ)
    (hF : PolynomialJets D a.F) (hG : PolynomialJets D a.G)
    {r b M : ℝ} (hr : 0 < r) (hb : 0 < b) (hM : 1 ≤ M)
    (hconstant : ∀ i, |a.epsilon i| ≤ M ∧ |a.p i| ≤ M ∧ |a.pz i| ≤ M ∧ |a.x0 i| ≤ M)
    (heps : ∀ i, a.epsilon i ≠ 0)
    (hR : ∀ i, ∀ q ∈ D.carrier i, r ≤ |q.1| ∧ |q.1| ≤ M)
    (hslot : ∀ i, ∀ v ∈ V i, |v| ≤ M * D.scale i)
    (hlam : ∀ i, |lam i| ≤ M) (hc : ∀ i, b ≤ |c0 i| ∧ |c0 i| ≤ M)
    (hu : ∀ i, |u i| ≤ M) (hrate : ∀ i, |u i / ell i| * D.scale i ≤ M)
    (hν : ∀ i, |ν i| ≤ M)
    (hB : ∀ i, 2 * b ≤ B i ∧ B i ≤ M) (hK : ∀ i, ‖K i‖ = 1)
    (hs : ∀ i, ∀ z ∈ (D.slot V hV).carrier i, |s i z| ≤ M)
    (hδ : ∀ i, ∀ z ∈ (D.slot V hV).carrier i, δ i z ≤ B i / 2)
    (hclose : ∀ i, ∀ z ∈ (D.slot V hV).carrier i,
      ‖a.normal i z - MovingFrameODE.pack (B i * s i z) (B i • K i)‖ ≤ δ i z) :
    FrameJets (D.slot V hV) (a.frameData lam c0 u ell ν) := by
  obtain ⟨hn, hd, hg⟩ := a.polynomial_jets D V hV hF hG hr hM hconstant heps hR hslot
  obtain ⟨hnlow, hnup⟩ := normal_range_of_reference_close (D := D.slot V hV)
    B K s δ hb hM hB hK hs hδ hclose
  obtain ⟨hl, hh, hq, hhlow, hhup⟩ := reference_jets (D := D.slot V hV)
    lam c0 u ell hM hb hlam hc hu hrate (fun i z hz ↦ hslot i z.2 hz.2)
  have hνj := PolynomialJets.const_uniform (D := D.slot V hV) ν hM
    (fun i ↦ by simpa only [Real.norm_eq_abs] using hν i)
  exact frameJets_ofNormalLocal hn hd (hF.lift_slot V hV) hg hl hh hq hνj
    hb hb hnlow hnup hhlow hhup

end Assembly

end NavierStokes.PhaseJetBounds
