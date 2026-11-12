/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Layer.TimeRates.T3.FrozenRows

/-!
# The envelope time bound and the quadratic temperature row

Defines the envelope time bound `EnvTimeBoundAt`, the time version of `EnvBoundAt` for piece `i` at
time `t`, and derives from it the envelope time rows `EnvTimeRows` of each coefficient
(`envTimeRows_of_envTimeBound`). Monotonicity, zero and sum lemmas for these rows and a bound on
the double phase convolution `phaseConv2` give the time rows of the quadratic row of the
temperature error (`timeRows_rowTh_quad`), the time version of `cnorm_ftTh_quad_le`. The last two
lemmas start the Taylor row: Taylor polynomials are linear and commute with time derivatives
(`timeRows_rowTh_taylor_aux_tayLin`, `timeRows_rowTh_taylor_aux_tayComm`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The time version of the envelope bound `EnvBoundAt` of Lemma 4.7 for piece `i` at time `t`, in
order `j'` in time and `k` in space: the `j'`-th time derivative of each temperature coefficient is
at most `Cp (j' + k) (log N)^Cp(j' + k) L^j' envScale_i(t) N^(2β(k + j'))` in `C^k`, and that of
each vorticity coefficient of harmonic `l` at most `ν l` times that. Each time derivative costs
`L N^(2β)`. -/
@[expose] def EnvTimeBoundAt (Pr : Profiles) (p : LayerParams) {κ : ℝ} {B : Background}
    (R : RecipeKin κ p.M B) (Nprev : ℝ)
    (Cp : ℕ → ℝ) (L : ℝ) (i j' k : ℕ) (t : ℝ) : Prop :=
  ∀ (l : ℕ) (q : Fin 2),
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
      (piece Pr p R Nprev i).th.g l q s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * L ^ j' *
        envScale p R i t * lamPow p (k + j')) ∧
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
      (piece Pr p R Nprev i).om.g l q s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (B.nu κ p.N * l *
        (Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * L ^ j' * envScale p R i t * lamPow p (k + j')))

/-- Envelope time rows of a coefficient pair from bounds on its time derivatives, when the supports
stay in closed sets inside the ball of radius `γ* ℓ` that a point cannot enter at an instant. -/
theorem envTimeRows_of_timeBound {a b : ℝ} (hab : a < b) (p : LayerParams) (hN : Real.exp 1 ≤ p.N)
    (hγ1 : 1 ≤ p.gammaStar) {ν : ℝ} (hν : 0 ≤ ν) {E : ℝ → ℝ} (hE : ∀ t ∈ Icc a b, 0 ≤ E t)
    {gθ gω : ℝ → R2 → ℝ} (hθs : EnvSmooth (Icc a b) gθ) (hωs : EnvSmooth (Icc a b) gω)
    (S : ℝ → Set R2)
    (hSc : ∀ t ∈ Icc a b, IsClosed (S t))
    (hSb : ∀ t ∈ Icc a b, S t ⊆ Metric.ball 0 (p.gammaStar * p.ell))
    (hSev : ∀ t ∈ Icc a b, ∀ x ∉ S t, ∀ᶠ s in nhdsWithin t (Icc a b), x ∉ S s)
    (hθS : ∀ s ∈ Icc a b, tsupport (gθ s) ⊆ S s) (hωS : ∀ s ∈ Icc a b, tsupport (gω s) ⊆ S s)
    {Cp : ℕ → ℝ} (hCp : ∀ n, 0 ≤ Cp n) {Lr : ℝ} (hLr : 0 ≤ Lr) (jtop imax : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (hB : ∀ n ≤ jtop, ∀ k ≤ imax, ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ gθ s x) (Icc a b) t) ≤
        ENNReal.ofReal (Cp (n + k) * Real.log p.N ^ Cp (n + k) * Lr ^ n * E t * lamPow p (k + n)) ∧
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ gω s x) (Icc a b) t) ≤
        ENNReal.ofReal (ν * l * (Cp (n + k) * Real.log p.N ^ Cp (n + k) * Lr ^ n *
          E t * lamPow p (k + n)))) :
    EnvTimeRows (Icc a b) gθ (p.gammaStar * p.ell)
        (fun n t ↦ (∑ k ∈ Finset.range (imax + 1), Cp (n + k)) *
          Real.log p.N ^ (∑ k ∈ Finset.range (imax + 1), Cp (n + k)) * Lr ^ n * E t * lamPow p n)
        (p.N ^ (2 * p.β)) (p.N * l) jtop imax ∧
      EnvTimeRows (Icc a b) gω (p.gammaStar * p.ell)
        (fun n t ↦ ν * l * ((∑ k ∈ Finset.range (imax + 1), Cp (n + k)) *
          Real.log p.N ^ (∑ k ∈ Finset.range (imax + 1), Cp (n + k)) * Lr ^ n * E t * lamPow p n))
        (p.N ^ (2 * p.β)) (p.N * l) jtop imax := by
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hN
  have hlog : 1 ≤ Real.log p.N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN
  have hN1le : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hN
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  set Cfold : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (imax + 1), Cp (n + k)
  have hCfold0 : ∀ n, 0 ≤ Cfold n := fun n ↦ Finset.sum_nonneg fun k _ ↦ hCp _
  have hCpCfold : ∀ n, ∀ k ≤ imax, Cp (n + k) ≤ Cfold n := fun n k hk ↦
    Finset.single_le_sum (f := fun k ↦ Cp (n + k)) (fun k _ ↦ hCp _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hkey : ∀ n, ∀ k ≤ imax, Cp (n + k) * Real.log p.N ^ Cp (n + k) ≤
      Cfold n * Real.log p.N ^ Cfold n :=
    fun n k hk ↦ mul_le_mul (hCpCfold n k hk)
      (Real.rpow_le_rpow_of_exponent_le hlog (hCpCfold n k hk))
      (Real.rpow_nonneg hlog0 _) (hCfold0 n)
  have hlam_split : ∀ n k : ℕ, lamPow p (k + n) = lamPow p n * (p.N ^ (2 * p.β)) ^ k := by
    intro n k
    unfold lamPow
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
    congr 1; push_cast; ring
  have one_le_lam : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1le (by linarith only [p.β_pos])
  have lam_le : p.N ^ (2 * p.β) ≤ p.N * l := by
    have h1 : p.N ^ (2 * p.β) ≤ p.N := by
      conv_rhs => rw [← Real.rpow_one p.N]
      exact Real.rpow_le_rpow_of_exponent_le hN1le (by linarith only [p.β_le])
    exact h1.trans (le_mul_of_one_le_right hNpos.le (by exact_mod_cast hl))
  have lam_ell : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell) := by
    unfold LayerParams.ell
    rw [show p.N ^ (2 * p.β) * (p.gammaStar * p.N ^ (-(2 * p.β))) =
      p.gammaStar * (p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β))) by ring, ← Real.rpow_add hNpos]
    simp only [add_neg_cancel, Real.rpow_zero, mul_one]
    exact hγ1
  have hsuppT : ∀ (g : ℝ → R2 → ℝ), (∀ s ∈ Icc a b, tsupport (g s) ⊆ S s) →
      ∀ (n : ℕ), ∀ t ∈ Icc a b,
        tsupport (fun x ↦ iteratedDerivWithin n (fun s ↦ g s x) (Icc a b) t) ⊆
          Metric.ball 0 (p.gammaStar * p.ell) := by
    intro g hg n t ht
    refine (closure_minimal (fun x hx ↦ ?_) (hSc t ht)).trans (hSb t ht)
    by_contra hx'
    apply hx
    change iteratedDerivWithin n (fun s ↦ g s x) (Icc a b) t = 0
    have hev : (fun s ↦ g s x) =ᶠ[nhdsWithin t (Icc a b)] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hSev t ht x hx', self_mem_nhdsWithin] with s hs1 hs2
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hs1 (hg s hs2 h)
    have h0 : g t x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx' (hg t ht h)
    rw [hev.iteratedDerivWithin_eq (by simpa using h0), iteratedDerivWithin_const]
    split_ifs <;> rfl
  constructor
  · refine ⟨hθs, fun n hn t ht ↦ ?_⟩
    exact {
      smooth := timeRows_mul_fun_aux_xsmooth hab _ hθs n t ht
      supp := hsuppT _ hθS n t ht
      G0_nonneg := by
        have := hCfold0 n; have := hE t ht; have : 0 ≤ lamPow p n := by unfold lamPow; positivity
        positivity
      one_le_lam := one_le_lam
      lam_le := lam_le
      lam_ell := lam_ell
      bound := fun k hk ↦ by
        refine ((hB n hn k hk t ht).1).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hlam_split n k]
        have h0 : 0 ≤ Lr ^ n * E t * (lamPow p n * (p.N ^ (2 * p.β)) ^ k) := by
          have := hE t ht; have : 0 ≤ lamPow p n := by unfold lamPow; positivity
          positivity
        calc Cp (n + k) * Real.log p.N ^ Cp (n + k) * Lr ^ n * E t * (lamPow p n *
            (p.N ^ (2 * p.β)) ^ k)
            = Cp (n + k) * Real.log p.N ^ Cp (n + k) *
              (Lr ^ n * E t * (lamPow p n * (p.N ^ (2 * p.β)) ^ k)) := by
              linarith
          _ ≤ Cfold n * Real.log p.N ^ Cfold n *
              (Lr ^ n * E t * (lamPow p n * (p.N ^ (2 * p.β)) ^ k)) :=
              mul_le_mul_of_nonneg_right (hkey n k hk) h0
          _ = Cfold n * Real.log p.N ^ Cfold n * Lr ^ n * E t * lamPow p n *
              (p.N ^ (2 * p.β)) ^ k := by ring }
  · refine ⟨hωs, fun n hn t ht ↦ ?_⟩
    exact {
      smooth := timeRows_mul_fun_aux_xsmooth hab _ hωs n t ht
      supp := hsuppT _ hωS n t ht
      G0_nonneg := by
        have := hCfold0 n; have := hE t ht; have : 0 ≤ lamPow p n := by unfold lamPow; positivity
        positivity
      one_le_lam := one_le_lam
      lam_le := lam_le
      lam_ell := lam_ell
      bound := fun k hk ↦ by
        refine ((hB n hn k hk t ht).2).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hlam_split n k]
        have h0 : 0 ≤ Lr ^ n * E t * (lamPow p n * (p.N ^ (2 * p.β)) ^ k) := by
          have := hE t ht; have : 0 ≤ lamPow p n := by unfold lamPow; positivity
          positivity
        have hνl : 0 ≤ ν * l := mul_nonneg hν hl0
        calc ν * l * (Cp (n + k) * Real.log p.N ^ Cp (n + k) * Lr ^ n * E t *
              (lamPow p n * (p.N ^ (2 * p.β)) ^ k))
            = ν * l * (Cp (n + k) * Real.log p.N ^ Cp (n + k)) *
                (Lr ^ n * E t * (lamPow p n * (p.N ^ (2 * p.β)) ^ k)) := by ring
          _ ≤ ν * l * (Cfold n * Real.log p.N ^ Cfold n) *
                (Lr ^ n * E t * (lamPow p n * (p.N ^ (2 * p.β)) ^ k)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hkey n k hk) hνl) h0
          _ = ν * l * (Cfold n * Real.log p.N ^ Cfold n * Lr ^ n * E t * lamPow p n) *
                (p.N ^ (2 * p.β)) ^ k := by ring }

/-- Above a threshold, the time envelope bounds of piece `i ≥ 1` up to `jtop` time and `imax` space
derivatives give envelope time rows `EnvTimeRows` for each coefficient of harmonic `l ≥ 1`, on the
ball of radius `γ* ℓ` with scale `N^(2β)` and frequency `N l`. The size of order `n` is
`∑_(k ≤ imax) Cp (n + k)` times the matching power of `log N` times `Lr^n envScale_i(t) N^(2βn)`,
with the factor `ν l` for the vorticity. -/
theorem envTimeRows_of_envTimeBound (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (Cp : ℕ → ℝ) (Lr : ℝ) (i jtop imax : ℕ), 1 ≤ i → (∀ n, 0 ≤ Cp n) → 0 ≤ Lr →
      (∀ n ≤ jtop, ∀ k ≤ imax, ∀ t ∈ Icc B.tIn B.τ, EnvTimeBoundAt Pr p R Nprev Cp Lr i n k t) →
      ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).th.g l q) (p.gammaStar * p.ell)
          (fun n t ↦ (∑ k ∈ Finset.range (imax + 1), Cp (n + k)) *
            Real.log p.N ^ (∑ k ∈ Finset.range (imax + 1), Cp (n + k)) * Lr ^ n *
              envScale p R i t * lamPow p n)
          (p.N ^ (2 * p.β)) (p.N * l) jtop imax ∧
        EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).om.g l q) (p.gammaStar * p.ell)
          (fun n t ↦ B.nu κ p.N * l * ((∑ k ∈ Finset.range (imax + 1), Cp (n + k)) *
            Real.log p.N ^ (∑ k ∈ Finset.range (imax + 1), Cp (n + k)) * Lr ^ n *
              envScale p R i t * lamPow p n))
          (p.N ^ (2 * p.β)) (p.N * l) jtop imax := by
  obtain ⟨N1, hN1⟩ := piece_jointSmooth Pr β Cg
  refine ⟨N1, fun p hpβ hpN κ B R K Nprev hG hS hA Cp Lr i jtop imax hi hCp hLr hB l hl q ↦ ?_⟩
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hDc := (continuousOn_D_hasFDerivAt_U B hS.wf).1
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold LayerParams.gammaStar
    rw [le_div_iff₀ hG.psi0_pos]; linarith only [hG.psi0_le]
  obtain ⟨hθs, hωs, -, -⟩ := hN1 p hpβ hpN R K Nprev hG hS i hi l q
  exact envTimeRows_of_timeBound hab p hG.N_ge hγ1
      (env_basic_pos p R hG hA 1 B.tIn ⟨le_rfl, hab.le⟩).2.2.1
    (fun t ht ↦ (env_basic_pos p R hG hA i t ht).2.2.2) hθs hωs (seedSupp Pr p R)
    (fun t _ ↦ (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous)
    (fun t ht ↦ (layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht).2)
    (fun t ht x hx ↦ R.layerKin.eventually_notMem_seed Pr p hab hDc ht hx)
    (fun s hs ↦ ((layer_tsupport_subset_seedSupp Pr p R K Nprev hS s hs).1 i hi l q).1)
    (fun s hs ↦ ((layer_tsupport_subset_seedSupp Pr p R K Nprev hS s hs).1 i hi l q).2.1) hCp
      hLr jtop imax hl
    (fun n hn k hk t ht ↦ hB n hn k hk t ht l q)

/-- Phase time rows of order `jm` are phase time rows of every lower order. -/
theorem timeRows_rowTh_quad_aux_ptrMono {J : Set ℝ} {X : ℝ → R2 → ℝ} {r : ℝ}
    {jm jm' : ℕ} {Ξ₀ μ Θ : ℝ}
    (h : PhaseTimeRows J X r jm Ξ₀ μ Θ) (hle : jm' ≤ jm) : PhaseTimeRows J X r jm' Ξ₀ μ Θ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun n hn hn' t ht w y hy ↦
    h.2.2.2.2 n hn (hn'.trans hle) t ht w y hy⟩

/-- `EnvTimeBoundAt` with a constant `C₀` implies it with every larger constant `C' ≥ 0`. -/
theorem timeRows_rowTh_quad_aux_etbMono (Pr : Profiles) (p : LayerParams) {κ : ℝ} {B : Background}
    (R : RecipeKin κ p.M B) (Nprev : ℝ) {C₀ C' Lr : ℝ} {i n k : ℕ} {t : ℝ}
    (hlog : 1 ≤ Real.log p.N) (hC' : 0 ≤ C')
    (hle : C₀ ≤ C') (hLr : 0 ≤ Lr) (henv : 0 ≤ envScale p R i t) (hν : 0 ≤ B.nu κ p.N)
    (h : EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C₀) Lr i n k t) :
      EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C') Lr i n k t := by
  intro l q
  obtain ⟨h1, h2⟩ := h l q
  have hNpos : 0 < p.N := p.N_pos
  have hlp : 0 ≤ lamPow p (k + n) := Real.rpow_nonneg hNpos.le _
  have hc := mul_rpow_le_mul_rpow_of_le (max_le hle hC') hlog
  have hrest : 0 ≤ Lr ^ n * envScale p R i t * lamPow p (k + n) := by positivity
  have hm : C₀ * Real.log p.N ^ C₀ * Lr ^ n * envScale p R i t * lamPow p (k + n) ≤
      C' * Real.log p.N ^ C' * Lr ^ n * envScale p R i t * lamPow p (k + n) := by nlinarith
  exact ⟨h1.trans (ENNReal.ofReal_le_ofReal hm),
    h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm (by positivity)))⟩

/-- A finite sum `∑_(i < M) u i` of jointly smooth fields is jointly smooth, is `C^n` in time at
each point, and its `n`-th time derivative is the sum of the `n`-th time derivatives. -/
theorem timeRows_rowTh_quad_aux_dsum {a b : ℝ} (hab : a < b) (u : ℕ → ℝ → R2 → ℝ) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b) :
    ∀ M : ℕ, (∀ i < M, EnvSmooth (Icc a b) (u i)) →
      EnvSmooth (Icc a b) (fun s x ↦ ∑ i ∈ Finset.range M, u i s x) ∧
      (∀ x : R2, ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ ∑ i ∈ Finset.range M, u i s x) (Icc a b) t) ∧
      (fun x ↦ iteratedDerivWithin n (fun s ↦ ∑ i ∈ Finset.range M, u i s x) (Icc a b) t) =
        fun x ↦ ∑ i ∈ Finset.range M, iteratedDerivWithin n (fun s ↦ u i s x) (Icc a b) t := by
  intro M
  induction M with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty]
    refine ⟨contDiffOn_const, fun _ ↦ contDiffWithinAt_const, ?_⟩
    funext x; rw [iteratedDerivWithin_const]; split_ifs <;> rfl
  | succ M ih =>
    intro hs
    obtain ⟨h1, h2, h3⟩ := ih (fun i hi ↦ hs i (by omega))
    have hM := hs M (by omega)
    have hUq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    have hfun : (fun s x ↦ ∑ i ∈ Finset.range (M + 1), u i s x) =
        fun s x ↦ (∑ i ∈ Finset.range M, u i s x) + u M s x := by
      funext s x; rw [Finset.sum_range_succ]
    have hcM : ∀ x, ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ u M s x) (Icc a b) t := fun x ↦
      ((timeRows_mul_fun_aux_tslice hab (u M) hM x) t ht).of_le (by exact_mod_cast le_top)
    refine ⟨by rw [hfun]; exact h1.add hM, fun x ↦ ?_, ?_⟩
    · have := (h2 x).add (hcM x)
      simp only [Finset.sum_range_succ]
      exact this
    · funext x
      simp only [Finset.sum_range_succ]
      have e := iteratedDerivWithin_fun_add ht hUq (h2 x) (hcM x)
      rw [e, show iteratedDerivWithin n (fun s ↦ ∑ i ∈ Finset.range M, u i s x) (Icc a b) t =
        ∑ i ∈ Finset.range M, iteratedDerivWithin n (fun s ↦ u i s x) (Icc a b)
          t from congrFun h3 x]

/-- Envelope time rows stay true for larger bounds `G'`. -/
theorem timeRows_rowTh_quad_aux_etrMono {J : Set ℝ} {g : ℝ → R2 → ℝ} {ℓ' : ℝ}
    {G G' : ℕ → ℝ → ℝ} {lam Nl : ℝ}
    {jm imax : ℕ} (h : EnvTimeRows J g ℓ' G lam Nl jm imax)
    (hle : ∀ n ≤ jm, ∀ t ∈ J, G n t ≤ G' n t) :
    EnvTimeRows J g ℓ' G' lam Nl jm imax :=
  ⟨h.1, fun n hn t ht ↦ envHyp_mono_size (h.2 n hn t ht) (hle n hn t ht)⟩

/-- The zero envelope has envelope time rows with every nonnegative bound `G`, given the side
conditions `1 ≤ λ ≤ N l` and `λ ℓ' ≥ 1`. -/
theorem timeRows_rowTh_quad_aux_etrZero {a b : ℝ} {ℓ' : ℝ} {G : ℕ → ℝ → ℝ}
    {lam Nl : ℝ} {jm imax : ℕ}
    (hG : ∀ n t, 0 ≤ G n t) (hlam1 : 1 ≤ lam) (hlamN : lam ≤ Nl) (hlamℓ : 1 ≤ lam * ℓ') :
    EnvTimeRows (Icc a b) (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) ℓ' G lam Nl jm imax := by
  refine ⟨contDiffOn_const, fun n _ t _ ↦ ?_⟩
  have h0 : (fun _ : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t) = fun _ ↦ 0 := by
    norm_num
  rw [h0]
  exact envHyp_zero_of_nonneg (hG n t) hlam1 hlamN hlamℓ

/-- A sum of `M` envelopes that all have envelope time rows with the bound `G` has envelope time
rows with the bound `M G`. -/
theorem timeRows_rowTh_quad_aux_etrSum {a b : ℝ} (hab : a < b) {ℓ' : ℝ} {G : ℕ → ℝ → ℝ} {lam Nl : ℝ}
    {jm imax : ℕ} (f : ℕ → ℝ → R2 → ℝ) (M : ℕ) (hG : ∀ n t, 0 ≤ G n t) (hlam1 : 1 ≤ lam)
    (hlamN : lam ≤ Nl)
    (hlamℓ : 1 ≤ lam * ℓ') (h : ∀ i < M, EnvTimeRows (Icc a b) (f i) ℓ' G lam Nl jm imax) :
    EnvTimeRows (Icc a b) (fun s x ↦ ∑ i ∈ Finset.range M, f i s x) ℓ' (fun n t ↦ M * G n t) lam
      Nl jm imax := by
  refine ⟨(timeRows_rowTh_quad_aux_dsum hab f 0 a (left_mem_Icc.2 hab.le) M
      (fun i hi ↦ (h i hi).1)).1,
    fun n hn t ht ↦ ?_⟩
  obtain ⟨-, -, e⟩ := timeRows_rowTh_quad_aux_dsum hab f n t ht M (fun i hi ↦ (h i hi).1)
  rw [e]
  exact envHyp_sum_range (fun i x ↦
      iteratedDerivWithin n (fun s ↦ f i s x) (Icc a b) t) M (hG n t)
    hlam1 hlamN hlamℓ (fun i hi ↦ (h i hi).2 n hn t ht)

/-- Bound on the double phase convolution `phaseConv2 G1 G2 R n t` when `G_k a t ≤ A_k (ρ θ)^a` and
`R ≤ ρ σ` with `θ, σ ≥ 1`: it is at most `(n + 1)² A1 A2 ρ^n (θ σ)^n`. -/
theorem timeRows_rowTh_quad_aux_pc2geo (G1 G2 : ℕ → ℝ → ℝ) (R A1 A2 ρ θ σ : ℝ) (n : ℕ) (t : ℝ)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hρ : 0 ≤ ρ) (hθ : 1 ≤ θ) (hσ : 1 ≤ σ) (hR0 : 0 ≤ R)
    (hR : R ≤ ρ * σ)
    (h1 : ∀ a ≤ n, 0 ≤ G1 a t ∧ G1 a t ≤ A1 * (ρ * θ) ^ a)
    (h2 : ∀ a ≤ n, 0 ≤ G2 a t ∧ G2 a t ≤ A2 * (ρ * θ) ^ a) :
    phaseConv2 G1 G2 R n t ≤ ((n : ℝ) + 1) ^ 2 * (A1 * A2 * (ρ ^ n * (θ * σ) ^ n)) := by
  unfold phaseConv2
  have hK0 : 0 ≤ A1 * A2 * (ρ ^ n * (θ * σ) ^ n) := by positivity
  have hterm : ∀ a ∈ Finset.range (n + 1), ∀ b ∈ Finset.range (n + 1 - a),
      G1 a t * G2 b t * R ^ (n - a - b) ≤ A1 * A2 * (ρ ^ n * (θ * σ) ^ n) := by
    intro a ha b hb
    have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hb' : a + b ≤ n := by have := Finset.mem_range.1 hb; omega
    obtain ⟨_, g1⟩ := h1 a ha'
    obtain ⟨g20, g2⟩ := h2 b (by omega)
    have hRp : R ^ (n - a - b) ≤ (ρ * σ) ^ (n - a - b) := pow_le_pow_left₀ hR0 hR _
    have e : a + b + (n - a - b) = n := by omega
    have hθp : θ ^ (a + b) ≤ θ ^ n := pow_le_pow_right₀ hθ hb'
    have hσp : σ ^ (n - a - b) ≤ σ ^ n := pow_le_pow_right₀ hσ (by omega)
    calc G1 a t * G2 b t * R ^ (n - a - b) ≤ (A1 * (ρ * θ) ^ a) * (A2 * (ρ * θ) ^ b) *
          (ρ * σ) ^ (n - a - b) :=
          mul_le_mul (mul_le_mul g1 g2 g20 (by positivity)) hRp (pow_nonneg hR0 _) (by positivity)
      _ = A1 * A2 * (ρ ^ (a + b + (n - a - b)) * (θ ^ (a + b) * σ ^ (n - a - b))) := by ring
      _ = A1 * A2 * (ρ ^ n * (θ ^ (a + b) * σ ^ (n - a - b))) := by rw [e]
      _ ≤ A1 * A2 * (ρ ^ n * (θ ^ n * σ ^ n)) := by
          have h3 : θ ^ (a + b) * σ ^ (n - a - b) ≤ θ ^ n * σ ^ n :=
            mul_le_mul hθp hσp (by positivity) (by positivity)
          have h4 : 0 ≤ A1 * A2 * ρ ^ n := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h3 h4]
      _ = A1 * A2 * (ρ ^ n * (θ * σ) ^ n) := by rw [mul_pow]
  calc ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a), G1 a t * G2 b t * R ^ (n - a - b)
      ≤ ∑ a ∈ Finset.range (n + 1), ∑ _ ∈ Finset.range (n + 1 - a),
        A1 * A2 * (ρ ^ n * (θ * σ) ^ n) :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hterm a ha b hb
    _ ≤ ∑ _ ∈ Finset.range (n + 1), ∑ _ ∈ Finset.range (n + 1), A1 * A2 * (ρ ^ n * (θ * σ) ^ n) :=
        Finset.sum_le_sum fun a _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ ↦ hK0)
    _ = ((n : ℝ) + 1) ^ 2 * (A1 * A2 * (ρ ^ n * (θ * σ) ^ n)) := by cas

/-- The partial sum `Z 1 + ... + Z nn` of the pieces of the family `pieceFam jj`, for `nn ≤ jj`, has
no harmonic zero, at most `2^nn` harmonics, and envelope time rows with the bound `nn G` (and
`ν nn G l` for the vorticity) when pieces `1` to `nn` have rows `G` (and `ν G l`). -/
theorem timeRows_rowTh_quad_aux_sumEnvT (Pr : Profiles) (p : LayerParams) {κ : ℝ} {B : Background}
    (R : RecipeKin κ p.M B) (Nprev : ℝ) (hab : B.tIn < B.τ) (jj nn : ℕ) (hnn : nn ≤ jj)
    {G : ℕ → ℝ → ℝ} {ν : ℝ} {jm imax : ℕ} (hG : ∀ n t, 0 ≤ G n t) (hν : 0 ≤ ν)
    (hlam1 : 1 ≤ p.N ^ (2 * p.β)) (hlamN : ∀ l : ℕ, 1 ≤ l → p.N ^ (2 * p.β) ≤ p.N * l)
    (hlamℓ : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell))
    (h : ∀ i', 1 ≤ i' → i' ≤ nn → ∀ l : ℕ, 1 ≤ l → ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i').th.g l q) (p.gammaStar * p.ell) G
        (p.N ^ (2 * p.β))
        (p.N * l) jm imax ∧
      EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i').om.g l q) (p.gammaStar * p.ell)
        (fun n t ↦ ν * G n t * l)
        (p.N ^ (2 * p.β)) (p.N * l) jm imax) :
    (∀ (q : Fin 2) (t : ℝ), (Def46.sumTo (pieceFam Pr p R Nprev jj) nn).th.g 0 q t = (fun _ ↦ 0) ∧
      (Def46.sumTo (pieceFam Pr p R Nprev jj) nn).om.g 0 q t = (fun _ ↦ 0)) ∧
    ((Def46.sumTo (pieceFam Pr p R Nprev jj) nn).th.L ≤ 2 ^ nn ∧
      (Def46.sumTo (pieceFam Pr p R Nprev jj) nn).om.L ≤ 2 ^ nn) ∧
    ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((Def46.sumTo (pieceFam Pr p R Nprev jj) nn).th.g l q)
        (p.gammaStar * p.ell)
        (fun n t ↦ nn * G n t) (p.N ^ (2 * p.β)) (p.N * l) jm imax ∧
      EnvTimeRows (Icc B.tIn B.τ) ((Def46.sumTo (pieceFam Pr p R Nprev jj) nn).om.g l q)
        (p.gammaStar * p.ell)
        (fun n t ↦ ν * (nn * G n t) * l) (p.N ^ (2 * p.β)) (p.N * l) jm imax := by
  set Z := pieceFam Pr p R Nprev jj
  set F : ℕ → Pres2 := fun i ↦ Z (i + 1)
  have hsumTo : Def46.sumTo Z nn = Pres2.sum F nn := rfl
  have hstab := pieceFam_stable Pr p R Nprev jj
  have hFi : ∀ i, i + 1 ≤ jj → F i = piece Pr p R Nprev (i + 1) := fun i hi ↦ (hstab (i + 1)).1 hi
  have hFz : ∀ i, jj < i + 1 → F i = Pres2.zero := fun i hi ↦ (hstab (i + 1)).2 hi
  obtain ⟨hLth, hLom⟩ := piece_bands_auxLsum (F := F) (fun i ↦ by
      rcases le_or_gt (i + 1) jj with h' | h'
      · rw [hFi i h']
        obtain ⟨h1, h2, -⟩ := piece_bands Pr p R Nprev (i + 1) (by omega)
        exact ⟨h1, h2⟩
      · rw [hFz i h']; exact ⟨Nat.zero_le _, Nat.zero_le _⟩) nn
  refine ⟨fun q t ↦ ⟨?_, ?_⟩, ⟨hLth, hLom⟩, fun l hl q ↦ ⟨?_, ?_⟩⟩
  · funext x
    rw [hsumTo, (pres2_sum_coef F 0 q t x nn).1]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i + 1 ≤ jj := by have := Finset.mem_range.mp hi; omega
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), hFi i hij]
    obtain ⟨-, -, -, -, hz, -⟩ := piece_bands Pr p R Nprev (i + 1) (by omega)
    rw [hz q t]
  · funext x
    rw [hsumTo, (pres2_sum_coef F 0 q t x nn).2]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i + 1 ≤ jj := by have := Finset.mem_range.mp hi; omega
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), hFi i hij]
    obtain ⟨-, -, -, -, -, hz, -⟩ := piece_bands Pr p R Nprev (i + 1) (by omega)
    rw [hz q t]
  · have hfun : (Def46.sumTo Z nn).th.g l q = fun t x ↦ ∑ i ∈ Finset.range nn,
        (F i).th.coef l q t x := by
      funext t x; rw [hsumTo, (pres2_sum_coef F l q t x nn).1]
    rw [hfun]
    refine timeRows_rowTh_quad_aux_etrSum hab (fun i t x ↦ (F i).th.coef l q t x) nn hG hlam1
        (hlamN l hl) hlamℓ
      (fun i hi ↦ ?_)
    have hij : i + 1 ≤ jj := by omega
    have hcoef : (fun t x ↦ (F i).th.coef l q t x) = if l ≤
        (F i).th.L then (F i).th.g l q else fun _ _ ↦ 0 := by
      funext t x; unfold Analysis.Pres.coef; split_ifs <;> rfl
    rw [hcoef]
    split_ifs with hL
    · rw [hFi i hij]; exact (h (i + 1) (by omega) (by omega) l hl q).1
    · exact timeRows_rowTh_quad_aux_etrZero hG hlam1 (hlamN l hl) hlamℓ
  · have hfun : (Def46.sumTo Z nn).om.g l q = fun t x ↦ ∑ i ∈ Finset.range nn,
        (F i).om.coef l q t x := by
      funext t x; rw [hsumTo, (pres2_sum_coef F l q t x nn).2]
    rw [hfun]
    have hνG' : ∀ n t, 0 ≤ ν * G n t * l :=
      fun n t ↦ mul_nonneg (mul_nonneg hν (hG n t)) (Nat.cast_nonneg l)
    have key := timeRows_rowTh_quad_aux_etrSum hab (G := fun n t ↦ ν * G n t * l) (fun i t x ↦
        (F i).om.coef l q t x) nn
      hνG' hlam1 (hlamN l hl) hlamℓ (fun i hi ↦ by
        have hij : i + 1 ≤ jj := by omega
        have hcoef : (fun t x ↦ (F i).om.coef l q t x) = if l ≤
            (F i).om.L then (F i).om.g l q else fun _ _ ↦ 0 := by
          funext t x; unfold Analysis.Pres.coef; split_ifs <;> rfl
        rw [hcoef]
        split_ifs with hL
        · rw [hFi i hij]; exact (h (i + 1) (by omega) (by omega) l hl q).2
        · exact timeRows_rowTh_quad_aux_etrZero hνG' hlam1 (hlamN l hl) hlamℓ)
    exact timeRows_rowTh_quad_aux_etrMono key (fun n _ t _ ↦ le_of_eq (by ring))

/-- The arithmetic of the quadratic temperature row: with the double phase convolution bounded by
`PC` and the gauge factors by powers of `log N`, the bound `Cq bq^eq T (2^i + 1)³ / N N^(2β(k + 1))`
of `timeRows_quad_pres` is at most `(A₀ / 2) (log N)^a₀ Lr^n envScale_i lamPow N^(-1 + 3β)`,
using `E1 ≤ 2 N^(-1 + β)` and `ν / N` below the gauge. -/
theorem timeRows_rowTh_quad_aux_book (p : LayerParams)
    (Cq c Cg CF E1 Ei Lr ν PC T bq A₀ a₀ : ℝ) (eq n k i : ℕ)
    (hNpos : 0 < p.N) (hlog1 : 1 ≤ Real.log p.N) (hCq : 0 ≤ Cq) (hc0 : 0 ≤ c) (hg1 : 1 ≤ p.gauge Cg)
    (hgpow : ∀ e : ℝ, 0 ≤ e → p.gauge Cg ^ e ≤ Real.log p.N ^ (|Cg| * e))
    (hE10 : 0 ≤ E1) (henv1 : E1 ≤ 2 * p.N ^ (-1 + p.β)) (hEi0 : 0 ≤ Ei) (hLr0 : 0 ≤ Lr)
    (hνN : ν / p.N ≤ p.gauge Cg) (hrow1 : 1 ≤ rowG c (n + 1)) (hbq0 : 0 ≤ bq)
    (hbqle : bq ≤ (2 + 2 * c) * p.gauge Cg ^ 2)
    (hPC : PC = ((n : ℝ) + 1) ^ 2 * (ν * (i : ℝ) * (CF * Real.log p.N ^ CF) ^ 2 * E1 * Ei *
      (Lr ^ n * (p.N ^ (2 * p.β) * (2 * p.gauge Cg * rowG c (n + 1))) ^ n)))
    (hT0 : 0 ≤ T) (hT : T ≤ PC)
    (hA₀ : A₀ = 4 * (Cq * (2 + 2 * c) ^ eq * ((n : ℝ) + 1) ^ 2 * i * CF ^ 2 *
      (2 * rowG c (n + 1)) ^ n *
      ((2 : ℝ) ^ i + 1) ^ 3))
    (ha₀ : a₀ = |Cg| * (2 * (eq : ℝ) + n + 1) + 2 * CF) :
    Cq * bq ^ eq * (T * (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) ≤
      (A₀ / 2) * Real.log p.N ^ a₀ * Lr ^ n * Ei * lamPow p (k + n) * p.N ^ (-1 + 3 * p.β) := by
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hlp0 : 0 ≤ lamPow p (k + n) := Real.rpow_nonneg hNpos.le _
  have hlpow : (p.N ^ (2 * p.β)) ^ (k + n) = lamPow p (k + n) := by
    rw [lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hA3 : 0 ≤ (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 := by positivity
  have hlamk1 : 0 ≤ (p.N ^ (2 * p.β)) ^ (k + 1) := by positivity
  have step1 : Cq * bq ^ eq *
      (T * (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) ≤
      Cq * ((2 + 2 * c) ^ eq * (p.gauge Cg ^ 2) ^ eq) *
        (PC * (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) := by
    have hbqe : bq ^ eq ≤ (2 + 2 * c) ^ eq * (p.gauge Cg ^ 2) ^ eq := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hbq0 hbqle _
    have hin : T * (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1) ≤
        PC * (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hT hA3) hNpos.le) hlamk1
    exact mul_le_mul (mul_le_mul_of_nonneg_left hbqe hCq) hin
      (mul_nonneg (div_nonneg (mul_nonneg hT0 hA3) hNpos.le) hlamk1) (by positivity)
  refine step1.trans ?_
  obtain ⟨Q0, hQ0⟩ : ∃ Q0 : ℝ, Q0 = Cq * (2 + 2 * c) ^ eq * ((n : ℝ) + 1) ^ 2 * i * CF ^ 2 *
      (2 * rowG c (n + 1)) ^ n *
      (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 := ⟨_, rfl⟩
  have hQ00 : 0 ≤ Q0 := by rw [hQ0]; positivity
  have e2 : Cq * ((2 + 2 * c) ^ eq * (p.gauge Cg ^ 2) ^ eq) *
      (PC * (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) =
      Q0 * ((p.gauge Cg ^ 2) ^ eq * p.gauge Cg ^ n) * (ν / p.N) * E1 * (Real.log p.N ^ CF) ^ 2 *
        (Ei * Lr ^ n * ((p.N ^ (2 * p.β)) ^ n * (p.N ^ (2 * p.β)) ^ (k + 1))) := by
    rw [hPC, hQ0]; ring
  rw [e2]
  have hgg : 0 ≤ (p.gauge Cg ^ 2) ^ eq * p.gauge Cg ^ n := by positivity
  have hLC : 0 ≤ (Real.log p.N ^ CF) ^ 2 := by positivity
  have hrest : 0 ≤ Ei * Lr ^ n * ((p.N ^ (2 * p.β)) ^ n * (p.N ^ (2 * p.β)) ^ (k + 1)) := by
    positivity
  have step3 : Q0 * ((p.gauge Cg ^ 2) ^ eq * p.gauge Cg ^ n) * (ν / p.N) * E1 *
      (Real.log p.N ^ CF) ^ 2 *
        (Ei * Lr ^ n * ((p.N ^ (2 * p.β)) ^ n * (p.N ^ (2 * p.β)) ^ (k + 1))) ≤
      Q0 * ((p.gauge Cg ^ 2) ^ eq * p.gauge Cg ^ n) * p.gauge Cg * (2 * p.N ^ (-1 + p.β)) *
        (Real.log p.N ^ CF) ^ 2 *
        (Ei * Lr ^ n * ((p.N ^ (2 * p.β)) ^ n * (p.N ^ (2 * p.β)) ^ (k + 1))) := by
    apply mul_le_mul_of_nonneg_right _ hrest
    apply mul_le_mul_of_nonneg_right _ hLC
    exact mul_le_mul (mul_le_mul_of_nonneg_left hνN (mul_nonneg hQ00 hgg)) henv1 hE10
        (by positivity)
  refine step3.trans ?_
  have hgnat : (p.gauge Cg ^ 2) ^ eq * p.gauge Cg ^ n * p.gauge Cg =
      p.gauge Cg ^ (2 * eq + n + 1) := by ring
  have hg' : p.gauge Cg ^ (2 * eq + n + 1) ≤
      Real.log p.N ^ (|Cg| * ((2 * eq + n + 1 : ℕ) : ℝ)) := by
    have := hgpow ((2 * eq + n + 1 : ℕ) : ℝ) (by positivity)
    rwa [Real.rpow_natCast] at this
  have hL2 : (Real.log p.N ^ CF) ^ 2 = Real.log p.N ^ (2 * CF) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]; congr 1; push_cast; ring
  have hΦ : (p.gauge Cg ^ 2) ^ eq * p.gauge Cg ^ n * p.gauge Cg * (Real.log p.N ^ CF) ^ 2 ≤
      Real.log p.N ^ a₀ := by
    rw [hgnat, hL2]
    have hlogpos : 0 < Real.log p.N := by linarith
    calc p.gauge Cg ^ (2 * eq + n + 1) * Real.log p.N ^ (2 * CF)
        ≤ Real.log p.N ^ (|Cg| * ((2 * eq + n + 1 : ℕ) : ℝ)) * Real.log p.N ^ (2 * CF) :=
          mul_le_mul_of_nonneg_right hg' (Real.rpow_nonneg hlog0 _)
      _ = Real.log p.N ^ (|Cg| * ((2 * eq + n + 1 : ℕ) : ℝ) + 2 * CF) := by
        rw [← Real.rpow_add hlogpos]
      _ = Real.log p.N ^ a₀ := by grind
  have hNpow : (p.N ^ (2 * p.β)) ^ n * (p.N ^ (2 * p.β)) ^ (k + 1) * p.N ^ (-1 + p.β) =
      lamPow p (k + n) * p.N ^ (-1 + 3 * p.β) := by
    rw [← pow_add, show n + (k + 1) = (k + n) + 1 by omega, pow_succ, hlpow, mul_assoc,
        ← Real.rpow_add hNpos]
    congr 1; congr 1; ring
  have hX1 : 0 ≤ Ei * Lr ^ n * (lamPow p (k + n) * p.N ^ (-1 + 3 * p.β)) := by positivity
  have hA2 : A₀ / 2 = 2 * Q0 := by rw [hA₀, hQ0]; push_cast; ring
  calc Q0 * ((p.gauge Cg ^ 2) ^ eq * p.gauge Cg ^ n) * p.gauge Cg * (2 * p.N ^ (-1 + p.β)) *
        (Real.log p.N ^ CF) ^ 2 *
        (Ei * Lr ^ n * ((p.N ^ (2 * p.β)) ^ n * (p.N ^ (2 * p.β)) ^ (k + 1)))
      = (2 * Q0) * ((p.gauge Cg ^ 2) ^ eq * p.gauge Cg ^ n * p.gauge Cg * (Real.log p.N ^ CF) ^ 2) *
        (Ei * Lr ^ n * ((p.N ^ (2 * p.β)) ^ n * (p.N ^ (2 * p.β)) ^
          (k + 1) * p.N ^ (-1 + p.β))) := by ring
    _ = (2 * Q0) * ((p.gauge Cg ^ 2) ^ eq * p.gauge Cg ^ n * p.gauge Cg * (Real.log p.N ^ CF) ^ 2) *
        (Ei * Lr ^ n * (lamPow p (k + n) * p.N ^ (-1 + 3 * p.β))) := by rw [hNpow]
    _ ≤ (2 * Q0) * Real.log p.N ^ a₀ *
        (Ei * Lr ^ n * (lamPow p (k + n) * p.N ^ (-1 + 3 * p.β))) := by
        apply mul_le_mul_of_nonneg_right _ hX1
        exact mul_le_mul_of_nonneg_left hΦ (by positivity)
    _ = (A₀ / 2) * Real.log p.N ^ a₀ * Lr ^ n * Ei * lamPow p (k + n) * p.N ^ (-1 + 3 * p.β) := by
      rw [hA2]; ring

/-- Time rows of the quadratic row of the temperature error, the time version of
`cnorm_ftTh_quad_le`. Above a threshold, for every piece `1 ≤ i ≤ M` and orders `n ≤ j` and `k`,
under the time envelope bounds `EnvTimeBoundAt` of pieces `1` to `i` with constant `C₀` and rate
`L + bbar σ`, every coefficient of `FtTh_quad` of piece `i` is jointly smooth, and its `n`-th time
derivative is at most `C (log N)^C (L + bbar σ)^n envScale_i(t) N^(2β(k + n)) N^(-1 + 3β)` in
`C^k`. -/
theorem timeRows_rowTh_quad (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (i n k : ℕ), 1 ≤ i → ∀ (C₀ : ℝ), ∃ C : ℝ, ∀ (p : LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → n ≤ j →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      i ≤ p.M →
      (∀ (i' : ℕ), 1 ≤ i' → i' ≤ i → ∀ n' ≤ n, ∀ k' ≤ k + 2 * p.M + 3, ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C₀) (L + bbar * B.sigma κ) i' n' k' t) →
      ∀ (l : ℕ) (s : Fin 2),
        EnvSmooth (Icc B.tIn B.τ) ((Def46.FtTh_quad R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
        ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
              (fun s' ↦ (Def46.FtTh_quad R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
                (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
              lamPow p (k + n) *
              p.N ^ (-1 + 3 * p.β)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun i n k _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N1, hN1⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N2, hN2⟩ := envTimeRows_of_envTimeBound Pr β Cg
  obtain ⟨c, hc1, N3, hN3⟩ := timeRows_phaseFactors β Cg
  obtain ⟨N4, hN4⟩ := polylog_absorb 1 Cg (2 * β) (by linarith)
  refine ⟨max (max N1 N2) (max N3 N4), fun i n k hi C₀ ↦ ?_⟩
  obtain ⟨Cq, hCq, eq, hq⟩ := timeRows_quad_pres n k Mβ (2 ^ i)
  set C₁ : ℝ := max C₀ 1
  have hC₁0 : 0 ≤ C₁ := le_trans zero_le_one (le_max_right _ _)
  set CF : ℝ := (((k + 2 * Mβ + 2 + 1 : ℕ) : ℝ)) * C₁ with hCF
  have hCF0 : 0 ≤ CF := by rw [hCF]; positivity
  set A₀ : ℝ :=
    4 * (Cq * (2 + 2 * c) ^ eq * ((n : ℝ) + 1) ^ 2 * i * CF ^ 2 * (2 * rowG c (n + 1)) ^ n *
    ((2 : ℝ) ^ i + 1) ^ 3) with hA₀
  set a₀ : ℝ := |Cg| * (2 * (eq : ℝ) + n + 1) + 2 * CF with ha₀
  clear_value A₀ a₀
  refine ⟨max A₀ a₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hA j L hBg _ hnj bbar hbbar _ _ hEnv l s
  have hpN1 : N1 ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hpN
  have hpN2 : N2 ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hpN
  have hpN3 : N3 ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hpN
  have hpN4 : N4 ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hpN
  have hpM : p.M = Mβ := by simp only [LayerParams.M, hpβ, hMβ]
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hg0 : 0 ≤ p.gauge Cg := by linarith
  have hgpow : ∀ e : ℝ, 0 ≤ e → p.gauge Cg ^ e ≤ Real.log p.N ^ (|Cg| * e) := by
    intro e he
    unfold LayerParams.gauge
    rw [← Real.rpow_mul hlog0]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by nlinarith [le_abs_self Cg])
  have hP : ∀ t ∈ Icc B.tIn B.τ, PhaseHyp (R.X t) Mβ p.gammaStar K.CX (p.gammaStar * p.ell) := by
    grind
  have hγ1 : 1 ≤ p.gammaStar := (hP B.tIn (left_mem_Icc.2 hab.le)).one_le_γ
  have hCX0 : 0 < K.CX := (hP B.tIn (left_mem_Icc.2 hab.le)).CX_pos
  have hZi : pieceFam Pr p R Nprev i i = piece Pr p R Nprev i :=
    (pieceFam_stable Pr p R Nprev i i).1 le_rfl
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBg.P_le
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  set Lr : ℝ := L + bbar * B.sigma κ with hLr
  have hLLr : L ≤ Lr := by rw [hLr]; linarith [mul_nonneg hbbar hσ0]
  have hLr0 : 0 ≤ Lr := by linarith
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
  have hgr0 : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ R.growth t := fun t ht ↦ (hA t ht).1
  have henv0 : ∀ i', 1 ≤ i' → ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i' t := fun i' hi' t ht ↦
    (envScale_le_envScale_one p R t (hgr0 t ht) hN1' i' hi').1
  have hlp0 : ∀ a : ℕ, 0 ≤ lamPow p a := fun a ↦ Real.rpow_nonneg hNpos.le _
  have hlam1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1' (by linarith [p.β_pos])
  have hlamℓ : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell) := by
    unfold LayerParams.ell
    rw [show p.N ^ (2 * p.β) * (p.gammaStar * p.N ^ (-(2 * p.β))) =
      p.gammaStar * (p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β))) by ring, ← Real.rpow_add hNpos]
    norm_num; exact hγ1
  have hlamN : ∀ l : ℕ, 1 ≤ l → p.N ^ (2 * p.β) ≤ p.N * l := by
    intro l hl
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    calc p.N ^ (2 * p.β) ≤ p.N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1'
          (by linarith [p.β_le])
      _ = p.N * 1 := by rw [Real.rpow_one, mul_one]
      _ ≤ p.N * l := by gcongr
  have hlpow : ∀ a : ℕ, (p.N ^ (2 * p.β)) ^ a = lamPow p a := by
    intro a; rw [lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hMX := Xt_le_gauge p R K hS hG
  have hXr0 := hN3 p hpβ hpN3 R K Nprev hG hS hA n L (bgTimeData_mono hBg hnj)
      (p.gauge Cg ^ 2) hMX hL1
  have hXr : PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * (p.gammaStar * p.ell)) n
      (c * (1 + |p.gauge Cg ^ 2|)) K.P
      (rowG c (n + 1) * (L + K.P ^ 2)) := timeRows_rowTh_quad_aux_ptrMono hXr0 (Nat.le_succ n)
  have hmulam : K.P ≤ p.N ^ (2 * p.β) := by
    have h1 := hN4 p.N hpN4
    rw [one_mul] at h1
    have h2 : K.P ≤ p.gauge Cg := hG.P
    unfold LayerParams.gauge at h2
    rw [hpβ]; exact h2.trans h1
  set Gpc : ℕ → ℕ → ℝ → ℝ :=
    fun i' n' t ↦ CF * Real.log p.N ^ CF * Lr ^ n' * envScale p R i' t * lamPow p n' with hGpc
  have hGpc0 : ∀ i', 1 ≤ i' → ∀ n', ∀ t ∈ Icc B.tIn B.τ, 0 ≤ Gpc i' n' t := by
    intro i' hi' n' t ht; simp only [hGpc]; have := henv0 i' hi' t ht; have := hlp0 n'; positivity
  have hET : ∀ i', 1 ≤ i' → i' ≤ i → ∀ l' : ℕ, 1 ≤ l' → ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i').th.g l' q) (p.gammaStar * p.ell) (Gpc i')
        (p.N ^ (2 * p.β)) (p.N * l') n (k + 2 * Mβ + 2) ∧
      EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i').om.g l' q) (p.gammaStar * p.ell)
        (fun n' t ↦ B.nu κ p.N * Gpc i' n' t * l') (p.N ^ (2 * p.β)) (p.N * l') n
          (k + 2 * Mβ + 2) := by
    intro i' hi' hi'i l' hl' q
    have hEi : ∀ n' ≤ n, ∀ k' ≤ k + 2 * Mβ + 2, ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C₁) Lr i' n' k' t := by
      intro n' hn' k' hk' t ht
      exact timeRows_rowTh_quad_aux_etbMono Pr p R Nprev hlog1 hC₁0 (le_max_left _ _) hLr0
          (henv0 i' hi' t ht) hν0
        (hEnv i' hi' hi'i n' hn' k' (by rw [hpM]; omega) t ht)
    obtain ⟨hth, hom⟩ := hN2 p hpβ hpN2 R K Nprev hG hS hA (fun _ ↦ C₁) Lr i' n (k + 2 * Mβ + 2)
        hi' (fun _ ↦ hC₁0)
      hLr0 hEi l' hl' q
    constructor
    · refine timeRows_rowTh_quad_aux_etrMono hth (fun n' _ t _ ↦ le_of_eq ?_)
      simp only [hGpc]
      rw [show (∑ _ ∈ Finset.range (k + 2 * Mβ + 2 + 1), C₁) = CF from by cas]
    · refine timeRows_rowTh_quad_aux_etrMono hom (fun n' _ t _ ↦ le_of_eq ?_)
      simp only [hGpc]
      rw [show (∑ _ ∈ Finset.range (k + 2 * Mβ + 2 + 1), C₁) = CF from by cas]
      ring
  have hGle : ∀ i', 1 ≤ i' → ∀ n', ∀ t ∈ Icc B.tIn B.τ, Gpc i' n' t ≤ Gpc 1 n' t := by
    intro i' hi' n' t ht
    simp only [hGpc]
    have := (envScale_le_envScale_one p R t (hgr0 t ht) hN1' i' hi').2
    have := hlp0 n'
    gcongr
  have hETc : ∀ i', 1 ≤ i' → i' ≤ i → ∀ l' : ℕ, 1 ≤ l' → ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i').th.g l' q) (p.gammaStar * p.ell) (Gpc 1)
        (p.N ^ (2 * p.β)) (p.N * l') n (k + 2 * Mβ + 2) ∧
      EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i').om.g l' q) (p.gammaStar * p.ell)
        (fun n' t ↦ B.nu κ p.N * Gpc 1 n' t * l') (p.N ^ (2 * p.β)) (p.N * l') n
          (k + 2 * Mβ + 2) := by
    intro i' hi' hi'i l' hl' q
    obtain ⟨h1, h2⟩ := hET i' hi' hi'i l' hl' q
    exact ⟨timeRows_rowTh_quad_aux_etrMono h1 (fun n' _ t ht ↦ hGle i' hi' n' t ht),
      timeRows_rowTh_quad_aux_etrMono h2 (fun n' _ t ht ↦
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hGle i' hi' n' t ht) hν0)
          (Nat.cast_nonneg l'))⟩
  have hG10 : ∀ n' t, 0 ≤ max 0 (Gpc 1 n' t) := fun n' t ↦ le_max_left _ _
  have hS := timeRows_rowTh_quad_aux_sumEnvT Pr p R Nprev hab i i le_rfl
      (G := fun n' t ↦ max 0 (Gpc 1 n' t)) hG10 hν0
    hlam1 hlamN hlamℓ (fun i' hi' hi'i l' hl' q ↦ by
      obtain ⟨h1, h2⟩ := hETc i' hi' hi'i l' hl' q
      exact ⟨timeRows_rowTh_quad_aux_etrMono h1 (fun n' _ t _ ↦ le_max_right _ _),
        timeRows_rowTh_quad_aux_etrMono h2 (fun n' _ t _ ↦
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hν0)
            (Nat.cast_nonneg l'))⟩)
  have hS' := timeRows_rowTh_quad_aux_sumEnvT Pr p R Nprev hab i (i - 1) (Nat.sub_le i 1)
    (G := fun n' t ↦ max 0 (Gpc 1 n' t)) hG10 hν0 hlam1 hlamN hlamℓ (fun i' hi' hi'i l' hl' q ↦ by
      obtain ⟨h1, h2⟩ := hETc i' hi' (hi'i.trans (Nat.sub_le i 1)) l' hl' q
      exact ⟨timeRows_rowTh_quad_aux_etrMono h1 (fun n' _ t _ ↦ le_max_right _ _),
        timeRows_rowTh_quad_aux_etrMono h2 (fun n' _ t _ ↦
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hν0)
            (Nat.cast_nonneg l'))⟩)
  obtain ⟨hS0, ⟨hSLth, -⟩, hSE⟩ := hS
  obtain ⟨hS0', ⟨-, hSLom'⟩, hSE'⟩ := hS'
  obtain ⟨hLith, hLiom, -, -, hZ0th, hZ0om, -⟩ := piece_bands Pr p R Nprev i hi
  have h2i : (2 : ℕ) ^ (i - 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le i 1)
  set G1a : ℕ → ℝ → ℝ := fun n' t ↦ B.nu κ p.N * max 0 (Gpc i n' t) with hG1a
  set G2a : ℕ → ℝ → ℝ := fun n' t ↦ (i : ℝ) * max 0 (Gpc 1 n' t) with hG2a
  set G1b : ℕ → ℝ → ℝ := fun n' t ↦
      B.nu κ p.N * ((((i - 1 : ℕ)) : ℝ) * max 0 (Gpc 1 n' t)) with hG1b
  set G2b : ℕ → ℝ → ℝ := fun n' t ↦ max 0 (Gpc i n' t) with hG2b
  have hG1a0 : ∀ n' t, 0 ≤ G1a n' t := fun n' t ↦ by simp only [hG1a]; positivity
  have hG2a0 : ∀ n' t, 0 ≤ G2a n' t := fun n' t ↦ by simp only [hG2a]; positivity
  have hG1b0 : ∀ n' t, 0 ≤ G1b n' t := fun n' t ↦ by simp only [hG1b]; positivity
  have hG2b0 : ∀ n' t, 0 ≤ G2b n' t := fun n' t ↦ by simp only [hG2b]; positivity
  have hEPa : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (pieceFam Pr p R Nprev i i).om.L → ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((pieceFam Pr p R Nprev i i).om.g l' q) (p.gammaStar * p.ell)
        (fun n' t ↦ G1a n' t * l')
        (p.N ^ (2 * p.β)) (p.N * l') n (k + 2 * Mβ + 2) := by
    intro l' hl' _ q
    rw [hZi]
    refine timeRows_rowTh_quad_aux_etrMono (hET i hi le_rfl l' hl' q).2 (fun n' _ t _ ↦ ?_)
    simp only [hG1a]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hν0)
        (Nat.cast_nonneg l')
  have hEQa : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (Def46.sumTo (pieceFam Pr p R Nprev i) i).th.L → ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((Def46.sumTo (pieceFam Pr p R Nprev i) i).th.g l' q)
        (p.gammaStar * p.ell) G2a
        (p.N ^ (2 * p.β)) (p.N * l') n (k + 2 * Mβ + 2) := fun l' hl' _ q ↦ (hSE l' hl' q).1
  have hEPb : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (Def46.sumTo (pieceFam Pr p R Nprev i) (i - 1)).om.L →
      ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((Def46.sumTo (pieceFam Pr p R Nprev i) (i - 1)).om.g l' q)
        (p.gammaStar * p.ell)
        (fun n' t ↦ G1b n' t * l') (p.N ^ (2 * p.β)) (p.N * l') n (k + 2 * Mβ + 2) :=
          fun l' hl' _ q ↦ (hSE' l' hl' q).2
  have hEQb : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (pieceFam Pr p R Nprev i i).th.L → ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((pieceFam Pr p R Nprev i i).th.g l' q) (p.gammaStar * p.ell) G2b
        (p.N ^ (2 * p.β)) (p.N * l') n (k + 2 * Mβ + 2) := by
    intro l' hl' _ q
    rw [hZi]
    exact timeRows_rowTh_quad_aux_etrMono (hET i hi le_rfl l' hl' q).1
        (fun n' _ t _ ↦ le_max_right _ _)
  have hPa := hq hab R.X p.gammaStar K.CX (p.gammaStar * p.ell) (c * (1 + |p.gauge Cg ^ 2|)) K.P
    (rowG c (n + 1) * (L + K.P ^ 2)) hP hXr p.N hN1' (pieceFam Pr p R Nprev i i).om
    (Def46.sumTo (pieceFam Pr p R Nprev i) i).th G1a G2a (p.N ^ (2 * p.β)) hG1a0 hG2a0 hmulam
    (by rw [hZi]; exact hLiom) hSLth (fun q t ↦ by
      rw [hZi]; exact hZ0om q t) (fun q t ↦ (hS0 q t).1) hEPa hEQa l s
  have hPb := hq hab R.X p.gammaStar K.CX (p.gammaStar * p.ell) (c * (1 + |p.gauge Cg ^ 2|)) K.P
    (rowG c (n + 1) * (L + K.P ^ 2)) hP hXr p.N hN1'
      (Def46.sumTo (pieceFam Pr p R Nprev i) (i - 1)).om
    (pieceFam Pr p R Nprev i i).th G1b G2b (p.N ^ (2 * p.β)) hG1b0 hG2b0 hmulam
    (hSLom'.trans h2i) (by rw [hZi]; exact hLith) (fun q t ↦ (hS0' q t).2) (fun q t ↦ by
      rw [hZi]; exact hZ0th q t)
    hEPb hEQb l s
  set D1 := Analysis.Pres.dot (fun q ↦ uMpres Mβ R.X p.N (pieceFam Pr p R Nprev i i).om q)
    (fun q ↦ presGrad R.X p.N q (Def46.sumTo (pieceFam Pr p R Nprev i) i).th) with hD1
  set D2 := Analysis.Pres.dot (fun q ↦
      uMpres Mβ R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev i) (i - 1)).om q)
    (fun q ↦ presGrad R.X p.N q (pieceFam Pr p R Nprev i i).th) with hD2
  have hquad : Def46.FtTh_quad R p.N (pieceFam Pr p R Nprev i) i =
      Analysis.Pres.Ppos (Analysis.Pres.add D1 D2) := by
    rw [hD1, hD2, ← hpM]; rfl
  set bq : ℝ := p.gammaStar + K.CX + c * (1 + |p.gauge Cg ^ 2|) with hbq
  set Ta : ℕ → ℝ → ℝ := fun n' t ↦
      Cq * bq ^ eq * (phaseConv2 G1a G2a (K.P * (rowG c (n + 1) * (L + K.P ^ 2))) n' t *
    (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) with hTa
  set Tb : ℕ → ℝ → ℝ := fun n' t ↦
      Cq * bq ^ eq * (phaseConv2 G1b G2b (K.P * (rowG c (n + 1) * (L + K.P ^ 2))) n' t *
    (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) with hTb
  have hDa : EnvSmooth (Icc B.tIn B.τ) (D1.g l s) ∧ ∀ n' ≤ n, ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n' (fun s' ↦ D1.g l s s' x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Ta n' t) := hPa
  have hDb : EnvSmooth (Icc B.tIn B.τ) (D2.g l s) ∧ ∀ n' ≤ n, ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n' (fun s' ↦ D2.g l s s' x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Tb n' t) := hPb
  have hcoef : ∀ (D : Analysis.Pres) (T : ℕ → ℝ → ℝ),
      (EnvSmooth (Icc B.tIn B.τ) (D.g l s) ∧ ∀ n' ≤ n, ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (fun x ↦
          iteratedDerivWithin n' (fun s' ↦ D.g l s s' x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (T n' t)) →
      EnvSmooth (Icc B.tIn B.τ) (fun t x ↦ D.coef l s t x) ∧ ∀ n' ≤ n, ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (fun x ↦
          iteratedDerivWithin n' (fun s' ↦ D.coef l s s' x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (T n' t) := by
    intro D T h
    by_cases hL : l ≤ D.L
    · have e : ∀ t x, D.coef l s t x = D.g l s t x := fun t x ↦ by simp [Analysis.Pres.coef, hL]
      simp only [e]; exact h
    · have e : ∀ t x, D.coef l s t x = 0 := fun t x ↦ by simp [Analysis.Pres.coef, hL]
      simp only [e]
      refine ⟨contDiffOn_const, fun n' _ t _ ↦ ?_⟩
      have h0 : (fun _ : R2 ↦ iteratedDerivWithin n' (fun _ : ℝ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t) =
          fun _ ↦ 0 := by
        norm_num
      rw [h0]; exact cnorm_zero_fun_le k _
  obtain ⟨hc1s, hc1b⟩ := hcoef D1 Ta hDa
  obtain ⟨hc2s, hc2b⟩ := hcoef D2 Tb hDb
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have e0 : ∀ t x, (Def46.FtTh_quad R p.N (pieceFam Pr p R Nprev i) i).g 0 s t x = 0 := by
      intro t x; rw [hquad]; rfl
    refine ⟨?_, fun t _ ↦ ?_⟩
    · have e : (Def46.FtTh_quad R p.N (pieceFam Pr p R Nprev i) i).g 0 s = fun _ _ ↦ 0 :=
        funext fun t ↦ funext fun x ↦ e0 t x
      rw [e]; exact contDiffOn_const
    · have h0 : (fun x : R2 ↦ iteratedDerivWithin n
          (fun s' ↦ (Def46.FtTh_quad R p.N (pieceFam Pr p R Nprev i) i).g 0 s s' x) (Icc B.tIn B.τ)
            t) = fun _ ↦ 0 := by
        funext x; simp only [e0]; rw [iteratedDerivWithin_const]; split_ifs <;> rfl
      rw [h0]; exact cnorm_zero_fun_le k _
  have e : (Def46.FtTh_quad R p.N (pieceFam Pr p R Nprev i) i).g l s = fun t x ↦
      D1.coef l s t x + D2.coef l s t x := by
    funext t x
    rw [hquad]
    change (if l = 0 then (0 : ℝ) else (Analysis.Pres.add D1 D2).g l s t x) = _
    rw [ite_eq_right (by omega)]
    rfl
  rw [e]
  refine ⟨hc1s.add hc2s, fun t ht ↦ ?_⟩
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hsplit :
      (fun x ↦ iteratedDerivWithin n (fun s' ↦
        D1.coef l s s' x + D2.coef l s s' x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin n (fun s' ↦ D1.coef l s s' x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin n (fun s' ↦ D2.coef l s s' x) (Icc B.tIn B.τ) t := by
    funext x
    exact iteratedDerivWithin_fun_add ht hUq
      (((timeRows_mul_fun_aux_tslice hab _ hc1s x) t ht).of_le (by exact_mod_cast le_top))
      (((timeRows_mul_fun_aux_tslice hab _ hc2s x) t ht).of_le (by exact_mod_cast le_top))
  rw [hsplit]
  have hrowpos : 0 ≤ rowG c (n + 1) := by unfold rowG; positivity
  have hR0 : 0 ≤ K.P * (rowG c (n + 1) * (L + K.P ^ 2)) := by positivity
  obtain ⟨hP2a, -⟩ :=
    timeRows_quad_pres_aux_pcTwo G1a G2a (K.P * (rowG c (n + 1) * (L + K.P ^ 2))) n t
    (fun a ↦ hG1a0 a t) (fun a ↦ hG2a0 a t) hR0
  obtain ⟨hP2b, -⟩ :=
    timeRows_quad_pres_aux_pcTwo G1b G2b (K.P * (rowG c (n + 1) * (L + K.P ^ 2))) n t
    (fun a ↦ hG1b0 a t) (fun a ↦ hG2b0 a t) hR0
  have hTan : 0 ≤ Ta n t := by simp only [hTa]; positivity
  have hTbn : 0 ≤ Tb n t := by simp only [hTb]; positivity
  refine (cnorm_add_le_ofReal (timeRows_mul_fun_aux_xsmooth hab _ hc1s n t ht)
    (timeRows_mul_fun_aux_xsmooth hab _ hc2s n t ht) hTan hTbn (hc1b n le_rfl t ht)
      (hc2b n le_rfl t ht)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hrow1 : 1 ≤ rowG c (n + 1) := by unfold rowG; exact one_le_pow₀ hc1
  have hrow0 : 0 ≤ rowG c (n + 1) := by linarith
  set E1 := envScale p R 1 t with hE1
  set Ei := envScale p R i t with hEi
  have hE10 : 0 ≤ E1 := henv0 1 le_rfl t ht
  have hEi0 : 0 ≤ Ei := henv0 i hi t ht
  have henv1 : E1 ≤ 2 * p.N ^ (-1 + p.β) := by
    have h := (hA t ht).2
    rw [hE1]; unfold envScale; unfold LayerParams.thetaPark at h
    norm_num
    exact h
  have hνN : B.nu κ p.N / p.N ≤ p.gauge Cg := by
    have eν : B.nu κ p.N / p.N = Real.sqrt (κ / B.Aflat) := by unfold Background.nu; field_simp
    rw [eν]
    obtain ⟨hk0, hk1, -⟩ := hG.kappa
    have hA1 := hG.Aflat.1
    have h1 : κ / B.Aflat ≤ p.gauge Cg := (div_le_self hk0.le hA1).trans hk1
    calc Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) := Real.sqrt_le_sqrt h1
      _ ≤ p.gauge Cg := (Real.sqrt_le_left hg0).mpr (le_self_pow₀ hg1 two_ne_zero)
  have him1 : (((i - 1 : ℕ)) : ℝ) ≤ i := by exact_mod_cast Nat.sub_le i 1
  have hGgeo : ∀ i' a, Gpc i' a t = CF * Real.log p.N ^ CF * envScale p R i' t *
      (Lr * p.N ^ (2 * p.β)) ^ a := by
    intro i' a; simp only [hGpc]; rw [mul_pow, hlpow]; ring
  have hmaxG : ∀ i', 1 ≤ i' → ∀ a, max 0 (Gpc i' a t) = Gpc i' a t :=
    fun i' hi' a ↦ max_eq_right (hGpc0 i' hi' a t ht)
  have hRle : K.P * (rowG c (n + 1) * (L + K.P ^ 2)) ≤ Lr * (2 * p.gauge Cg * rowG c (n + 1)) := by
    have h1 : L + K.P ^ 2 ≤ 2 * Lr := by linarith [hBg.P2_le]
    have h2 : K.P ≤ p.gauge Cg := hG.P
    calc K.P * (rowG c (n + 1) * (L + K.P ^ 2)) ≤ p.gauge Cg * (rowG c (n + 1) * (2 * Lr)) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 hrow0) (by positivity) hg0
      _ = Lr * (2 * p.gauge Cg * rowG c (n + 1)) := by ring
  have hσ1 : 1 ≤ 2 * p.gauge Cg * rowG c (n + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) hrow1
  have hpcA := timeRows_rowTh_quad_aux_pc2geo G1a G2a (K.P * (rowG c (n + 1) * (L + K.P ^ 2)))
    (B.nu κ p.N * ((CF * Real.log p.N ^ CF) * Ei)) ((i : ℝ) * ((CF * Real.log p.N ^ CF) * E1)) Lr
      (p.N ^ (2 * p.β)) (2 * p.gauge Cg * rowG c (n + 1)) n t
    (by positivity) (by positivity) hLr0 hlam1 hσ1 hR0 hRle
    (fun a _ ↦ ⟨hG1a0 a t, le_of_eq (by simp only [hG1a]; rw [hmaxG i hi, hGgeo, hEi]; try ring)⟩)
    (fun a _ ↦
      ⟨hG2a0 a t, le_of_eq (by simp only [hG2a]; rw [hmaxG 1 le_rfl, hGgeo, hE1]; try ring)⟩)
  have hpcB := timeRows_rowTh_quad_aux_pc2geo G1b G2b (K.P * (rowG c (n + 1) * (L + K.P ^ 2)))
    (B.nu κ p.N * ((i : ℝ) * ((CF * Real.log p.N ^ CF) * E1))) ((CF * Real.log p.N ^ CF) * Ei) Lr
      (p.N ^ (2 * p.β)) (2 * p.gauge Cg * rowG c (n + 1)) n t
    (by positivity) (by positivity) hLr0 hlam1 hσ1 hR0 hRle
    (fun a _ ↦ ⟨hG1b0 a t, by
      simp only [hG1b]; rw [hmaxG 1 le_rfl, hGgeo, hE1]
      have h0 : 0 ≤ B.nu κ p.N *
          (CF * Real.log p.N ^ CF * envScale p R 1 t * (Lr * p.N ^ (2 * p.β)) ^ a) := by
        have := hlp0 a; positivity
      nlinarith only [h0, him1]⟩)
    (fun a _ ↦ ⟨hG2b0 a t, le_of_eq (by simp only [hG2b]; rw [hmaxG i hi, hGgeo, hEi])⟩)
  set PC : ℝ := ((n : ℝ) + 1) ^ 2 * (B.nu κ p.N * (i : ℝ) * (CF * Real.log p.N ^ CF) ^ 2 * E1 * Ei *
    (Lr ^ n * (p.N ^ (2 * p.β) * (2 * p.gauge Cg * rowG c (n + 1))) ^ n)) with hPC
  have hpcA' : phaseConv2 G1a G2a (K.P * (rowG c (n + 1) * (L + K.P ^ 2))) n t ≤ PC :=
    hpcA.trans (le_of_eq (by rw [hPC]; ring))
  have hpcB' : phaseConv2 G1b G2b (K.P * (rowG c (n + 1) * (L + K.P ^ 2))) n t ≤ PC :=
    hpcB.trans (le_of_eq (by rw [hPC]; ring))
  have hcpos : 0 ≤ c * (1 + |p.gauge Cg ^ 2|) := mul_nonneg (zero_le_one.trans hc1) (by positivity)
  have hbqle : bq ≤ (2 + 2 * c) * p.gauge Cg ^ 2 := by
    rw [hbq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ p.gauge Cg ^ 2)]
    have hg2 : p.gauge Cg ≤ p.gauge Cg ^ 2 := le_self_pow₀ hg1 two_ne_zero
    have h1 : p.gammaStar ≤ p.gauge Cg ^ 2 := hG.gammaStar.trans hg2
    have h2 : K.CX ≤ p.gauge Cg ^ 2 := hG.CX.trans hg2
    have h3 : c * (1 + p.gauge Cg ^ 2) ≤ c * (p.gauge Cg ^ 2 + p.gauge Cg ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hc1)
    linarith only [h1, h2, h3]
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have hT1 : ∀ T : ℝ, 0 ≤ T → T ≤ PC →
      Cq * bq ^ eq * (T * (((2 ^ i : ℕ) : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) ≤
      (A₀ / 2) * Real.log p.N ^ a₀ * Lr ^ n * Ei * lamPow p (k + n) * p.N ^ (-1 + 3 * p.β) :=
    fun T hT0 hT ↦ timeRows_rowTh_quad_aux_book p Cq c Cg CF E1 Ei Lr (B.nu κ p.N) PC T bq A₀ a₀ eq
      n k i hNpos hlog1 hCq hc0
      hg1 hgpow hE10 henv1 hEi0 hLr0 hνN hrow1 (by linarith) hbqle hPC hT0 hT hA₀ ha₀
  calc Ta n t + Tb n t ≤ (A₀ / 2) * Real.log p.N ^ a₀ * Lr ^ n * Ei * lamPow p (k + n) * p.N ^
        (-1 + 3 * p.β) +
        (A₀ / 2) * Real.log p.N ^ a₀ * Lr ^ n * Ei * lamPow p (k + n) * p.N ^ (-1 + 3 * p.β) := by
        simp only [hTa, hTb]; exact add_le_add (hT1 _ hP2a hpcA') (hT1 _ hP2b hpcB')
    _ = A₀ * Real.log p.N ^ a₀ * (Lr ^ n * Ei * lamPow p (k + n) * p.N ^ (-1 + 3 * p.β)) := by ring
    _ ≤ (max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) *
        (Lr ^ n * Ei * lamPow p (k + n) * p.N ^ (-1 + 3 * p.β)) := by
        have hX0 : 0 ≤ Lr ^ n * Ei * lamPow p (k + n) * p.N ^ (-1 + 3 * p.β) := by
          have := hlp0 (k + n); have : 0 ≤ p.N ^ (-1 + 3 * p.β) :=
            Real.rpow_nonneg hNpos.le _; positivity
        have hA00 : 0 ≤ A₀ := by rw [hA₀]; positivity
        apply mul_le_mul_of_nonneg_right _ hX0
        exact mul_le_mul (le_max_left _ _)
            (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _))
          (Real.rpow_nonneg hlog0 _) (hA00.trans (le_max_left _ _))
    _ = _ := by rw [hLr, hEi]; ring

/-- The Taylor polynomial of `c g` is `c` times that of `g`. -/
theorem timeRows_rowTh_taylor_aux_tayLin (M : ℕ) (c : ℝ) (g : R2 → ℝ) (x : R2) :
    Analysis.taylorTrunc M (fun y ↦ c * g y) x = c * Analysis.taylorTrunc M g x := by
  unfold Analysis.taylorTrunc Analysis.mixedPartial
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Analysis.iterPartial_const_mul]
  ring

/-- For a jointly smooth `U`, the Taylor polynomials `T_M U(s)` at the origin form a jointly smooth
field, and time derivatives commute with taking the Taylor polynomial. -/
theorem timeRows_rowTh_taylor_aux_tayComm {a b : ℝ} (hab : a < b) (U : ℝ → R2 → ℝ)
    (hU : EnvSmooth (Icc a b) U)
    (M : ℕ) :
    EnvSmooth (Icc a b) (fun s x ↦ Analysis.taylorTrunc M (U s) x) ∧
    ∀ (m : ℕ), ∀ t ∈ Icc a b, ∀ x : R2,
      iteratedDerivWithin m (fun s ↦ Analysis.taylorTrunc M (U s) x) (Icc a b) t =
        Analysis.taylorTrunc M (fun y ↦ iteratedDerivWithin m (fun s ↦ U s y) (Icc a b) t) x := by
  have hUq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hjet : ∀ w : List (Fin 2),
      ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w (U s) 0) (Icc a b) :=
    fun w ↦ timeRows_mul_fun_aux_tslice hab _ (timeRows_parA_aux_pdw U hU w) 0
  refine ⟨?_, ?_⟩
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Analysis.taylorTrunc M (U z.1) z.2) (Icc a b ×ˢ univ)
    unfold Analysis.taylorTrunc Analysis.mixedPartial
    refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
    have hx0 : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ z.2 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have hx1 : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ z.2 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have hc : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        iteratedPartialDeriv (List.replicate j (0 : Fin 2) ++
          List.replicate (i - j) (1 : Fin 2)) (U z.1) 0)
        (Icc a b ×ˢ univ) := (hjet _).comp contDiffOn_fst (fun z hz ↦ hz.1)
    exact (((hx0.pow j).mul (hx1.pow (i - j))).div_const _).contDiffOn.mul hc
  · intro m t ht x
    unfold Analysis.taylorTrunc Analysis.mixedPartial
    rw [iteratedDerivWithin_fun_sum ht hUq (fun i _ ↦ ?_)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedDerivWithin_fun_sum ht hUq (fun j _ ↦ ?_)]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [iteratedDerivWithin_const_mul_field]
        congr 1
        have hc := timeRows_parA_aux_commw hab m t ht
          (List.replicate j (0 : Fin 2) ++ List.replicate (i - j) (1 : Fin 2)) U hU
        exact congrFun hc 0
      · exact (contDiffWithinAt_const.mul ((hjet _ t ht).of_le (by exact_mod_cast le_top)))
    · exact ContDiffWithinAt.sum fun j _ ↦
        (contDiffWithinAt_const.mul ((hjet _ t ht).of_le (by exact_mod_cast le_top)))

end Layer
end BoussinesqBlowup
