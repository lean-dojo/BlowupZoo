/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Levels
public import AffineCore.Cascade.Framework.LevelsParity
import AffineCore.Cascade.Construction.LeafT1Aux

/-!
# Parity rules for part A of Lemma 5.6

Part A of Lemma 5.6 (`LevelParityStatement`) fixes the parities of everything the level recursion
produces: level `n` is odd or even in `s` and in `a` according to `epsSign n = (-1)^n`, and so are
its stream function, its corrections and its sources. `Par ε ε' φ` records a sign `ε` under
`s ↦ -s`, a sign `ε'` under `a ↦ -a` and `2π` periodicity in `s`. The rules for products,
derivatives, `sAnti`, `Pne`, the stream function, `Js`, `brA`, `D1` and `DeltaM` give the parity of
each source term from the parities `LevPar` of the levels below (`stheta_par_56A`,
`stomega_par_56A`, `fTheta_par_56A`, `fOmega_par_56A`). Back in physical coordinates,
`natural_odd_56A` and `natural_even_56A` turn the two signs into oddness or evenness in `x`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.ParityCalculus

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- `epsSign (n + 1) = -epsSign n`. -/
private theorem epsSign_succ_56A (n : ℕ) :
    AffineCore.Cascade.epsSign (n + 1) = -AffineCore.Cascade.epsSign n := by
  unfold AffineCore.Cascade.epsSign; rw [pow_succ]; ring

/-- `epsSign i * epsSign j = epsSign (i + j)`. -/
private theorem epsSign_mul_56A (i j : ℕ) :
    AffineCore.Cascade.epsSign i * AffineCore.Cascade.epsSign j
      = AffineCore.Cascade.epsSign (i + j) := by
  unfold AffineCore.Cascade.epsSign; rw [pow_add]

/-- `φ` has sign `ε` under `s ↦ -s` and sign `ε'` under `a ↦ -a`, is `2π` periodic in `s`, and both
signs are `±1`. -/
structure Par (ε ε' : ℝ) (φ : P3 → ℝ) : Prop where
  /-- The sign under `s ↦ -s`. -/
  sPar : HasParity sNegL ε φ
  /-- The sign under `a ↦ -a`. -/
  aPar : HasParity aNegL ε' φ
  /-- `2π` periodicity in `s`. -/
  per : SPeriodic φ
  /-- The `s` sign is `±1`. -/
  sUnit : ε = 1 ∨ ε = -1
  /-- The `a` sign is `±1`. -/
  aUnit : ε' = 1 ∨ ε' = -1

/-- A sign `±1` is nonzero. -/
private theorem unit_ne_zero_56A {ε : ℝ} (h : ε = 1 ∨ ε = -1) : ε ≠ 0 := by grind

/-- The negative of a sign `±1` is a sign `±1`. -/
theorem unit_neg_56A {ε : ℝ} (h : ε = 1 ∨ ε = -1) : -ε = 1 ∨ -ε = -1 := by grind

/-- The product of two signs `±1` is a sign `±1`. -/
private theorem unit_mul_56A {ε δ : ℝ} (h : ε = 1 ∨ ε = -1) (h' : δ = 1 ∨ δ = -1) :
    ε * δ = 1 ∨ ε * δ = -1 := by grind

namespace Par

/-- A parity statement can be rewritten along equalities of the signs. -/
theorem cast {ε ε' δ δ' : ℝ} {φ : P3 → ℝ} (h : Par ε ε' φ) (h1 : ε = δ) (h2 : ε' = δ') :
    Par δ δ' φ := by subst h1 h2; exact h

/-- Zero has every pair of signs. -/
theorem zero {ε ε' : ℝ} (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) :
    Par ε ε' (fun _ : P3 ↦ (0 : ℝ)) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ rfl, hε, hε'⟩

/-- The signs of a product are the products of the signs. -/
theorem mul {ε ε' δ δ' : ℝ} {φ ψ : P3 → ℝ} (h : Par ε ε' φ) (h' : Par δ δ' ψ) :
    Par (ε * δ) (ε' * δ') (fun x ↦ φ x * ψ x) :=
  ⟨h.sPar.mul h'.sPar, h.aPar.mul h'.aPar,
    fun x ↦ by show φ (x + sPer) * ψ (x + sPer) = φ x * ψ x; rw [h.per x, h'.per x],
    unit_mul_56A h.sUnit h'.sUnit, unit_mul_56A h.aUnit h'.aUnit⟩

/-- A factor depending on time only keeps the signs. -/
private theorem tcoef {ε ε' : ℝ} {φ : P3 → ℝ} (c : ℝ → ℝ) (h : Par ε ε' φ) :
    Par ε ε' (fun x ↦ c x.1 * φ x) := by
  have hs := (HasParity.of_t sNegL (fun _ ↦ rfl) c).mul h.sPar
  have ha := (HasParity.of_t aNegL (fun _ ↦ rfl) c).mul h.aPar
  rw [one_mul] at hs ha
  refine ⟨hs, ha, fun x ↦ ?_, h.sUnit, h.aUnit⟩
  show c (x + sPer).1 * φ (x + sPer) = c x.1 * φ x
  rw [h.per x]; simp [sPer]

/-- A constant factor keeps the signs. -/
theorem const_mul {ε ε' : ℝ} {φ : P3 → ℝ} (c : ℝ) (h : Par ε ε' φ) :
    Par ε ε' (fun x ↦ c * φ x) := h.tcoef (fun _ ↦ c)

/-- A factor depending on time only, on the right, keeps the signs. -/
private theorem mul_tcoef {ε ε' : ℝ} {φ : P3 → ℝ} (h : Par ε ε' φ) (c : ℝ → ℝ) :
    Par ε ε' (fun x ↦ φ x * c x.1) := by
  have e : (fun x : P3 ↦ φ x * c x.1) = fun x ↦ c x.1 * φ x := funext (fun x ↦ mul_comm _ _)
  rw [e]; exact h.tcoef c

/-- Negation keeps the signs. -/
theorem neg {ε ε' : ℝ} {φ : P3 → ℝ} (h : Par ε ε' φ) : Par ε ε' (fun x ↦ -φ x) :=
  ⟨h.sPar.neg', h.aPar.neg', fun x ↦ by show -φ (x + sPer) = -φ x; rw [h.per x],
    h.sUnit, h.aUnit⟩

/-- A sum of functions with the same signs has those signs. -/
theorem add {ε ε' : ℝ} {φ ψ : P3 → ℝ} (h : Par ε ε' φ) (h' : Par ε ε' ψ) :
    Par ε ε' (fun x ↦ φ x + ψ x) :=
  ⟨h.sPar.add h'.sPar, h.aPar.add h'.aPar, h.per.add h'.per, h.sUnit, h.aUnit⟩

/-- A difference of functions with the same signs has those signs. -/
theorem sub {ε ε' : ℝ} {φ ψ : P3 → ℝ} (h : Par ε ε' φ) (h' : Par ε ε' ψ) :
    Par ε ε' (fun x ↦ φ x - ψ x) := by
  have := h.add h'.neg
  simpa [sub_eq_add_neg] using this

/-- A finite sum of functions with the same signs has those signs. -/
theorem sum {ε ε' : ℝ} (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) (s : Finset ℕ)
    {f : ℕ → P3 → ℝ} (h : ∀ i ∈ s, Par ε ε' (f i)) :
    Par ε ε' (fun x ↦ ∑ i ∈ s, f i x) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, hε, hε'⟩
  · rw [Finset.smul_sum]; exact Finset.sum_congr rfl (fun i hi ↦ (h i hi).sPar x)
  · rw [Finset.smul_sum]; exact Finset.sum_congr rfl (fun i hi ↦ (h i hi).aPar x)
  · exact Finset.sum_congr rfl (fun i hi ↦ (h i hi).per x)

/-- The `s` derivative reverses the `s` sign. -/
private theorem dds {ε ε' : ℝ} {φ : P3 → ℝ} (h : Par ε ε' φ) :
    Par (-ε) ε' (AffineCore.CascadeClasses.dd AffineCore.CascadeClasses.Ltr.s.vec φ) :=
  ⟨h.sPar.dd_reversed sNegL_sNegL (unit_ne_zero_56A h.sUnit) sNegL_vec_s,
    h.aPar.dd_fixed aNegL_aNegL (unit_ne_zero_56A h.aUnit) aNegL_vec_s, h.per.dd _,
    unit_neg_56A h.sUnit, h.aUnit⟩

/-- The time derivative keeps both signs. -/
private theorem ddt {ε ε' : ℝ} {φ : P3 → ℝ} (h : Par ε ε' φ) :
    Par ε ε' (AffineCore.CascadeClasses.dd AffineCore.CascadeClasses.Ltr.t.vec φ) :=
  ⟨h.sPar.dd_fixed sNegL_sNegL (unit_ne_zero_56A h.sUnit) (by simp [ Ltr.vec]),
    h.aPar.dd_fixed aNegL_aNegL (unit_ne_zero_56A h.aUnit) (by simp [ Ltr.vec]),
    h.per.dd _, h.sUnit, h.aUnit⟩

/-- A slow derivative reverses the `a` sign. -/
private theorem ddirA {ε ε' : ℝ} {φ : P3 → ℝ} (h : Par ε ε' φ) (v : EuclideanSpace ℝ (Fin 2)) :
    Par ε (-ε') (AffineCore.CascadeClasses.dd ((0 : ℝ), (0 : ℝ), v) φ) :=
  ⟨h.sPar.dd_fixed sNegL_sNegL (unit_ne_zero_56A h.sUnit) (by simp),
    h.aPar.dd_reversed aNegL_aNegL (unit_ne_zero_56A h.aUnit) (by simp),
    h.per.dd _, h.sUnit, unit_neg_56A h.aUnit⟩

/-- The derivative along `a k` reverses the `a` sign. -/
private theorem dda {ε ε' : ℝ} {φ : P3 → ℝ} (h : Par ε ε' φ) (k : Fin 2) :
    Par ε (-ε') (AffineCore.CascadeClasses.dd (AffineCore.CascadeClasses.Ltr.a k).vec φ) :=
  h.ddirA _

/-- The derivative along `p⊥` reverses the `a` sign. -/
theorem dperp {ε ε' : ℝ} {φ : P3 → ℝ} (h : Par ε ε' φ) (p : EuclideanSpace ℝ (Fin 2)) :
    Par ε (-ε') (AffineCore.CascadeClasses.dperp p φ) :=
  h.ddirA _

/-- The `s` antiderivative reverses the `s` sign. -/
theorem sAnti {ε ε' : ℝ} {φ : P3 → ℝ} (h : Par ε ε' φ) :
    Par (-ε) ε' (AffineCore.CascadeClasses.sAnti φ) :=
  ⟨sParity_sAnti h.sPar h.per, aParity_sAnti h.aPar, sAnti_periodic h.per, unit_neg_56A h.sUnit,
    h.aUnit⟩

/-- The zero mean projection keeps both signs. -/
theorem Pne {ε ε' : ℝ} {φ : P3 → ℝ} (h : Par ε ε' φ) :
    Par ε ε' (AffineCore.CascadeClasses.Pne φ) :=
  ⟨sParity_Pne h.sUnit h.sPar h.per, aParity_Pne h.aPar, Pne_periodic h.per, h.sUnit, h.aUnit⟩

/-- The stream function reverses the `s` sign. -/
private theorem psi {ε ε' : ℝ} {φ : P3 → ℝ} (L : AffineCore.Cascade.LayerCoeffs) (h : Par ε ε' φ) :
    Par (-ε) ε' (AffineCore.Cascade.Psi L φ) :=
  (h.sAnti.tcoef L.kinv).const_mul _

/-- The Jacobian `Js p Ψ Φ` has the signs `-(ε δ)` and `-(ε' δ')`. -/
theorem Js {ε ε' δ δ' : ℝ} {Ψ Φ : P3 → ℝ} (hΨ : Par ε ε' Ψ) (hΦ : Par δ δ' Φ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Par (-(ε * δ)) (-(ε' * δ')) (AffineCore.CascadeClasses.Js p Ψ Φ) := by
  have h1 := (hΨ.dds.mul (hΦ.dperp p)).cast (show -ε * δ = -(ε * δ) by ring)
    (show ε' * -δ' = -(ε' * δ') by ring)
  have h2 := ((hΦ.dds).mul (hΨ.dperp p)).cast (show -δ * ε = -(ε * δ) by ring)
    (show δ' * -ε' = -(ε' * δ') by ring)
  exact h1.sub h2

/-- The bracket `brA Ψ Φ` has the signs `ε δ` and `ε' δ'`. -/
theorem brA {ε ε' δ δ' : ℝ} {Ψ Φ : P3 → ℝ} (hΨ : Par ε ε' Ψ) (hΦ : Par δ δ' Φ) :
    Par (ε * δ) (ε' * δ') (AffineCore.CascadeClasses.brA Ψ Φ) := by
  have h1 := ((hΨ.dda 1).mul (hΦ.dda 0)).neg.cast rfl (show -ε' * -δ' = ε' * δ' by ring)
  have h2 := ((hΨ.dda 0).mul (hΦ.dda 1)).cast rfl (show -ε' * -δ' = ε' * δ' by ring)
  exact h1.add h2

/-- `D1 cp` reverses both signs. -/
theorem D1 {ε ε' : ℝ} {Ψ : P3 → ℝ} (hΨ : Par ε ε' Ψ) (cp : Fin 2 → ℝ → ℝ) :
    Par (-ε) (-ε') (AffineCore.CascadeClasses.D1 cp Ψ) :=
  (((hΨ.dds.dda 0).tcoef (cp 0)).add ((hΨ.dds.dda 1).tcoef (cp 1))).const_mul 2

/-- `DeltaM Cm` keeps both signs. -/
theorem DeltaM {ε ε' : ℝ} {Ψ : P3 → ℝ} (hΨ : Par ε ε' Ψ) (Cm : Fin 2 → Fin 2 → ℝ → ℝ) :
    Par ε ε' (AffineCore.CascadeClasses.DeltaM Cm Ψ) := by
  have hkl : ∀ k l, Par ε ε' (fun x ↦ Cm k l x.1 *
      AffineCore.CascadeClasses.dd (AffineCore.CascadeClasses.Ltr.a k).vec
        (AffineCore.CascadeClasses.dd (AffineCore.CascadeClasses.Ltr.a l).vec Ψ) x) :=
    fun k l ↦ (((hΨ.dda l).dda k).tcoef (Cm k l)).cast rfl (show - -ε' = ε' by ring)
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, hΨ.sUnit, hΨ.aUnit⟩
  · simp only [AffineCore.CascadeClasses.DeltaM, Fin.sum_univ_two, smul_eq_mul]
    have e00 := (hkl 0 0).sPar x; have e01 := (hkl 0 1).sPar x
    have e10 := (hkl 1 0).sPar x; have e11 := (hkl 1 1).sPar x
    simp only [smul_eq_mul] at e00 e01 e10 e11
    linear_combination e00 + e01 + e10 + e11
  · simp only [AffineCore.CascadeClasses.DeltaM, Fin.sum_univ_two, smul_eq_mul]
    have e00 := (hkl 0 0).aPar x; have e01 := (hkl 0 1).aPar x
    have e10 := (hkl 1 0).aPar x; have e11 := (hkl 1 1).aPar x
    simp only [smul_eq_mul] at e00 e01 e10 e11
    linear_combination e00 + e01 + e10 + e11
  · simp only [AffineCore.CascadeClasses.DeltaM, Fin.sum_univ_two]
    have e00 := (hkl 0 0).per x; have e01 := (hkl 0 1).per x
    have e10 := (hkl 1 0).per x; have e11 := (hkl 1 1).per x
    linear_combination e00 + e01 + e10 + e11

end Par

namespace Par

/-- Parity passes along pointwise equality. -/
theorem congr {ε ε' : ℝ} {φ ψ : P3 → ℝ} (h : Par ε ε' φ) (e : ∀ x, ψ x = φ x) : Par ε ε' ψ := by
  have : ψ = φ := funext e
  rw [this]; exact h

end Par

/-- `Par` gives the statement's `BiParity`. -/
theorem toBi_56A {ε ε' : ℝ} {φ : P3 → ℝ} (h : Par ε ε' φ) : AffineCore.Cascade.BiParity ε ε' φ :=
  ⟨fun x ↦ by have e := h.sPar x; simpa [sNegL_apply, smul_eq_mul] using e,
    fun x ↦ by have e := h.aPar x; simpa [aNegL_apply, smul_eq_mul] using e⟩

open AffineCore.Cascade

/-- `epsSign i * epsSign j = -epsSign n` when `i + j + 1 = n`. -/
theorem eps_pair1_56A {i j n : ℕ} (h : i + j + 1 = n) : epsSign i * epsSign j = -epsSign n := by
  rw [epsSign_mul_56A, ← h, epsSign_succ_56A]; ring

/-- `epsSign i * epsSign j = epsSign n` when `i + j + 2 = n`. -/
private theorem eps_pair2_56A {i j n : ℕ} (h : i + j + 2 = n) :
    epsSign i * epsSign j = epsSign n := by
  rw [epsSign_mul_56A, ← h, show i + j + 2 = (i + j + 1) + 1 by ring, epsSign_succ_56A,
    epsSign_succ_56A]; ring

/-- The levels below `n` have the parities of part A: temperature and vorticity of level `j` have
signs `-epsSign j` in `s` and `epsSign j` in `a`. -/
@[expose] def LevPar (Y : ℕ → LevelPair) (n : ℕ) : Prop :=
  ∀ j < n, Par (-epsSign j) (epsSign j) (lvV Y j) ∧ Par (-epsSign j) (epsSign j) (lvW Y j)

/-- The level parities below `n` give those below any `m ≤ n`. -/
theorem LevPar.mono {Y : ℕ → LevelPair} {m n : ℕ} (h : LevPar Y n) (hm : m ≤ n) : LevPar Y m :=
  fun j hj ↦ h j (lt_of_lt_of_le hj hm)

/-- Truncating a family with the level parities below `m` gives a family with the level parities at
every level. -/
theorem levPar_trunc_56A {Y : ℕ → LevelPair} {m : ℕ} (h : LevPar Y m) (n : ℕ) :
    LevPar (truncLv Y m) n := by
  intro j _
  by_cases hj : j < m
  · have e1 : lvV (truncLv Y m) j = lvV Y j := by simp [lvV, truncLv, hj]
    have e2 : lvW (truncLv Y m) j = lvW Y j := by simp [lvW, truncLv, hj]
    rw [e1, e2]; exact h j hj
  · have e1 : lvV (truncLv Y m) j = fun _ ↦ 0 := by simp [lvV, truncLv, hj]
    have e2 : lvW (truncLv Y m) j = fun _ ↦ 0 := by simp [lvW, truncLv, hj]
    rw [e1, e2]
    exact ⟨Par.zero (unit_neg_56A (lsign_cases j)) (lsign_cases j),
      Par.zero (unit_neg_56A (lsign_cases j)) (lsign_cases j)⟩

/-- The stream function of level `j` has signs `epsSign j` in `s` and in `a`. -/
theorem psiLv_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {n j : ℕ} (h : LevPar Y n)
    (hj : j < n) : Par (epsSign j) (epsSign j) (PsiLv L Y j) :=
  ((h j hj).2.psi L).cast (neg_neg _) rfl

/-- The flat correction of level `q` has signs `epsSign q` in `s` and in `a`. -/
private theorem zflat_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} :
    ∀ q : ℕ, LevPar Y q → Par (epsSign q) (epsSign q) (Zflat L Y q)
  | 0 => fun _ ↦ Par.zero (lsign_cases 0) (lsign_cases 0)
  | 1 => fun h ↦
    (((psiLv_par_56A L h (Nat.lt_succ_self 0)).D1 L.cp).const_mul L.N).cast
      (by rw [epsSign_succ_56A]) (by rw [epsSign_succ_56A])
  | q + 2 => fun h ↦ by
    have h1 := (((psiLv_par_56A L h (by omega : q + 1 < q + 2)).D1 L.cp).const_mul L.N).cast
      (show -epsSign (q + 1) = epsSign (q + 2) by rw [epsSign_succ_56A (q + 1)])
      (show -epsSign (q + 1) = epsSign (q + 2) by rw [epsSign_succ_56A (q + 1)])
    have h2 := ((psiLv_par_56A L h (by omega : q < q + 2)).DeltaM L.Cm).cast
      (show epsSign q = epsSign (q + 2) by rw [epsSign_succ_56A, epsSign_succ_56A, neg_neg])
      (show epsSign q = epsSign (q + 2) by rw [epsSign_succ_56A, epsSign_succ_56A, neg_neg])
    exact h1.add h2

/-- The correction `Zq` of level `q` has signs `epsSign q` in `s` and in `a`. -/
theorem zq_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {q : ℕ} (h : LevPar Y (q + 1)) :
    Par (epsSign q) (epsSign q) (Zq L Y q) := by
  have hP := psiLv_par_56A L h (Nat.lt_succ_self q)
  have h1 := ((hP.dds.dds.tcoef L.kap).const_mul (L.N ^ 2)).cast (neg_neg _) rfl
  have h2 := zflat_par_56A L q (h.mono (Nat.le_succ q))
  exact (h1.add h2).congr (fun x ↦ by simp only [Zq]; ring)

/-- The correction `calZ` of level `q ≥ 1` has signs `epsSign q` in `s` and in `a`. -/
theorem calZ_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {q : ℕ} (h : LevPar Y q)
    (hq : 1 ≤ q) : Par (epsSign q) (epsSign q) (calZ L Y q) := by
  have hW := (h (q - 1) (by omega)).2
  have hZ1 : Par (epsSign q) (epsSign q) (termZ1 L Y q) :=
    (((((hW.dda 0).tcoef (L.cp 0)).add ((hW.dda 1).tcoef (L.cp 1))).tcoef L.kinv).const_mul
      (2 / L.N)).cast (by rw [LeafT1Aux.lsign_pred_T1 hq, neg_neg])
        (by rw [LeafT1Aux.lsign_pred_T1 hq, neg_neg])
  have hZ2 : Par (epsSign q) (epsSign q) (termZ2 L Y q) := by
    match q, h with
    | 0, _ => exact absurd hq (by norm_num)
    | 1, _ => exact Par.zero (lsign_cases 1) (lsign_cases 1)
    | q + 2, h =>
      exact (((psiLv_par_56A L h (by omega : q < q + 2)).DeltaM L.Cm).const_mul
        (L.sigma / L.N)).cast
        (show epsSign q = epsSign (q + 2) by rw [epsSign_succ_56A, epsSign_succ_56A, neg_neg])
        (show epsSign q = epsSign (q + 2) by rw [epsSign_succ_56A, epsSign_succ_56A, neg_neg])
  exact hZ1.add hZ2

/-- `termT1` of level `n ≥ 1` has signs `-epsSign n` in `s` and `epsSign n` in `a`. -/
private theorem termT1_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {n : ℕ} (h : LevPar Y n)
    (hn : 1 ≤ n) : Par (-epsSign n) (epsSign n) (termT1 L Y n) := by
  have hP := psiLv_par_56A L h (by omega : n - 1 < n)
  have e1 : epsSign (n - 1) = -epsSign n := LeafT1Aux.lsign_pred_T1 hn
  exact (((hP.dda 1).neg.mul_tcoef (L.Gt 0)).add ((hP.dda 0).mul_tcoef (L.Gt 1))).cast e1
    (by rw [e1, neg_neg])

/-- `termT2` of level `n` has signs `-epsSign n` in `s` and `epsSign n` in `a`. -/
private theorem termT2_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {n : ℕ} (h : LevPar Y n) :
    Par (-epsSign n) (epsSign n) (termT2 L Y n) := by
  refine (Par.sum (unit_neg_56A (lsign_cases n)) (lsign_cases n) (Finset.range n)
    (fun i hi ↦ ?_)).const_mul L.N
  have hi' := Finset.mem_range.1 hi
  have key := eps_pair1_56A (i := i) (j := n - 1 - i) (n := n) (by omega)
  exact ((psiLv_par_56A L h hi').Js (h (n - 1 - i) (by omega)).1 L.p).cast
    (by rw [mul_neg, neg_neg, key]) (by rw [key, neg_neg])

/-- `termT3` of level `n` has signs `-epsSign n` in `s` and `epsSign n` in `a`. -/
private theorem termT3_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {n : ℕ} (h : LevPar Y n) :
    Par (-epsSign n) (epsSign n) (termT3 L Y n) := by
  refine Par.sum (unit_neg_56A (lsign_cases n)) (lsign_cases n)
    (Finset.range (n - 1)) (fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  have key := eps_pair2_56A (i := i) (j := n - 2 - i) (n := n) (by omega)
  exact ((psiLv_par_56A L h (by omega)).brA (h (n - 2 - i) (by omega)).1).cast
    (by rw [mul_neg, key]) (by rw [key])

/-- The temperature source of level `n ≥ 1` has signs `-epsSign n` in `s` and `epsSign n` in `a`. -/
theorem stheta_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {n : ℕ} (h : LevPar Y n)
    (hn : 1 ≤ n) : Par (-epsSign n) (epsSign n) (Stheta L Y n) :=
  ((termT1_par_56A L h hn).add (termT2_par_56A L h)).add (termT3_par_56A L h)

/-- `termU1` of level `n ≥ 1` has signs `epsSign n` in `s` and in `a`. -/
private theorem termU1_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {n : ℕ} (h : LevPar Y n)
    (hn : 1 ≤ n) : Par (epsSign n) (epsSign n) (termU1 L Y n) := by
  have hP := psiLv_par_56A L h (by omega : n - 1 < n)
  have e1 : -epsSign (n - 1) = epsSign n := by rw [LeafT1Aux.lsign_pred_T1 hn, neg_neg]
  exact (((hP.D1 L.cp).const_mul L.N).cast e1 e1).ddt

/-- `termU2` of level `n` has signs `epsSign n` in `s` and in `a`. -/
private theorem termU2_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} :
    ∀ n : ℕ, LevPar Y n → Par (epsSign n) (epsSign n) (termU2 L Y n)
  | 0 => fun _ ↦ Par.zero (lsign_cases 0) (lsign_cases 0)
  | 1 => fun _ ↦ Par.zero (lsign_cases 1) (lsign_cases 1)
  | n + 2 => fun h ↦
    ((psiLv_par_56A L h (by omega : n < n + 2)).DeltaM L.Cm).ddt.cast
      (show epsSign n = epsSign (n + 2) by rw [epsSign_succ_56A, epsSign_succ_56A, neg_neg])
      (show epsSign n = epsSign (n + 2) by rw [epsSign_succ_56A, epsSign_succ_56A, neg_neg])

/-- `termU3` of level `n ≥ 1` has signs `epsSign n` in `s` and in `a`. -/
private theorem termU3_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {n : ℕ} (h : LevPar Y n)
    (hn : 1 ≤ n) : Par (epsSign n) (epsSign n) (termU3 L Y n) := by
  have hV := (h (n - 1) (by omega)).1
  have e1 : -epsSign (n - 1) = epsSign n := by rw [LeafT1Aux.lsign_pred_T1 hn, neg_neg]
  exact ((((hV.dda 0).tcoef (L.e1t 0)).add ((hV.dda 1).tcoef (L.e1t 1))).neg).cast e1 e1

/-- `termU4` of level `n` has signs `epsSign n` in `s` and in `a`. -/
private theorem termU4_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {n : ℕ} (h : LevPar Y n) :
    Par (epsSign n) (epsSign n) (termU4 L Y n) := by
  refine (Par.sum (lsign_cases n) (lsign_cases n) (Finset.range n)
    (fun i hi ↦ ?_)).const_mul L.N
  have hi' := Finset.mem_range.1 hi
  have key := eps_pair1_56A (i := i) (j := n - 1 - i) (n := n) (by omega)
  have hZ := zq_par_56A L (q := n - 1 - i) (h.mono (by omega))
  exact ((psiLv_par_56A L h hi').Js hZ L.p).cast (by rw [key, neg_neg]) (by rw [key, neg_neg])

/-- `termU5` of level `n` has signs `epsSign n` in `s` and in `a`. -/
private theorem termU5_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {n : ℕ} (h : LevPar Y n) :
    Par (epsSign n) (epsSign n) (termU5 L Y n) := by
  refine Par.sum (lsign_cases n) (lsign_cases n) (Finset.range (n - 1))
    (fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  have key := eps_pair2_56A (i := i) (j := n - 2 - i) (n := n) (by omega)
  have hZ := zq_par_56A L (q := n - 2 - i) (h.mono (by omega))
  exact ((psiLv_par_56A L h (by omega)).brA hZ).cast key key

/-- The vorticity source `Somega` of level `n ≥ 1` has signs `epsSign n` in `s` and in `a`. -/
theorem somega_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {n : ℕ} (h : LevPar Y n)
    (hn : 1 ≤ n) : Par (epsSign n) (epsSign n) (Somega L Y n) :=
  ((((termU1_par_56A L h hn).add (termU2_par_56A L n h)).add (termU3_par_56A L h hn)).add
    (termU4_par_56A L h)).add (termU5_par_56A L h)

/-- The scaled vorticity source `Stomega` of level `n ≥ 1` has signs `epsSign n` in `s` and in `a`.
-/
theorem stomega_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {n : ℕ} (h : LevPar Y n)
    (hn : 1 ≤ n) : Par (epsSign n) (epsSign n) (Stomega L Y n) :=
  (somega_par_56A L h hn).const_mul (L.sigma / L.N)

/-- The ramp source of the temperature is odd in `s` and even in `a`. -/
theorem sthetaRamp_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} (h : LevPar Y 1) :
    Par (-1) 1 (SthetaRamp L Y) := by
  have hV := (h 0 Nat.one_pos).1
  have hP := psiLv_par_56A L h Nat.one_pos
  rw [lsign_zero] at hV hP
  have h2 := (hP.dds.tcoef L.c1).const_mul L.N
  exact (hV.ddt.add h2).congr (fun x ↦ by simp only [SthetaRamp]; ring)

/-- The ramp source of the vorticity is even in `s` and in `a`. -/
theorem somegaRamp_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} (h : LevPar Y 1) :
    Par 1 1 (SomegaRamp L Y) := by
  have hV := (h 0 Nat.one_pos).1
  have hP := psiLv_par_56A L h Nat.one_pos
  rw [lsign_zero] at hV hP
  have h1 : Par 1 1 (fun y : P3 ↦ L.N ^ 2 * L.kap y.1 *
      AffineCore.CascadeClasses.dd AffineCore.CascadeClasses.Ltr.s.vec
        (AffineCore.CascadeClasses.dd AffineCore.CascadeClasses.Ltr.s.vec (PsiLv L Y 0)) y) :=
    (((hP.dds.dds.tcoef L.kap).const_mul (L.N ^ 2)).cast (neg_neg _) rfl).congr
      (fun x ↦ by ring)
  have h2 := ((hV.dds.tcoef L.c2).const_mul L.N).cast (neg_neg _) rfl
  exact (h1.ddt.sub h2).congr (fun x ↦ by simp only [SomegaRamp]; ring)

/-- The temperature forcing of level `n ≥ 1` has signs `-epsSign n` in `s` and `epsSign n` in `a`.
-/
private theorem fTheta_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {n : ℕ} (h : LevPar Y n)
    (hn : 1 ≤ n) : Par (-epsSign n) (epsSign n) (fTheta L Y n) :=
  (stheta_par_56A L h hn).Pne.neg

/-- The vorticity forcing of level `n ≥ 1` has signs `-epsSign n` in `s` and `epsSign n` in `a`. -/
private theorem fOmega_par_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {n : ℕ} (h : LevPar Y n)
    (hn : 1 ≤ n) : Par (-epsSign n) (epsSign n) (fOmega L Y n) :=
  (stomega_par_56A L h hn).Pne.sAnti.neg

/-- The forcing pair of level `n ≥ 1` has sign `-epsSign n` under `s ↦ -s`. -/
theorem fPair_reflect_s_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {n : ℕ} (h : LevPar Y n)
    (hn : 1 ≤ n) (x : P3) :
    fPair L Y n (x.1, -x.2.1, x.2.2) = (-epsSign n) • fPair L Y n x := by
  have h1 := (fTheta_par_56A L h hn).sPar x
  have h2 := (fOmega_par_56A L h hn).sPar x
  simp only [sNegL_apply, smul_eq_mul] at h1 h2
  simp only [fPair, h1, h2, smul_add, smul_smul]

/-- The forcing pair of level `n ≥ 1` has sign `epsSign n` under `a ↦ -a`. -/
theorem fPair_reflect_a_56A (L : LayerCoeffs) {Y : ℕ → LevelPair} {n : ℕ} (h : LevPar Y n)
    (hn : 1 ≤ n) (x : P3) :
    fPair L Y n (x.1, x.2.1, -x.2.2) = (epsSign n) • fPair L Y n x := by
  have h1 := (fTheta_par_56A L h hn).aPar x
  have h2 := (fOmega_par_56A L h hn).aPar x
  simp only [aNegL_apply, smul_eq_mul] at h1 h2
  simp only [fPair, h1, h2, smul_add, smul_smul]

/-- The level zero shape `P(t) F(s) f(a / ℓ)` is odd in `s` and even in `a` when `F` is odd and `2π`
periodic and `f` is even. -/
theorem level0_par_56A {P : ℝ → ℝ} {F : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ℓ : ℝ}
    (hFodd : ∀ s : ℝ, F (-s) = -F s) (hFper : Function.Periodic F (2 * π))
    (hfeven : ∀ a : EuclideanSpace ℝ (Fin 2), f (-a) = f a) :
    Par (-epsSign 0) (epsSign 0) (fun z : P3 ↦ P z.1 * F z.2.1 * gLift ℓ f z) := by
  rw [lsign_zero]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, by norm_num, by norm_num⟩
  · simp only [sNegL_apply, gLift, hFodd, smul_eq_mul]; ring
  · simp only [aNegL_apply, gLift, smul_neg, hfeven, smul_eq_mul]; ring
  · show P (x + sPer).1 * F (x + sPer).2.1 * gLift ℓ f (x + sPer) = P x.1 * F x.2.1 * gLift ℓ f x
    simp only [gLift, sPer, Prod.fst_add, Prod.snd_add, add_zero, hFper x.2.1]

/-- In natural coordinates `x ↦ (N ⟨ζ, x⟩, Minv x)`, a function with signs `ε` and `ε'` picks up the
factor `ε ε'` under `x ↦ -x`. -/
private theorem natural_neg_56A {ε ε' : ℝ} {Φ : P3 → ℝ} (hs : HasParity sNegL ε Φ)
    (ha : HasParity aNegL ε' Φ)
    (N : ℝ) (zeta : ℝ → EuclideanSpace ℝ (Fin 2))
    (Minv : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    AffineCore.CascadeClasses.natural N zeta Minv Φ (t, -x)
      = (ε * ε') * AffineCore.CascadeClasses.natural N zeta Minv Φ (t, x) := by
  simp only [AffineCore.CascadeClasses.natural, inner_neg_right, mul_neg, map_neg]
  have h1 := hs ((t, N * inner ℝ (zeta t) x, -(Minv t x)) : P3)
  have h2 := ha ((t, N * inner ℝ (zeta t) x, Minv t x) : P3)
  simp only [sNegL_apply, aNegL_apply, smul_eq_mul] at h1 h2
  rw [h1, h2, mul_assoc]

/-- A function with signs `-ε` and `ε` is odd in `x` in natural coordinates. -/
theorem natural_odd_56A {ε : ℝ} {Φ : P3 → ℝ} (h : Par (-ε) ε Φ) (N : ℝ)
    (zeta : ℝ → EuclideanSpace ℝ (Fin 2))
    (Minv : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    AffineCore.CascadeClasses.natural N zeta Minv Φ (t, -x)
      = -AffineCore.CascadeClasses.natural N zeta Minv Φ (t, x) := by
  rw [natural_neg_56A h.sPar h.aPar]
  rcases h.aUnit with e | e <;> rw [e] <;> ring

/-- A function with signs `ε` and `ε` is even in `x` in natural coordinates. -/
theorem natural_even_56A {ε : ℝ} {Φ : P3 → ℝ} (h : Par ε ε Φ) (N : ℝ)
    (zeta : ℝ → EuclideanSpace ℝ (Fin 2))
    (Minv : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    AffineCore.CascadeClasses.natural N zeta Minv Φ (t, -x)
      = AffineCore.CascadeClasses.natural N zeta Minv Φ (t, x) := by
  rw [natural_neg_56A h.sPar h.aPar]
  rcases h.aUnit with e | e <;> rw [e] <;> ring

/-- A function that is odd in `s` has zero `s` mean. -/
theorem smean_zero_56A {ε' : ℝ} {φ : P3 → ℝ} (h : Par (-1) ε' φ) (z : P3) :
    AffineCore.CascadeClasses.smean φ z = 0 :=
  sOdd_smean_eq_zero h.sPar h.per z

end AffineCore.Construction.Cascade.ParityCalculus
