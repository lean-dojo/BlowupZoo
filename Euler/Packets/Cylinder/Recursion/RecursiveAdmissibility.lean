/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Forcing
public import Euler.Packets.Cylinder.Recursion.MeanStep
public import Euler.Packets.Cylinder.High.Support
public import Euler.Analysis.Cylinder.Paths.Product.Support

/-!
# Admissible inputs of the transverse inverse

A field witness with support in the packet set and zero angle mean is an input of the transverse
inverse (3.29). The high forcing of the recursion is such an input for `p ≥ 2`. Field witnesses
transport along equal time endpoints.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set MeasureTheory Euler.LpCylinderPaths Euler.CylinderPathProduct Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- A supported field witness with zero angle mean as a transverse forcing. -/
@[expose] def transverseForcing (D : Euler.TransversePacketProvider.Data U) {raw : VectorField}
    (G : Field P D.T raw)
    (hs : ∀ t, G.path t ∈ Supported P ℝ^3 D.support D.support_measurable)
    (hm : ∀ (t : Icc (0 : ℝ) D.T) x,
      (∫ θ in (0 : ℝ)..P, raw (t, (x, θ))) = 0) :
    Euler.TransversePacketProvider.Forcing P D raw where
  path := supportedPath P D.support D.support_measurable G.path hs
  path_orbit := by simpa only [include_supportedPath] using G.orbit
  raw_eq t x θ := by simpa only [include_supportedPath] using G.raw_eq t x θ
  mean_zero t := G.average_zero_of_raw_integral hm t

/-- The transverse forcing from pointwise support of the raw field. -/
@[expose] def transverseForcingOfRaw (D : Euler.TransversePacketProvider.Data U) {raw : VectorField}
    (G : Field P D.T raw)
    (hs : ∀ (t : Icc (0 : ℝ) D.T) x, x ∉ D.support → ∀ θ : ℝ, raw (t, (x, θ)) = 0)
    (hm : ∀ (t : Icc (0 : ℝ) D.T) x,
      (∫ θ in (0 : ℝ)..P, raw (t, (x, θ))) = 0) :
    Euler.TransversePacketProvider.Forcing P D raw :=
  G.transverseForcing D (G.supported_of_raw_zero D.support D.support_measurable hs) hm

end Euler.PacketCylinderField.Field

end

end

section

/-! The recursive high forcing is admissible for the constructed transverse inverse. -/

noncomputable section

namespace Euler.PacketCylinderField

open Set MeasureTheory Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)]

/-- Transport of a field witness along equal time endpoints. -/
@[expose] def Field.changeTime {raw : VectorField} {T' : ℝ} (G : Field P T raw) (h : T = T') :
    Field P T' raw := h ▸ G

/-- Time derivative witnesses transport along equal time endpoints. -/
theorem Field.changeTime_derivative {raw raw_t : VectorField} {T' : ℝ}
    (G : Field P T raw) (H : Field P T raw_t) (h : T = T') (hT : 0 ≤ T) (hT' : 0 ≤ T')
    (hd : TimeDerivative hT G H) :
    TimeDerivative hT' (G.changeTime h) (H.changeTime h) := by
  subst T'
  exact hd

/-- The transverse forcing after a change of time endpoint. -/
def Field.transverseForcingOfRawTime
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D : Euler.TransversePacketProvider.Data U) {raw : VectorField} (G : Field P T raw)
    (hT : T = D.T)
    (hs : ∀ (t : Icc (0 : ℝ) T) x, x ∉ D.support → ∀ θ : ℝ, raw (t, (x, θ)) = 0)
    (hm : ∀ (t : Icc (0 : ℝ) T) x, (∫ θ in (0 : ℝ)..P, raw (t, (x, θ))) = 0) :
    Euler.TransversePacketProvider.Forcing P D raw := by
  subst T
  exact G.transverseForcingOfRaw D hs hm

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Euler.TransversePacketProvider.Data U) (hT : M.T = D.T)
  {O : Operators} {p : ℕ} {a : ℕ → Profile}

/-- The high forcing of grade `p ≥ 2` as a transverse forcing. -/
def PrefixFields.highForcing (F : PrefixFields P M.T p a) (C : CoefficientData P M.T O)
    (hp : 2 ≤ p) {corrector_t : VectorField} (Ct : Field P M.T corrector_t)
    (hCt : TimeDerivative M.T_pos.le
      (F.corrector (p - 1)
        (Nat.sub_lt (lt_of_lt_of_le (Nat.zero_lt_succ 1) hp) (Nat.zero_lt_succ 0))) Ct)
    (pressure : Field P M.T (pressureGradient (a (p - 1)).highPressure))
    (hmean : O.meanSolve = Euler.MeanPacketProvider.meanSolve M)
    (L : PrefixLocality M.T p a D.support)
    (hpressure : ∀ (t : Icc (0 : ℝ) M.T) x, x ∉ D.support → ∀ θ : ℝ,
      pressureGradient (a (p-1)).highPressure (t, (x, θ)) = 0) :
    Euler.TransversePacketProvider.Forcing P D (Euler.PacketProfileRecursion.highForce O p a) :=
  (F.solvedHighForce M C hp Ct hCt pressure hmean).transverseForcingOfRawTime D hT
    (F.highForce_zero_outside C hp M.T_pos Ct hCt D.support D.support_compact.isClosed L hpressure)
    (F.solvedHighForce_mean_zero M C hp Ct hCt pressure hmean)

end Euler.PacketCylinderField

end

end
