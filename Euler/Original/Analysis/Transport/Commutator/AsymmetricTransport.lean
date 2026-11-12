/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Sobolev.Transport.Bilinear

/-!
# Asymmetric Sobolev transport

The transport map `(u, v) ↦ ∑ᵢ Lᵢ(u) ∂ᵢ v` as a bounded bilinear map `Hˢ × Hˢ⁺¹ → Hˢ` on the
periodic cylinder, for `s ≥ 6`. The coefficient `u` needs no extra derivative. This is the
form of transport used in the parabolic source upgrade.

## Main definitions

* `Euler.AsymmetricTransport.asymmetricTransport`: the bilinear map `Hˢ × Hˢ⁺¹ → Hˢ`.

## Main results

* `Euler.AsymmetricTransport.asymmetricTransport_eq`: it agrees with `transportBilinear` on
  `Hˢ⁺¹ × Hˢ⁺¹`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.AsymmetricTransport

open Euler.CylinderSobolevSpace Euler.SobolevL2Product Euler.SobolevTransport
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The transport map `Hˢ × Hˢ⁺¹ → Hˢ`, `(u, v) ↦ ∑ᵢ Lᵢ(u) ∂ᵢ v`. The coefficient `u` needs no
extra derivative. -/
@[expose] def asymmetricTransport {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    SobolevSpace period s →L[ℝ] SobolevSpace period (s+1) →L[ℝ] SobolevSpace period s :=
  ∑ i : Fin 4, (productHqBilinear period hs (L i) (hL i)).bilinearComp
    (ContinuousLinearMap.id ℝ (SobolevSpace period s)) (derivativeOperator period s i)

/-- `asymmetricTransport u v = ∑ᵢ Lᵢ(u) ∂ᵢ v`, with the products taken in `Hˢ`. -/
theorem asymmetricTransport_apply {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u : SobolevSpace period s) (v : SobolevSpace period (s + 1)) :
    asymmetricTransport period hs L hL u v = ∑ i : Fin 4,
      productHq period hs (L i) (hL i) u (derivativeOperator period s i v) := by rfl

/-- On `Hˢ⁺¹ × Hˢ⁺¹` the asymmetric map agrees with `transportBilinear`. -/
theorem asymmetricTransport_eq {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s + 1)) :
    asymmetricTransport period hs L hL (truncateOperator period s u) v =
      transportBilinear period hs L hL u v := by rfl

end Euler.AsymmetricTransport
