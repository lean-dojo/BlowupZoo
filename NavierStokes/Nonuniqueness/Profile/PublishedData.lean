/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.WeakDivergence
public import CAS.Numerics.Binary64

/-!
# Exact coefficient inputs from the published Navier–Stokes candidate

The four binary64 arrays in pinned `UP.mat` are each stored as one packed natural
literal, from which `Binary64WordTree.ofPacked` builds a balanced, length-indexed
word tree; the words are decoded with exact rational arithmetic. The continuum
candidate uses the exact angular conversion and polar coefficient overwrite already
proved in the reconstruction modules. It need not coincide bit for bit with Julia's
rounded intermediate operations or grid evaluation.

The data extraction checks the source hash and verifies the rational decoder
against every stored finite value. These provenance checks do not prove residual,
compensation, or unstable-eigenpair bounds. The reconstructed field is continuous
at the origin and globally divergence free in the distributional sense.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Row-major binary64 words for the stored radial frequency coefficients. -/
def publishedRadialWords : Binary64WordTree (300 * 150) :=
  binary64_words% (include_str "Data/u1.hex")

/-- Row-major binary64 words for the stored polar input, before its overwrite. -/
def publishedPolarWords : Binary64WordTree (301 * 150) :=
  binary64_words% (include_str "Data/u2.hex")

/-- Row-major binary64 words for the stored swirl frequency coefficients. -/
def publishedSwirlWords : Binary64WordTree (300 * 150) :=
  binary64_words% (include_str "Data/u3.hex")

/-- Row-major binary64 words for the stored pressure frequency coefficients. -/
def publishedPressureWords : Binary64WordTree (300 * 150) :=
  binary64_words% (include_str "Data/p.hex")

/-- Exact rational decoding in the source's radial-row/angular-column indexing. -/
def publishedCoefficient {M : ℕ} (words : Binary64WordTree (M * 150))
    (m : Fin M) (l : Fin 150) : ℚ :=
  words.value ⟨150 * m.val + l.val, by have := m.isLt; have := l.isLt; omega⟩

/-- The exact continuum candidate built from all four published input arrays.
Its polar velocity is reconstructed from the radial input, not the stored polar array. -/
def publishedCandidate : CandidateCoefficients 300 150 :=
  upCandidate (publishedCoefficient publishedRadialWords)
    (publishedCoefficient publishedSwirlWords) (publishedCoefficient publishedPressureWords)
    (publishedCoefficient publishedPolarWords)

end NavierStokes.SpectralProfile
