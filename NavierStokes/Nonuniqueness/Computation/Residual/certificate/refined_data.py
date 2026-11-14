# generator of Profile/RefinedResidualData.lean: chunked truncated data rows of the refined candidate
import sys
import os
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, *(['..'] * 7))
BOUNDS = os.environ.get('RESIDUAL_BOUNDS', os.path.join(HERE, 'bounds'))
C = 20
ARRAYS = [("Radial", "refinedRadialWordRows", 1200), ("Swirl", "refinedSwirlWordRows", 1200),
          ("Pressure", "refinedPressureWordRows", 1200)]
NPOL = 1201

def tree(name, lo, hi, ind):
    if hi - lo == 1:
        return f"{name}{lo}"
    mid = (lo + hi) // 2
    return (f"cond (Nat.blt k {mid})\n{ind}  ({tree(name, lo, mid, ind + '  ')})\n"
            f"{ind}  ({tree(name, mid, hi, ind + '  ')})")

def gen():
    o = ["""/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.RefinedResidualRows
meta import NavierStokes.Nonuniqueness.Profile.RefinedResidualRows

/-!
# The data rows of the refined candidate for the residual program

The radial, swirl and pressure words of the refined candidate as rows of numerators on the grid
`2 ^ -120` rounded toward zero, and the polar rows as the rounded overwrite of the radial rows,
stored in chunks of `20` rows computed from the words during elaboration (`nat_literal%`) and
read by a balanced `cond` tree on the chunk index. The literals prove nothing by themselves:
the row checks against the words and the stencil check are separate certificates.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics
"""]
    for name, rows, n in ARRAYS:
        nch = (n + C - 1) // C
        for k in range(nch):
            o.append(f"""/-- Chunk {k} of the refined {name.lower()} rows. -/
def refined{name}Chunk{k} : ℕ := nat_literal% (truncGridChunk {rows} {C} {k})
""")
        o.append(f"""/-- The chunk `k` of the refined {name.lower()} rows. -/
def refined{name}Chunk (k : ℕ) : ℕ :=
  {tree(f'refined{name}Chunk', 0, nch, '  ')}

/-- The refined {name.lower()} row `m` of truncated numerators. -/
def refined{name}Row (m : ℕ) : ℕ := slot (224 * 150) (m % {C}) (refined{name}Chunk (m / {C}))
""")
    nch = (NPOL + C - 1) // C
    for k in range(nch):
        o.append(f"""/-- Chunk {k} of the refined polar rows. -/
def refinedPolarChunk{k} : ℕ :=
  nat_literal% (polarRoundChunk 1200 (fun i ↦ truncGridRow (refinedRadialWordRows.getNat i)) {C} {k})
""")
    o.append(f"""/-- The chunk `k` of the refined polar rows. -/
def refinedPolarChunk (k : ℕ) : ℕ :=
  {tree('refinedPolarChunk', 0, nch, '  ')}

/-- The refined polar row `m`, the rounded overwrite of the radial rows. -/
def refinedPolarRow (m : ℕ) : ℕ := slot (224 * 150) (m % {C}) (refinedPolarChunk (m / {C}))

end NavierStokes.SpectralProfile
""")
    return "\n".join(o)

if __name__ == "__main__":
    open(sys.argv[1], "w").write(gen())
