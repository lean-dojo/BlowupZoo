#!/usr/bin/env python3
"""Write the Lean scripts that compute the row sums and norm numerators of the refined candidate
with the residual program's compiled code (one script per range of rows, run with `lake env lean`
against built modules). Each writes lines `j value` (rows<p>.txt) or `t numerator delta`
(norms.txt) to the bounds directory; refined_program.py rounds them up into
Profile/RefinedResidualProgram.lean, and the kernel rechecks every bound.
Usage: refined_bounds.py OUT_DIR [PARTS]
"""
import os, sys
HEAD = """import NavierStokes.Nonuniqueness.Profile.RefinedResidualData
import NavierStokes.Nonuniqueness.Profile.ResidualChain

open NavierStokes.SpectralProfile CAS.Numerics

set_option linter.style.longLine false
set_option linter.hashCommand false
"""
ROWS = """
def rowSumFast (j : ℕ) : ℕ :=
  let F := residualFactorRow 2406 1200 trigTableLiteral2406 refinedRadialRow refinedPolarRow refinedSwirlRow refinedPressureRow j
  let a := Array.ofFn (n := 26) fun t ↦ F t
  residualRowSum 613 thetaWeight (residualNodeVars 352 (betaWord 2406 trigTableLiteral2406 1 1 j)
    (betaWord 2406 trigTableLiteral2406 0 1 j) (thetaNodeSin 1) (thetaNodeCos 1)
    (fun t ↦ if h : t < a.size then a[t] else F t))

#eval show IO Unit from do
  let out := "{out}"
  IO.FS.writeFile out ""
  for j in [{a}:{b}] do
    let v := rowSumFast j
    IO.FS.withFile out .append fun h ↦ h.putStrLn s!"{{j}} {{v}}"
"""
NORMS = """
#eval show IO Unit from do
  let out := "{out}"
  IO.FS.writeFile out ""
  for t in [0:26] do
    let v := residualNormNumerator 1200 refinedRadialRow refinedPolarRow refinedSwirlRow refinedPressureRow t
    let d := residualNormDelta 1200 t
    IO.FS.withFile out .append fun h ↦ h.putStrLn s!"{{t}} {{v}} {{d}}"
"""
if __name__ == "__main__":
    out = os.path.abspath(sys.argv[1]); parts = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    os.makedirs(out, exist_ok=True)
    step = -(-2407 // parts)
    for p in range(parts):
        a, b = p * step, min((p + 1) * step, 2407)
        open(f"{out}/B{p}.lean", "w").write(HEAD + ROWS.format(out=f"{out}/rows{p}.txt", a=a, b=b))
    open(f"{out}/N.lean", "w").write(HEAD.replace("ResidualChain", "ResidualFactorNormSums") +
                                     NORMS.format(out=f"{out}/norms.txt"))
