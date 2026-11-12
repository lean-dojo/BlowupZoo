De Gregorio verification records — 9 October 2026

These files are copied from the local run records. manifest.json lists their
original paths and SHA-256 hashes. In native-build-plan.json the two absolute
paths of the recording machine (cwd, output) are written relative to the
checkout; every other file is a byte-for-byte copy. The two Comparator configurations are exact
Git blobs matching the fixture hashes in comparator-results.json.

native-build.log.txt is the complete ready-queue log. It includes intermediate
currentness failures before dependencies were built; its final line records
6571/6571 modules checked. native-build-request.json records status=passed,
eight workers, its start and finish times, and HEAD cfc2667ef4f43b2e95c7b7f36a7e3e23a2fda1a0.
The request duration is 4744 seconds (about 79 minutes).

analytic-replay.log.txt records acceptance of the four selected proof closures
by Comparator's built-in Lean kernel. canonical-native.log.txt records rejection
at the strict axiom policy, beginning with the generated cegaFast.ax_3 assertion.
Neither log records a full kernel-certificate-profile replay of the canonical
theorem. comparator-results.json explicitly records that full build as not_run.

The web edition's declaration excerpts use the later source snapshot
c8e689f2f09a836fca9119fd35854c1792e4747d. These historical logs are not a fresh
verification of that snapshot. No equality between the recorded working tree
and that later commit is asserted. No Lean build was run to prepare this archive.
