/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0229
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1928` to `1935` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1928` to `1935`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node1928` to `node1935`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1928_first`, `_second` to `node1935_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `1928`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1928 : ℕ :=
  consChunk 288 0x80000000000000000000e4a78000000000000000000180ff7ffffffffffffffffffe9ff5 <|
  consChunk 288 0x80000000000000000000baec7fffffffffffffffffff32c57fffffffffffffffffff1b3a <|
  consChunk 288 0x7fffffffffffffffffff6fee800000000000000000003def7fffffffffffffffffff5986 <|
  consChunk 288 0x8000000000000000000042347fffffffffffffffffff9842800000000000000000008342 <|
  consChunk 288 0x7fffffffffffffffffffb43a7ffffffffffffffffffffd91800000000000000000005948 <|
  consChunk 288 0x7fffffffffffffffffffca36800000000000000000002c2e7fffffffffffffffffffe086 <|
  consChunk 288 0x800000000000000000001ad68000000000000000000034b87fffffffffffffffffffff18 <|
  consChunk 288 0x7ffffffffffffffffffff0d0800000000000000000001c167fffffffffffffffffffe2fa <|
  consChunk 288 0x80000000000000009beba9ba80000000000000008d3029d87fffffffffffffffffffe995 <|
  consChunk 288 0x800000000000000058d169c980000000000000006d0a959680000000000000008f5ebd1a <|
  consChunk 288 0x800000000000000006c6ce678000000000000000385786be80000000000000004b1dc32e <|
  consChunk 288 0x8000000000000000160973fa800000000000000022b2cb5a80000000000000002e2f2d2f <|
  consChunk 288 0x8000000000000000005049ce80000000000000000fb7866a800000000000000008644022 <|
  consChunk 288 0x8000000000000000047adddf800000000000000001c506b880000000000000000badbdea <|
  consChunk 288 0x8000000000000000059775f78000000000000000006ce1a1800000000000000005bb26dc <|
  consChunk 288 0x8000000000000000016859758000000000000000027c801f80000000000000000151c61c <|
  consChunk 288 0x800000000000000000001370800000000000000000eacb11800000000000000001173589 <|
  0x8000000000000202e864c8838000000000000002c54b0dce8000000000000000d4f7e5f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1928` pass. -/
theorem node1928_first : firstCheck 1928 node1928 = true := by
  cega

/-- The fields `13` to `24` of the node `1928` pass. -/
theorem node1928_second : fieldsCheck 13 12 1928 node1928 = true := by
  cega

/-- The stored value of the node `1929`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1929 : ℕ :=
  consChunk 288 0x80000000000000000000cd22800000000000000000015de97ffffffffffffffffffec069 <|
  consChunk 288 0x80000000000000000000a8117fffffffffffffffffff47487fffffffffffffffffff31f8 <|
  consChunk 288 0x7fffffffffffffffffff7ef28000000000000000000037b57fffffffffffffffffff6a29 <|
  consChunk 288 0x800000000000000000003b5f7fffffffffffffffffffa2df8000000000000000000075d9 <|
  consChunk 288 0x7fffffffffffffffffffbbfb7ffffffffffffffffffffdad80000000000000000000502f <|
  consChunk 288 0x7fffffffffffffffffffcfd68000000000000000000027b27fffffffffffffffffffe3e1 <|
  consChunk 288 0x8000000000000000000017f4800000000000000000002f627fffffffffffffffffffff18 <|
  consChunk 288 0x7ffffffffffffffffffff2548000000000000000000019257fffffffffffffffffffe5f4 <|
  consChunk 288 0x800000000000000083d8e06b8000000000000000768431587fffffffffffffffffffebfb <|
  consChunk 288 0x80000000000000004c60b25d80000000000000005d307cf58000000000000000799f28aa <|
  consChunk 288 0x800000000000000005eddd5180000000000000003121f854800000000000000041114341 <|
  consChunk 288 0x8000000000000000138d4c7780000000000000001ea900b78000000000000000289a6d1d <|
  consChunk 288 0x8000000000000000003dba7380000000000000000dffa4ba80000000000000000779f6cc <|
  consChunk 288 0x800000000000000003da5e03800000000000000001a7ee6580000000000000000a5e592c <|
  consChunk 288 0x800000000000000004f472dc8000000000000000005329a780000000000000000534843d <|
  consChunk 288 0x80000000000000000151453b80000000000000000217f9c08000000000000000013e994a <|
  consChunk 288 0x8000000000000000000011ff800000000000000000dc7f95800000000000000000e058cf <|
  0x8000000000000205e961d7178000000000000002c4d2f0608000000000000000cd641276

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1929` pass. -/
theorem node1929_first : firstCheck 1929 node1929 = true := by
  cega

/-- The fields `13` to `24` of the node `1929` pass. -/
theorem node1929_second : fieldsCheck 13 12 1929 node1929 = true := by
  cega

/-- The stored value of the node `1930`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1930 : ℕ :=
  consChunk 288 0x8000000000000000000092d48000000000000000000118097fffffffffffffffffff015d <|
  consChunk 288 0x8000000000000000000079ae7fffffffffffffffffff78d37fffffffffffffffffff67f7 <|
  consChunk 288 0x7fffffffffffffffffffa4e98000000000000000000028de7fffffffffffffffffff9339 <|
  consChunk 288 0x800000000000000000002a4b7fffffffffffffffffffbdd780000000000000000000542c <|
  consChunk 288 0x7fffffffffffffffffffcfac7ffffffffffffffffffffd38800000000000000000003913 <|
  consChunk 288 0x7fffffffffffffffffffde82800000000000000000001cad7fffffffffffffffffffecb7 <|
  consChunk 288 0x80000000000000000000103b8000000000000000000021df7ffffffffffffffffffffea2 <|
  consChunk 288 0x7ffffffffffffffffffff5f48000000000000000000011557fffffffffffffffffffed57 <|
  consChunk 288 0x8000000000000000411654c980000000000000003b45590c7ffffffffffffffffffff25e <|
  consChunk 288 0x800000000000000026ce565080000000000000002ec91ca780000000000000003c597bce <|
  consChunk 288 0x800000000000000003141f40800000000000000019a0480a800000000000000021710d59 <|
  consChunk 288 0x80000000000000000a6d447580000000000000001030f2d58000000000000000153bb62d <|
  consChunk 288 0x80000000000000000019aec7800000000000000007807149800000000000000003fe650d <|
  consChunk 288 0x800000000000000001f490cb800000000000000000f16f0580000000000000000587c635 <|
  consChunk 288 0x800000000000000002a5b0f68000000000000000002211ab800000000000000002daf736 <|
  consChunk 288 0x800000000000000000c1d9aa80000000000000000106dafd800000000000000000b710e5 <|
  consChunk 288 0x8000000000000000000010a58000000000000000007dcb7380000000000000000065e3b1 <|
  0x80000000000001cf1ec18c7680000000000000025796699e8000000000000000e9ea71bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1930` pass. -/
theorem node1930_first : firstCheck 1930 node1930 = true := by
  cega

/-- The fields `13` to `24` of the node `1930` pass. -/
theorem node1930_second : fieldsCheck 13 12 1930 node1930 = true := by
  cega

/-- The stored value of the node `1931`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1931 : ℕ :=
  consChunk 288 0x80000000000000000000444080000000000000000000be187fffffffffffffffffff5503 <|
  consChunk 288 0x800000000000000000003b3c7fffffffffffffffffffbb4a7fffffffffffffffffffb02b <|
  consChunk 288 0x7fffffffffffffffffffd8468000000000000000000015017fffffffffffffffffffca8c <|
  consChunk 288 0x80000000000000000000133f7fffffffffffffffffffe25b8000000000000000000026a9 <|
  consChunk 288 0x7fffffffffffffffffffea567ffffffffffffffffffffc6b8000000000000000000019c7 <|
  consChunk 288 0x7ffffffffffffffffffff277800000000000000000000dda7ffffffffffffffffffff8c1 <|
  consChunk 288 0x8000000000000000000005ad800000000000000000000f947ffffffffffffffffffffde5 <|
  consChunk 288 0x7ffffffffffffffffffffacf8000000000000000000006aa7ffffffffffffffffffff74e <|
  consChunk 288 0x80000000000000000a559bb780000000000000000c0da58c7ffffffffffffffffffffb17 <|
  consChunk 288 0x800000000000000006c5c7bd800000000000000007cd4db3800000000000000009ba4e8d <|
  consChunk 288 0x800000000000000000916eb8800000000000000004eef09280000000000000000609bb0b <|
  consChunk 288 0x8000000000000000021697da8000000000000000031b110f800000000000000003f1cc0d <|
  consChunk 288 0x80000000000000000001bf2d80000000000000000183bef9800000000000000000c9c0e3 <|
  consChunk 288 0x800000000000000000568b098000000000000000003674098000000000000000011a8da7 <|
  consChunk 288 0x8000000000000000008ae5ae80000000000000000001e58880000000000000000099262e <|
  consChunk 288 0x8000000000000000002e441980000000000000000028d7ef80000000000000000029d52a <|
  consChunk 288 0x800000000000000000000f608000000000000000001c55ab8000000000000000000bfc68 <|
  0x80000000000001800b73bd9e8000000000000001c2cff77280000000000000012b95f944

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1931` pass. -/
theorem node1931_first : firstCheck 1931 node1931 = true := by
  cega

/-- The fields `13` to `24` of the node `1931` pass. -/
theorem node1931_second : fieldsCheck 13 12 1931 node1931 = true := by
  cega

/-- The stored value of the node `1932`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1932 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffff3278000000000000000000062247fffffffffffffffffffaa77 <|
  consChunk 288 0x7ffffffffffffffffffffaca7fffffffffffffffffffffd67ffffffffffffffffffffa98 <|
  consChunk 288 0x800000000000000000000d538000000000000000000000868000000000000000000003aa <|
  consChunk 288 0x7ffffffffffffffffffffb778000000000000000000008187ffffffffffffffffffff7a5 <|
  consChunk 288 0x8000000000000000000005e47ffffffffffffffffffffb8c7ffffffffffffffffffff96d <|
  consChunk 288 0x80000000000000000000071c7ffffffffffffffffffffe8e800000000000000000000532 <|
  consChunk 288 0x7ffffffffffffffffffffac17ffffffffffffffffffffcad7ffffffffffffffffffffd1c <|
  consChunk 288 0x7fffffffffffffffffffffd17ffffffffffffffffffffba0800000000000000000000197 <|
  consChunk 288 0x80000000000000000c4d058f80000000000000000f6da85280000000000000000000041f <|
  consChunk 288 0x8000000000000000065605f580000000000000000809591280000000000000000b1391d8 <|
  consChunk 288 0x80000000000000000074ea6a800000000000000003d19e9c80000000000000000522fb83 <|
  consChunk 288 0x8000000000000000014dd4cd8000000000000000020f4794800000000000000002ddb8b8 <|
  consChunk 288 0x8000000000000000000989bc800000000000000000e5e73680000000000000000078aacd <|
  consChunk 288 0x800000000000000000519c0a8000000000000000000f6ea6800000000000000000aeeeec <|
  consChunk 288 0x800000000000000000584be68000000000000000000cfcd88000000000000000004577be <|
  consChunk 288 0x8000000000000000000e0de38000000000000000003330b18000000000000000000a24f3 <|
  consChunk 288 0x800000000000000000000e3180000000000000000007f0c48000000000000000001bd3e7 <|
  0x8000000000000182e463eeb58000000000000001d18a4f9b8000000000000001173ca220

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1932` pass. -/
theorem node1932_first : firstCheck 1932 node1932 = true := by
  cega

/-- The fields `13` to `24` of the node `1932` pass. -/
theorem node1932_second : fieldsCheck 13 12 1932 node1932 = true := by
  cega

/-- The stored value of the node `1933`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1933 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffb07e80000000000000000000156f7ffffffffffffffffffff19a <|
  consChunk 288 0x7fffffffffffffffffffc5c580000000000000000000384a8000000000000000000037f7 <|
  consChunk 288 0x8000000000000000000038e07fffffffffffffffffffefa38000000000000000000032aa <|
  consChunk 288 0x7fffffffffffffffffffe7f08000000000000000000027157fffffffffffffffffffd100 <|
  consChunk 288 0x800000000000000000001c857ffffffffffffffffffffadf7fffffffffffffffffffded8 <|
  consChunk 288 0x80000000000000000000180a7ffffffffffffffffffff1f8800000000000000000000f61 <|
  consChunk 288 0x7ffffffffffffffffffff1d27fffffffffffffffffffed237ffffffffffffffffffffc7d <|
  consChunk 288 0x8000000000000000000003f17ffffffffffffffffffff296800000000000000000000a0e <|
  consChunk 288 0x80000000000000004503de6a800000000000000042491676800000000000000000000b86 <|
  consChunk 288 0x80000000000000002593218480000000000000002f04cc7880000000000000003ef235bc <|
  consChunk 288 0x800000000000000002d3b97a800000000000000016f7be8a80000000000000001f3b0fa9 <|
  consChunk 288 0x800000000000000008a2fb4780000000000000000dcf5ef3800000000000000012c9044a <|
  consChunk 288 0x8000000000000000002a93be80000000000000000619eca680000000000000000347a73e <|
  consChunk 288 0x800000000000000001e6957c8000000000000000009b418280000000000000000492991a <|
  consChunk 288 0x800000000000000002315f5b8000000000000000003a175f80000000000000000220408c <|
  consChunk 288 0x8000000000000000007a33da8000000000000000011bea91800000000000000000714104 <|
  consChunk 288 0x800000000000000000000d168000000000000000005106bd800000000000000000879d75 <|
  0x80000000000001b3014f8cbd8000000000000001e7bd7b218000000000000001006bdee7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1933` pass. -/
theorem node1933_first : firstCheck 1933 node1933 = true := by
  cega

/-- The fields `13` to `24` of the node `1933` pass. -/
theorem node1933_second : fieldsCheck 13 12 1933 node1933 = true := by
  cega

/-- The stored value of the node `1934`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1934 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff88e47fffffffffffffffffffe4d6800000000000000000001e6e <|
  consChunk 288 0x7fffffffffffffffffffa62d800000000000000000005a16800000000000000000005ce5 <|
  consChunk 288 0x80000000000000000000529b7fffffffffffffffffffe57d800000000000000000004ead <|
  consChunk 288 0x7fffffffffffffffffffdc648000000000000000000039677fffffffffffffffffffba15 <|
  consChunk 288 0x8000000000000000000029e77ffffffffffffffffffffa977fffffffffffffffffffcf1d <|
  consChunk 288 0x8000000000000000000021fb7fffffffffffffffffffea79800000000000000000001552 <|
  consChunk 288 0x7fffffffffffffffffffec9f7fffffffffffffffffffe3f07ffffffffffffffffffffc34 <|
  consChunk 288 0x80000000000000000000066c7fffffffffffffffffffed4f800000000000000000000f16 <|
  consChunk 288 0x8000000000000000858bbcbb80000000000000007a8a23fb800000000000000000000fd8 <|
  consChunk 288 0x80000000000000004a998d2a80000000000000005c79d98e80000000000000007a686288 <|
  consChunk 288 0x800000000000000005b87edc80000000000000002e7bfdb180000000000000003eb07ecc <|
  consChunk 288 0x80000000000000001200ede680000000000000001c9f53338000000000000000268805de <|
  consChunk 288 0x80000000000000000049a2e980000000000000000ccf0b45800000000000000006e33205 <|
  consChunk 288 0x800000000000000003c609778000000000000000016641378000000000000000098bd08a <|
  consChunk 288 0x8000000000000000048d550380000000000000000064011d800000000000000004a0371f <|
  consChunk 288 0x80000000000000000119093e80000000000000000222701d80000000000000000109f013 <|
  consChunk 288 0x800000000000000000000c0e800000000000000000bb3f64800000000000000000f619c1 <|
  0x80000000000001e5dc3c8a448000000000000001fdbcda9b8000000000000000ebf0e224

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1934` pass. -/
theorem node1934_first : firstCheck 1934 node1934 = true := by
  cega

/-- The fields `13` to `24` of the node `1934` pass. -/
theorem node1934_second : fieldsCheck 13 12 1934 node1934 = true := by
  cega

/-- The stored value of the node `1935`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1935 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff824c7fffffffffffffffffffd668800000000000000000002b55 <|
  consChunk 288 0x7fffffffffffffffffffa0b8800000000000000000006043800000000000000000006406 <|
  consChunk 288 0x80000000000000000000569a7fffffffffffffffffffe38d800000000000000000005385 <|
  consChunk 288 0x7fffffffffffffffffffda8f800000000000000000003c427fffffffffffffffffffb659 <|
  consChunk 288 0x800000000000000000002bff7ffffffffffffffffffffaca7fffffffffffffffffffcca0 <|
  consChunk 288 0x8000000000000000000023647fffffffffffffffffffe92f800000000000000000001618 <|
  consChunk 288 0x7fffffffffffffffffffebfb7fffffffffffffffffffe2787ffffffffffffffffffffc51 <|
  consChunk 288 0x8000000000000000000006e57fffffffffffffffffffec9e800000000000000000000ff0 <|
  consChunk 288 0x800000000000000098afd52a800000000000000089dd3cd180000000000000000000106a <|
  consChunk 288 0x800000000000000056e8181680000000000000006af0e13580000000000000008c713cc1 <|
  consChunk 288 0x800000000000000006c090818000000000000000370223fe8000000000000000499986ed <|
  consChunk 288 0x800000000000000015b240698000000000000000224cc76680000000000000002dd5c629 <|
  consChunk 288 0x8000000000000000004d261f80000000000000000f80477a80000000000000000852f18b <|
  consChunk 288 0x80000000000000000464e3b3800000000000000001c99fe180000000000000000b82ba2c <|
  consChunk 288 0x8000000000000000057b485b800000000000000000683265800000000000000005b6e7f9 <|
  consChunk 288 0x800000000000000001683d618000000000000000026e4ffd80000000000000000156c9db <|
  consChunk 288 0x800000000000000000000b18800000000000000000ef41e58000000000000000010c2586 <|
  0x8000000000000206385de11080000000000000020caf57968000000000000000dc50a8ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1935` pass. -/
theorem node1935_first : firstCheck 1935 node1935 = true := by
  cega

/-- The fields `13` to `24` of the node `1935` pass. -/
theorem node1935_second : fieldsCheck 13 12 1935 node1935 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
