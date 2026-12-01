/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0145
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1256` to `1263` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1256` to `1263`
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

* `node1256` to `node1263`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1256_first`, `_second` to `node1263_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1256`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1256 : ℕ :=
  consChunk 288 0x800000000000000ba2869b98800000000000004007e10e917fffffffffffffc6f8514649 <|
  consChunk 288 0x800000000000000978f1c2337ffffffffffffff30ffaa3d67fffffffffffffee28a46f2e <|
  consChunk 288 0x7ffffffffffffffa86bef14a80000000000000051f186de47ffffffffffffff8914829bc <|
  consChunk 288 0x80000000000000029bb862d57ffffffffffffffd39a5ab3980000000000000053c40381c <|
  consChunk 288 0x7ffffffffffffffddfdb42017ffffffffffffffdf8c2b587800000000000000294711bd3 <|
  consChunk 288 0x7fffffffffffffff5ec0b6708000000000000002631acb0a7fffffffffffffffff00a6f8 <|
  consChunk 288 0x7fffffffffffffffb1da93ce80000000000000016d7431287ffffffffffffffec374be69 <|
  consChunk 288 0x7ffffffffffffffef05023757fffffffffffffffad3c7b387ffffffffffffffe7c4fc790 <|
  consChunk 288 0x800000000000000051f2b70d8000000000000000466efbcc7ffffffffffffffff5ee8825 <|
  consChunk 288 0x80000000000000003685339d80000000000000003f796e1f80000000000000004d11f37e <|
  consChunk 288 0x800000000000000004bfa6ad8000000000000000277438ab8000000000000000318f60a0 <|
  consChunk 288 0x8000000000000000119a53fa800000000000000019f4c91d8000000000000000213f9db9 <|
  consChunk 288 0x80000000000000000007b4ff80000000000000000c9d430b80000000000000000698023e <|
  consChunk 288 0x800000000000000002bb7fe5800000000000000001db2eae80000000000000000966fb3b <|
  consChunk 288 0x8000000000000000048b6cfc80000000000000000006c17780000000000000000520bd97 <|
  consChunk 288 0x8000000000000000018a09e480000000000000000141e46b800000000000000001727e02 <|
  consChunk 288 0x8000000000000006a0693b2b80000000000000000100ba048000000000000000005980bd <|
  0x80000000000000028ab25ce38000000000000cdbf3e7919d8000000000000000154806fe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1256` pass. -/
theorem node1256_first : firstCheck 1256 node1256 = true := by
  cega

/-- The fields `13` to `24` of the node `1256` pass. -/
theorem node1256_second : fieldsCheck 13 12 1256 node1256 = true := by
  cega

/-- The stored value of the node `1257`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1257 : ℕ :=
  consChunk 288 0x800000000000000b7115b4f9800000000000003ef040838d7fffffffffffffc7f13e2670 <|
  consChunk 288 0x800000000000000950a6fcd17ffffffffffffff3476b19e17fffffffffffffee75890563 <|
  consChunk 288 0x7ffffffffffffffa9dae228c800000000000000509016edc7ffffffffffffff8b0c3bd38 <|
  consChunk 288 0x800000000000000290c299007ffffffffffffffd4509e0308000000000000005263682b9 <|
  consChunk 288 0x7ffffffffffffffde89d25147ffffffffffffffe01b378f5800000000000000289c54ac1 <|
  consChunk 288 0x7fffffffffffffff61168dfd800000000000000258eebba67ffffffffffffffffebf950b <|
  consChunk 288 0x7fffffffffffffffb36eae268000000000000001679348857ffffffffffffffec8ea576c <|
  consChunk 288 0x7ffffffffffffffef4e160a37fffffffffffffffaee4df9d7ffffffffffffffe82c08a28 <|
  consChunk 288 0x8000000000000000489c9ff58000000000000000412cfd007ffffffffffffffff5e8b48c <|
  consChunk 288 0x800000000000000029d64e1a800000000000000032e4fb3380000000000000004210e0b8 <|
  consChunk 288 0x80000000000000000328584280000000000000001ba657ab800000000000000023e24bc7 <|
  consChunk 288 0x80000000000000000ad231b180000000000000001043f02880000000000000001552fcfc <|
  consChunk 288 0x80000000000000000025a0358000000000000000079a38f1800000000000000003e89c9b <|
  consChunk 288 0x800000000000000002199f38800000000000000000d2964d800000000000000005c31c1e <|
  consChunk 288 0x800000000000000002de58ab80000000000000000032baff800000000000000002b570fe <|
  consChunk 288 0x800000000000000000b6c36e80000000000000000129f8668000000000000000009e9c4a <|
  consChunk 288 0x8000000000000006834ceba58000000000000000006e60148000000000000000008a7a36 <|
  0x800000000000000290b4f1018000000000000cbe14e5f893800000000000000015167a97

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1257` pass. -/
theorem node1257_first : firstCheck 1257 node1257 = true := by
  cega

/-- The fields `13` to `24` of the node `1257` pass. -/
theorem node1257_second : fieldsCheck 13 12 1257 node1257 = true := by
  cega

/-- The stored value of the node `1258`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1258 : ℕ :=
  consChunk 288 0x800000000000000b41322b17800000000000003dde89d0887fffffffffffffc8e4e35bcd <|
  consChunk 288 0x8000000000000009299bb1197ffffffffffffff37d4a7b3f7fffffffffffffeec06a9fe0 <|
  consChunk 288 0x7ffffffffffffffab3c73e878000000000000004f37d03777ffffffffffffff8cf3701b4 <|
  consChunk 288 0x8000000000000002862f51717ffffffffffffffd4fed458e800000000000000510f44b6b <|
  consChunk 288 0x7ffffffffffffffdf0fee84b7ffffffffffffffe0a7b85f480000000000000027f8d7964 <|
  consChunk 288 0x7fffffffffffffff6338304f80000000000000024f11f1347ffffffffffffffffe679243 <|
  consChunk 288 0x7fffffffffffffffb510b427800000000000000161f3de777ffffffffffffffece47c144 <|
  consChunk 288 0x7ffffffffffffffef9532a9e7fffffffffffffffb09af4cd7ffffffffffffffe88fd9020 <|
  consChunk 288 0x8000000000000000626494a680000000000000005ba0e6827ffffffffffffffff5d10fef <|
  consChunk 288 0x8000000000000000311c832480000000000000003ee93e568000000000000000573ccde4 <|
  consChunk 288 0x800000000000000003234bbb80000000000000001c768c918000000000000000272a9165 <|
  consChunk 288 0x800000000000000009210ebe80000000000000000e80d04a8000000000000000141913f9 <|
  consChunk 288 0x800000000000000000549fdf8000000000000000062c6e8380000000000000000326c54e <|
  consChunk 288 0x8000000000000000027a2e28800000000000000000370489800000000000000004d0a383 <|
  consChunk 288 0x80000000000000000275e9c780000000000000000075d566800000000000000001a0e34b <|
  consChunk 288 0x800000000000000000380ac6800000000000000001a0e32a8000000000000000001d0198 <|
  consChunk 288 0x800000000000000666bd06d48000000000000000001790e6800000000000000000f704ed <|
  0x8000000000000002914faab38000000000000ca084a0ef7c800000000000000014e57c5b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1258` pass. -/
theorem node1258_first : firstCheck 1258 node1258 = true := by
  cega

/-- The fields `13` to `24` of the node `1258` pass. -/
theorem node1258_second : fieldsCheck 13 12 1258 node1258 = true := by
  cega

/-- The stored value of the node `1259`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1259 : ℕ :=
  consChunk 288 0x800000000000000b12543428800000000000003cd21d21f27fffffffffffffc9d3d76ce2 <|
  consChunk 288 0x80000000000000090364bb8a7ffffffffffffff3b20bc5a77fffffffffffffef09c5c831 <|
  consChunk 288 0x7ffffffffffffffac962f7ac8000000000000004de68ae197ffffffffffffff8ed00cd01 <|
  consChunk 288 0x80000000000000027bd6e8d47ffffffffffffffd5a8ed77b8000000000000004fc2bb515 <|
  consChunk 288 0x7ffffffffffffffdf92e69617ffffffffffffffe13198695800000000000000275946742 <|
  consChunk 288 0x7fffffffffffffff6547981c8000000000000002456ab1147ffffffffffffffffe0d685f <|
  consChunk 288 0x7fffffffffffffffb6ae7a9380000000000000015c76c3307ffffffffffffffed38b827c <|
  consChunk 288 0x7ffffffffffffffefdad76257fffffffffffffffb24c93457ffffffffffffffe8f1842dc <|
  consChunk 288 0x80000000000000008a91ad5c8000000000000000808627c37ffffffffffffffff5b6b875 <|
  consChunk 288 0x800000000000000046b499f4800000000000000059fbc89680000000000000007ba88070 <|
  consChunk 288 0x800000000000000004b5f46f80000000000000002979f2cf800000000000000038f7df1f <|
  consChunk 288 0x80000000000000000dfa558d80000000000000001638a05580000000000000001eaa3696 <|
  consChunk 288 0x8000000000000000006e45c58000000000000000098e345c800000000000000004f795b0 <|
  consChunk 288 0x80000000000000000391e46980000000000000000088b8588000000000000000075e25f0 <|
  consChunk 288 0x800000000000000003ac4d0f800000000000000000994d82800000000000000002c98c1e <|
  consChunk 288 0x80000000000000000076a9b18000000000000000024711258000000000000000005838d0 <|
  consChunk 288 0x80000000000000064ab69c7980000000000000000043437e800000000000000001470c70 <|
  0x80000000000000028d29d6998000000000000c833f682b67800000000000000014b50a70

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1259` pass. -/
theorem node1259_first : firstCheck 1259 node1259 = true := by
  cega

/-- The fields `13` to `24` of the node `1259` pass. -/
theorem node1259_second : fieldsCheck 13 12 1259 node1259 = true := by
  cega

/-- The stored value of the node `1260`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1260 : ℕ :=
  consChunk 288 0x800000000000000ae3f19411800000000000003bca5778507fffffffffffffcabeb263a6 <|
  consChunk 288 0x8000000000000008dd9502427ffffffffffffff3e624286c7fffffffffffffef5219b2d9 <|
  consChunk 288 0x7ffffffffffffffadedb5a578000000000000004c9a125967ffffffffffffff90a81eea1 <|
  consChunk 288 0x8000000000000002719143987ffffffffffffffd652e84a08000000000000004e78d26f9 <|
  consChunk 288 0x7ffffffffffffffe015a3f887ffffffffffffffe1b8c247f80000000000000026ba39081 <|
  consChunk 288 0x7fffffffffffffff676768c680000000000000023bdec1ce7ffffffffffffffffdc609b7 <|
  consChunk 288 0x7fffffffffffffffb835a2d4800000000000000156fc2cf97ffffffffffffffed8b4260c <|
  consChunk 288 0x7fffffffffffffff01f86f557fffffffffffffffb3e753cf7ffffffffffffffe95226c14 <|
  consChunk 288 0x8000000000000000a05a360d800000000000000091d095177ffffffffffffffff5a9012c <|
  consChunk 288 0x8000000000000000591067df80000000000000006e07d7e4800000000000000091aa0832 <|
  consChunk 288 0x800000000000000006958fa88000000000000000382310a080000000000000004ac95af4 <|
  consChunk 288 0x80000000000000001567c8e780000000000000002122cf9780000000000000002c610144 <|
  consChunk 288 0x8000000000000000005d9d1a80000000000000000effeb70800000000000000007e08085 <|
  consChunk 288 0x8000000000000000047d3d4780000000000000000184d00b80000000000000000b54e6e7 <|
  consChunk 288 0x80000000000000000583dd76800000000000000000803aa08000000000000000053d7d6f <|
  consChunk 288 0x8000000000000000013f819c800000000000000002952b288000000000000000011fa35f <|
  consChunk 288 0x80000000000000062f36cddd800000000000000000cd2c7f8000000000000000013940b1 <|
  0x800000000000000285fbf3048000000000000c663e9c2fbc8000000000000000148522c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1260` pass. -/
theorem node1260_first : firstCheck 1260 node1260 = true := by
  cega

/-- The fields `13` to `24` of the node `1260` pass. -/
theorem node1260_second : fieldsCheck 13 12 1260 node1260 = true := by
  cega

/-- The stored value of the node `1261`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1261 : ℕ :=
  consChunk 288 0x800000000000000ab59a44ba800000000000003ac6afca197fffffffffffffcba5f26f7a <|
  consChunk 288 0x8000000000000008b7d40e007ffffffffffffff419f300d07fffffffffffffef99ce85aa <|
  consChunk 288 0x7ffffffffffffffaf478f00b8000000000000004b50974b27ffffffffffffff9280909dc <|
  consChunk 288 0x8000000000000002673e2f047ffffffffffffffd6fffaf0d8000000000000004d2d7f376 <|
  consChunk 288 0x7ffffffffffffffe09a7e8047ffffffffffffffe23d283228000000000000002618eae84 <|
  consChunk 288 0x7fffffffffffffff69b387f280000000000000023258d6d07ffffffffffffffffda210ff <|
  consChunk 288 0x7fffffffffffffffb99795c28000000000000001516a6d657ffffffffffffffeddc0a8e5 <|
  consChunk 288 0x7fffffffffffffff063ad0c37fffffffffffffffb55c8cf27ffffffffffffffe9b2a857d <|
  consChunk 288 0x800000000000000091a9143a8000000000000000812879b07ffffffffffffffff5b42736 <|
  consChunk 288 0x80000000000000005907e6f080000000000000006a7707ac8000000000000000870af4fc <|
  consChunk 288 0x80000000000000000735f54b80000000000000003c5cc96480000000000000004de75f01 <|
  consChunk 288 0x80000000000000001948b1bf80000000000000002642ed0d800000000000000031eea291 <|
  consChunk 288 0x8000000000000000003037fb80000000000000001206a1f58000000000000000097cad78 <|
  consChunk 288 0x80000000000000000479e8c58000000000000000025c3cdb80000000000000000d6f4500 <|
  consChunk 288 0x8000000000000000067700e68000000000000000003f0e0d800000000000000006f8636b <|
  consChunk 288 0x800000000000000001ed918b8000000000000000024a4977800000000000000001cf7071 <|
  consChunk 288 0x8000000000000006143acd6180000000000000000143c2d5800000000000000000d84ef4 <|
  0x8000000000000002ede2ddee8000000000000c498506817280000000000000001455c36a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1261` pass. -/
theorem node1261_first : firstCheck 1261 node1261 = true := by
  cega

/-- The fields `13` to `24` of the node `1261` pass. -/
theorem node1261_second : fieldsCheck 13 12 1261 node1261 = true := by
  cega

/-- The stored value of the node `1262`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1262 : ℕ :=
  consChunk 288 0x800000000000000a870f24918000000000000039c6ce586b7fffffffffffffcc89e651d2 <|
  consChunk 288 0x800000000000000891eff0db7ffffffffffffff44daecea17fffffffffffffefe120db0e <|
  consChunk 288 0x7ffffffffffffffb0a63dfa28000000000000004a090a9c87ffffffffffffff945c295e2 <|
  consChunk 288 0x80000000000000025ccbf5217ffffffffffffffd7b1e88f88000000000000004bde7964f <|
  consChunk 288 0x7ffffffffffffffe122c05677ffffffffffffffe2bec9d2c8000000000000002573ce0d6 <|
  consChunk 288 0x7fffffffffffffff6c3b41ae800000000000000228ccdc467ffffffffffffffffdaa3ec9 <|
  consChunk 288 0x7fffffffffffffffbacca12380000000000000014bb342117ffffffffffffffee2b0ccd0 <|
  consChunk 288 0x7fffffffffffffff0a788e417fffffffffffffffb6a475a77ffffffffffffffea138ca5d <|
  consChunk 288 0x80000000000000006a02f18480000000000000005bb87a997ffffffffffffffff5debb3a <|
  consChunk 288 0x8000000000000000464f3f29800000000000000051d7d31d80000000000000006404a9a1 <|
  consChunk 288 0x8000000000000000060f39ac80000000000000003277f30280000000000000003f7e1c10 <|
  consChunk 288 0x8000000000000000165b62f48000000000000000214a5d1080000000000000002aa65fd7 <|
  consChunk 288 0x8000000000000000000b130f8000000000000000101a0548800000000000000008744d42 <|
  consChunk 288 0x8000000000000000038684b38000000000000000025dba0080000000000000000be95aee <|
  consChunk 288 0x800000000000000005b888c78000000000000000000ad3598000000000000000068b6f1b <|
  consChunk 288 0x800000000000000001f16c9c800000000000000001a15db5800000000000000001d70f28 <|
  consChunk 288 0x8000000000000005f9bfde0d800000000000000001457ec880000000000000000072483d <|
  0x8000000000000002dc8cbce28000000000000c2d2614888b80000000000000001426ea70

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1262` pass. -/
theorem node1262_first : firstCheck 1262 node1262 = true := by
  cega

/-- The fields `13` to `24` of the node `1262` pass. -/
theorem node1262_second : fieldsCheck 13 12 1262 node1262 = true := by
  cega

/-- The stored value of the node `1263`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1263 : ℕ :=
  consChunk 288 0x800000000000000a584dde7e8000000000000038ca9942457fffffffffffffcd6aa22532 <|
  consChunk 288 0x80000000000000086be6afd87ffffffffffffff4815b294c7ffffffffffffff02816da1c <|
  consChunk 288 0x7ffffffffffffffb209c306d80000000000000048c34e1c57ffffffffffffff963b0672d <|
  consChunk 288 0x8000000000000002523abf877ffffffffffffffd868a8e0b8000000000000004a8babc55 <|
  consChunk 288 0x7ffffffffffffffe1ae655d07ffffffffffffffe33db716780000000000000024cad8d8a <|
  consChunk 288 0x7fffffffffffffff6efe34ec80000000000000021f3a3a737ffffffffffffffffdddb287 <|
  consChunk 288 0x7fffffffffffffffbbd58f49800000000000000145d6a0ce7ffffffffffffffee7853f31 <|
  consChunk 288 0x7fffffffffffffff0eb21bd37fffffffffffffffb7bfc35a7ffffffffffffffea74da9da <|
  consChunk 288 0x8000000000000000494795b980000000000000003f96cdf77ffffffffffffffff6284b3e <|
  consChunk 288 0x80000000000000002fd3394c800000000000000037e6ffb9800000000000000044b4d15e <|
  consChunk 288 0x8000000000000000040e8a088000000000000000224309a180000000000000002b05527e <|
  consChunk 288 0x80000000000000000eed553a800000000000000016296cf380000000000000001c5c9e2e <|
  consChunk 288 0x8000000000000000000c683d80000000000000000abbf54880000000000000000598758f <|
  consChunk 288 0x800000000000000002655130800000000000000001873b1b800000000000000007f5d992 <|
  consChunk 288 0x800000000000000003dd374e8000000000000000000deaf18000000000000000044b1156 <|
  consChunk 288 0x80000000000000000146e56280000000000000000121df218000000000000000012fbca5 <|
  consChunk 288 0x8000000000000005dfc3531e800000000000000000d0c01e8000000000000000005926a5 <|
  0x80000000000000027ac0076c8000000000000c1130244dfd800000000000000013f895fe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1263` pass. -/
theorem node1263_first : firstCheck 1263 node1263 = true := by
  cega

/-- The fields `13` to `24` of the node `1263` pass. -/
theorem node1263_second : fieldsCheck 13 12 1263 node1263 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
