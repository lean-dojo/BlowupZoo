/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0189
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1608` to `1615` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1608` to `1615`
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

* `node1608` to `node1615`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1608_first`, `_second` to `node1615_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1608`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1608 : ℕ :=
  consChunk 288 0x80000000000000000c74221a800000000000000042870ca97fffffffffffffffc4b99b99 <|
  consChunk 288 0x80000000000000000a24f8857ffffffffffffffff242e1fe7fffffffffffffffed2ebf04 <|
  consChunk 288 0x7ffffffffffffffffa0e7b928000000000000000056466497ffffffffffffffff7fde617 <|
  consChunk 288 0x800000000000000002d3c78a7ffffffffffffffffce9c62f800000000000000005abdd57 <|
  consChunk 288 0x7ffffffffffffffffda4f05d7ffffffffffffffffdea7166800000000000000002da55d5 <|
  consChunk 288 0x7fffffffffffffffff3aa88b8000000000000000028ca4407fffffffffffffffffec2e83 <|
  consChunk 288 0x7fffffffffffffffffbff04580000000000000000196395e7ffffffffffffffffebb1e7d <|
  consChunk 288 0x7ffffffffffffffffee0971e7fffffffffffffffffbc18147ffffffffffffffffe617310 <|
  consChunk 288 0x80000000000000009dc08a6080000000000000008ede8c597fffffffffffffffffe85a4d <|
  consChunk 288 0x80000000000000005ab686b980000000000000006ebee92180000000000000009147bcc5 <|
  consChunk 288 0x800000000000000006e2f43280000000000000003a3850c780000000000000004ceba9d2 <|
  consChunk 288 0x800000000000000016cb8bf28000000000000000239a8b1d80000000000000002f1d08e8 <|
  consChunk 288 0x8000000000000000004fb9a68000000000000000104113788000000000000000089f555a <|
  consChunk 288 0x80000000000000000490b898800000000000000001d7626180000000000000000c1111bd <|
  consChunk 288 0x800000000000000005cfe2bb8000000000000000006bc9ee800000000000000005ed3513 <|
  consChunk 288 0x8000000000000000017cf9a18000000000000000028414a88000000000000000015fcfc6 <|
  consChunk 288 0x800000000000000006d691d6800000000000000000f32962800000000000000001187382 <|
  0x8000000000000221246a6a9b80000000000000c9e1b26d878000000000000001a6181164

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1608` pass. -/
theorem node1608_first : firstCheck 1608 node1608 = true := by
  cega

/-- The fields `13` to `24` of the node `1608` pass. -/
theorem node1608_second : fieldsCheck 13 12 1608 node1608 = true := by
  cega

/-- The stored value of the node `1609`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1609 : ℕ :=
  consChunk 288 0x80000000000000000c424d098000000000000000416979417fffffffffffffffc5b81c37 <|
  consChunk 288 0x800000000000000009fc533c7ffffffffffffffff27b03f77fffffffffffffffed7cb12f <|
  consChunk 288 0x7ffffffffffffffffa257b2e8000000000000000054e02bb7ffffffffffffffff81d9943 <|
  consChunk 288 0x800000000000000002c8b9427ffffffffffffffffcf51d4480000000000000000595c7c8 <|
  consChunk 288 0x7ffffffffffffffffdada87f7ffffffffffffffffdf39abf800000000000000002cfbdde <|
  consChunk 288 0x7fffffffffffffffff3cdb4c800000000000000002825e147fffffffffffffffffebdac2 <|
  consChunk 288 0x7fffffffffffffffffc19f388000000000000000019063a37ffffffffffffffffec0b473 <|
  consChunk 288 0x7ffffffffffffffffee531fa7fffffffffffffffffbddf247ffffffffffffffffe67ef52 <|
  consChunk 288 0x80000000000000007c584dc580000000000000006f4e66357fffffffffffffffffe83fa3 <|
  consChunk 288 0x80000000000000004b7acfd080000000000000005a514b2080000000000000007407109d <|
  consChunk 288 0x800000000000000005fe15ae80000000000000003277ed418000000000000000414ffb46 <|
  consChunk 288 0x800000000000000014ac8eba80000000000000001fe41e15800000000000000029847b48 <|
  consChunk 288 0x8000000000000000002e39a280000000000000000ee4b018800000000000000007e32e6a <|
  consChunk 288 0x800000000000000003cb7270800000000000000001e78bac80000000000000000af583ee <|
  consChunk 288 0x80000000000000000542be4b8000000000000000003cc931800000000000000005b34656 <|
  consChunk 288 0x8000000000000000018b7b5c800000000000000001f7183980000000000000000172aac8 <|
  consChunk 288 0x800000000000000006b8b774800000000000000000fd98d0800000000000000000bdbfe5 <|
  0x800000000000022568fa08d680000000000000c80c840b568000000000000001a652110e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1609` pass. -/
theorem node1609_first : firstCheck 1609 node1609 = true := by
  cega

/-- The fields `13` to `24` of the node `1609` pass. -/
theorem node1609_second : fieldsCheck 13 12 1609 node1609 = true := by
  cega

/-- The stored value of the node `1610`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1610 : ℕ :=
  consChunk 288 0x80000000000000000bf906df8000000000000000403796ce7fffffffffffffffc6c9bc5b <|
  consChunk 288 0x800000000000000009c120007ffffffffffffffff2c68a327fffffffffffffffeddf448d <|
  consChunk 288 0x7ffffffffffffffffa4c19e580000000000000000531f23d7ffffffffffffffff84dd45e <|
  consChunk 288 0x800000000000000002b6b6027ffffffffffffffffd0baa4a80000000000000000571eea1 <|
  consChunk 288 0x7ffffffffffffffffdbe8d3d7ffffffffffffffffdfc3dcc800000000000000002bb911d <|
  consChunk 288 0x7fffffffffffffffff454dfc80000000000000000273b2c37fffffffffffffffffef570b <|
  consChunk 288 0x7fffffffffffffffffbfea9c80000000000000000184f4857ffffffffffffffffec5e298 <|
  consChunk 288 0x7ffffffffffffffffeeb31097fffffffffffffffffbc3c617ffffffffffffffffe71655a <|
  consChunk 288 0x80000000000000003d0d073f800000000000000035ebc5f87fffffffffffffffffeaec66 <|
  consChunk 288 0x8000000000000000280dee3980000000000000002e7ea44480000000000000003a084133 <|
  consChunk 288 0x80000000000000000351bc9980000000000000001c6817688000000000000000238f95e0 <|
  consChunk 288 0x80000000000000000c27069b8000000000000000125d62cc8000000000000000175c41c7 <|
  consChunk 288 0x8000000000000000000b8a55800000000000000008d6be86800000000000000004a30df4 <|
  consChunk 288 0x8000000000000000020134798000000000000000014008ca80000000000000000671515e <|
  consChunk 288 0x8000000000000000031b6e628000000000000000000d62e980000000000000000385e5dc <|
  consChunk 288 0x8000000000000000010887a6800000000000000000f3f145800000000000000000f6ad40 <|
  consChunk 288 0x8000000000000000069b530b800000000000000000a6bb6780000000000000000048642d <|
  0x80000000000001f4af552eb480000000000000c650a3e0168000000000000001a65db80a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1610` pass. -/
theorem node1610_first : firstCheck 1610 node1610 = true := by
  cega

/-- The fields `13` to `24` of the node `1610` pass. -/
theorem node1610_second : fieldsCheck 13 12 1610 node1610 = true := by
  cega

/-- The stored value of the node `1611`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1611 : ℕ :=
  consChunk 288 0x80000000000000000b9d626d80000000000000003ef679287fffffffffffffffc7e9b091 <|
  consChunk 288 0x8000000000000000097763227ffffffffffffffff32137b27fffffffffffffffee51ed85 <|
  consChunk 288 0x7ffffffffffffffffa7efb9e8000000000000000051175777ffffffffffffffff88b0709 <|
  consChunk 288 0x8000000000000000029f3f827ffffffffffffffffd2b083880000000000000000543463d <|
  consChunk 288 0x7ffffffffffffffffdd5dfb07ffffffffffffffffe0470668000000000000000029fda4b <|
  consChunk 288 0x7fffffffffffffffff52adbe8000000000000000026196a77ffffffffffffffffff5d39f <|
  consChunk 288 0x7fffffffffffffffffbb89d0800000000000000001751d307ffffffffffffffffecabb54 <|
  consChunk 288 0x7ffffffffffffffffef2471c7fffffffffffffffffb7e77d7ffffffffffffffffe7d309b <|
  consChunk 288 0x80000000000000001385f5d9800000000000000011896b2c7fffffffffffffffffefca7b <|
  consChunk 288 0x80000000000000000d44040180000000000000000f03e32f8000000000000000129cb935 <|
  consChunk 288 0x8000000000000000010ef947800000000000000009ee8e6b80000000000000000bdec718 <|
  consChunk 288 0x800000000000000004284aca8000000000000000060cdb218000000000000000077c2ffa <|
  consChunk 288 0x80000000000000000004159a80000000000000000303a49280000000000000000185c281 <|
  consChunk 288 0x800000000000000000a7636980000000000000000069e4db80000000000000000230c97a <|
  consChunk 288 0x800000000000000001191fdf8000000000000000000454e88000000000000000012bbc6d <|
  consChunk 288 0x8000000000000000005eaa7a8000000000000000004e0d14800000000000000000516d0f <|
  consChunk 288 0x8000000000000000067e62f380000000000000000035e9f180000000000000000017d34d <|
  0x80000000000001f512479b4d80000000000000c4b10d2d8f8000000000000001a63355e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1611` pass. -/
theorem node1611_first : firstCheck 1611 node1611 = true := by
  cega

/-- The fields `13` to `24` of the node `1611` pass. -/
theorem node1611_second : fieldsCheck 13 12 1611 node1611 = true := by
  cega

/-- The stored value of the node `1612`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1612 : ℕ :=
  consChunk 288 0x80000000000000000b38833280000000000000003daf5e057fffffffffffffffc90f4efd <|
  consChunk 288 0x8000000000000000092659937ffffffffffffffff38368817fffffffffffffffeecc748d <|
  consChunk 288 0x7ffffffffffffffffab81635800000000000000004eed0557ffffffffffffffff8cec522 <|
  consChunk 288 0x8000000000000000028509067ffffffffffffffffd4ee9118000000000000000050f215f <|
  consChunk 288 0x7ffffffffffffffffdf07c067ffffffffffffffffe0c58aa800000000000000002804718 <|
  consChunk 288 0x7fffffffffffffffff6299ee8000000000000000024dc1cd7ffffffffffffffffffdddde <|
  consChunk 288 0x7fffffffffffffffffb5c41980000000000000000163036c7ffffffffffffffffecf5e88 <|
  consChunk 288 0x7ffffffffffffffffef9e7d47fffffffffffffffffb229457ffffffffffffffffe8a283b <|
  consChunk 288 0x80000000000000002184a28c80000000000000001fb461427ffffffffffffffffff5cc9d <|
  consChunk 288 0x800000000000000010d31b3e80000000000000001575e36e80000000000000001dceac65 <|
  consChunk 288 0x800000000000000001104051800000000000000009f88d7f80000000000000000d71d463 <|
  consChunk 288 0x8000000000000000032cd63b800000000000000004f827fc800000000000000006db351a <|
  consChunk 288 0x8000000000000000001de2d580000000000000000225f9f88000000000000000011502ff <|
  consChunk 288 0x800000000000000000d6ce31800000000000000000145ed2800000000000000001a79652 <|
  consChunk 288 0x800000000000000000dbeedf80000000000000000028dab48000000000000000008fda20 <|
  consChunk 288 0x80000000000000000018317c8000000000000000008c28bd8000000000000000000a545b <|
  consChunk 288 0x80000000000000000661e58580000000000000000007d15e80000000000000000052efdc <|
  0x80000000000001f63ef3c6a380000000000000c310fd8ae78000000000000001a60fec4d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1612` pass. -/
theorem node1612_first : firstCheck 1612 node1612 = true := by
  cega

/-- The fields `13` to `24` of the node `1612` pass. -/
theorem node1612_second : fieldsCheck 13 12 1612 node1612 = true := by
  cega

/-- The stored value of the node `1613`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1613 : ℕ :=
  consChunk 288 0x80000000000000000ad5906280000000000000003c6d97067fffffffffffffffca30039d <|
  consChunk 288 0x800000000000000008d6d9187ffffffffffffffff3e3c8c77fffffffffffffffef44ceb2 <|
  consChunk 288 0x7ffffffffffffffffaf00c3d800000000000000004ccc7c27ffffffffffffffff91137ae <|
  consChunk 288 0x8000000000000000026b5c597ffffffffffffffffd720d07800000000000000004dbff7e <|
  consChunk 288 0x7ffffffffffffffffe0a8dc37ffffffffffffffffe14248a8000000000000000026154f9 <|
  consChunk 288 0x7fffffffffffffffff722c948000000000000000023a4d3180000000000000000005b34f <|
  consChunk 288 0x7fffffffffffffffffb027518000000000000000015146507ffffffffffffffffed3f27b <|
  consChunk 288 0x7fffffffffffffffff01672d7fffffffffffffffffac91ff7ffffffffffffffffe96e1aa <|
  consChunk 288 0x80000000000000005b2fc4fe8000000000000000547441fa7ffffffffffffffffffbaab7 <|
  consChunk 288 0x80000000000000002f834cec80000000000000003c415d3880000000000000005214434e <|
  consChunk 288 0x80000000000000000352e6ce80000000000000001c3dd4d2800000000000000026bb03b8 <|
  consChunk 288 0x800000000000000009ed1fc480000000000000000fe82562800000000000000015e63c0c <|
  consChunk 288 0x80000000000000000043abab800000000000000006e47905800000000000000003a76899 <|
  consChunk 288 0x800000000000000002652f8c80000000000000000084a79a8000000000000000053b2c67 <|
  consChunk 288 0x8000000000000000028f8cb98000000000000000005ccd418000000000000000022df0bb <|
  consChunk 288 0x8000000000000000006d798c80000000000000000179c08a8000000000000000005b1e2b <|
  consChunk 288 0x80000000000000000645d91f800000000000000000421544800000000000000000c84d2f <|
  0x80000000000001f72085932c80000000000000c16bb02c0a8000000000000001a5fde375

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1613` pass. -/
theorem node1613_first : firstCheck 1613 node1613 = true := by
  cega

/-- The fields `13` to `24` of the node `1613` pass. -/
theorem node1613_second : fieldsCheck 13 12 1613 node1613 = true := by
  cega

/-- The stored value of the node `1614`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1614 : ℕ :=
  consChunk 288 0x80000000000000000a7f411780000000000000003b3c09967fffffffffffffffcb41a630 <|
  consChunk 288 0x800000000000000008915ef37ffffffffffffffff43962037fffffffffffffffefb15358 <|
  consChunk 288 0x7ffffffffffffffffb1fcb73800000000000000004ae059f7ffffffffffffffff94ad61b <|
  consChunk 288 0x8000000000000000025560cb7ffffffffffffffffd8f69c6800000000000000004b01f18 <|
  consChunk 288 0x7ffffffffffffffffe2067397ffffffffffffffffe1bffd6800000000000000002475486 <|
  consChunk 288 0x7fffffffffffffffff7e9d60800000000000000002293cad8000000000000000000ba48d <|
  consChunk 288 0x7fffffffffffffffffac3095800000000000000001426ac67ffffffffffffffffed89b85 <|
  consChunk 288 0x7fffffffffffffffff081f597fffffffffffffffffa8a1807ffffffffffffffffea20063 <|
  consChunk 288 0x800000000000000090d8a6428000000000000000842a4e4e8000000000000000000029f0 <|
  consChunk 288 0x80000000000000004fde075680000000000000006347cb4d8000000000000000842f4d4b <|
  consChunk 288 0x800000000000000005f934838000000000000000318603a0800000000000000042baae74 <|
  consChunk 288 0x800000000000000012c9480c80000000000000001dc72cb7800000000000000028288275 <|
  consChunk 288 0x80000000000000000056569180000000000000000d4b388780000000000000000719fde9 <|
  consChunk 288 0x80000000000000000408538b8000000000000000015d21e3800000000000000009f10c34 <|
  consChunk 288 0x800000000000000004c86181800000000000000000756b11800000000000000004ad3994 <|
  consChunk 288 0x80000000000000000116d956800000000000000002525ec480000000000000000100736e <|
  consChunk 288 0x8000000000000000062a3c24800000000000000000b45e1b80000000000000000116e9b5 <|
  0x80000000000002032104d1b680000000000000bfbfabfe018000000000000001a600de45

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1614` pass. -/
theorem node1614_first : firstCheck 1614 node1614 = true := by
  cega

/-- The fields `13` to `24` of the node `1614` pass. -/
theorem node1614_second : fieldsCheck 13 12 1614 node1614 = true := by
  cega

/-- The stored value of the node `1615`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1615 : ℕ :=
  consChunk 288 0x80000000000000000a3d8b7280000000000000003a22d1287fffffffffffffffcc3caea2 <|
  consChunk 288 0x8000000000000000085c3a227ffffffffffffffff47d8b267ffffffffffffffff00ad319 <|
  consChunk 288 0x7ffffffffffffffffb4213d38000000000000000049485457ffffffffffffffff9760707 <|
  consChunk 288 0x800000000000000002456cc37ffffffffffffffffda34129800000000000000004902445 <|
  consChunk 288 0x7ffffffffffffffffe2f4cf77ffffffffffffffffe240ae5800000000000000002357ad9 <|
  consChunk 288 0x7fffffffffffffffff85db798000000000000000021c0f768000000000000000000e725e <|
  consChunk 288 0x7fffffffffffffffffaafa038000000000000000013850357ffffffffffffffffedd744e <|
  consChunk 288 0x7fffffffffffffffff0d949e7fffffffffffffffffa7745e7ffffffffffffffffeaa813d <|
  consChunk 288 0x80000000000000009638d15b800000000000000087771f2f8000000000000000000260a4 <|
  consChunk 288 0x800000000000000057299bc980000000000000006a523c3380000000000000008ac5bde1 <|
  consChunk 288 0x800000000000000006d3b21a80000000000000003837beb980000000000000004a4eba75 <|
  consChunk 288 0x8000000000000000166dd6308000000000000000231f59a180000000000000002e8f4111 <|
  consChunk 288 0x800000000000000000467dce8000000000000000100f34848000000000000000089385d6 <|
  consChunk 288 0x800000000000000004661e10800000000000000001ead6fb80000000000000000be43658 <|
  consChunk 288 0x800000000000000005afdadf8000000000000000005e6fc6800000000000000005fd459f <|
  consChunk 288 0x800000000000000001880c698000000000000000026347da80000000000000000171a73a <|
  consChunk 288 0x8000000000000000060f0cf7800000000000000001004d6c800000000000000000fdf0b6 <|
  0x8000000000000227ac6fa0b680000000000000be0d9b88248000000000000001a617e42c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1615` pass. -/
theorem node1615_first : firstCheck 1615 node1615 = true := by
  cega

/-- The fields `13` to `24` of the node `1615` pass. -/
theorem node1615_second : fieldsCheck 13 12 1615 node1615 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
