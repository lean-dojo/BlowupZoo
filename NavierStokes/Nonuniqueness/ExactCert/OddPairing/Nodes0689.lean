/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0677
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5512` to `5519` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5512` to `5519`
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

* `node5512` to `node5519`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5512_first`, `_second` to `node5519_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5512`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5512 : ℕ :=
  consChunk 288 0x80000000000000005a68b3c980000000000000013719d4137ffffffffffffffc61eafc2a <|
  consChunk 288 0x80000000000000003581d9147fffffffffffffffa9d070ae7fffffffffffffff9e57bb35 <|
  consChunk 288 0x7fffffffffffffffe2382c0680000000000000002a0994ff7fffffffffffffffd35840b3 <|
  consChunk 288 0x8000000000000000104fe6267ffffffffffffffff0d6772380000000000000002191d2d6 <|
  consChunk 288 0x7ffffffffffffffff3a1c65d7ffffffffffffffff3928fb78000000000000000100b91a4 <|
  consChunk 288 0x7ffffffffffffffffc4000e680000000000000000ecc8f238000000000000000006222dc <|
  consChunk 288 0x7ffffffffffffffffd6b13fd800000000000000008a0223c7ffffffffffffffff8eb1273 <|
  consChunk 288 0x7ffffffffffffffff9d5180c7ffffffffffffffffe2a1c277ffffffffffffffff69dc35b <|
  consChunk 288 0x800000000001f5fe6c1c6b098000000000586d69ae0fe0417fffffffffffffffffa21937 <|
  consChunk 288 0x800000000000030086aea6778000000000000a898f0b103c80000000000018cbd332fa46 <|
  consChunk 288 0x800000000000079154b518fb80000000000000114afbd9e780000000000001847c802bba <|
  consChunk 288 0x80000000000000330019a6c9800000000000002cac5a7d3b80000000000000ead4010226 <|
  consChunk 288 0x8000000000000000bd78ee868000000000000002b6c9d63d8000000000000002b91bfaf2 <|
  consChunk 288 0x80000000000000008fb0fe4a800000000000000144d84a958000000000000005a7c51806 <|
  consChunk 288 0x80000000000000002c43051e8000000000000006a9c64a0980000000000000001ebd7079 <|
  consChunk 288 0x80000000000000017397333580000000000000004286ad788000000000000005a02c56e6 <|
  consChunk 288 0x8000000000000000290fe3928000000000000000e8dc6a4c80000000000000027fcf5f36 <|
  0x8000000000007d28e7d85bed800000000000204abd0e09cf800000000000000019515296

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5512` pass. -/
theorem node5512_first : firstCheck 5512 node5512 = true := by
  cega

/-- The fields `13` to `24` of the node `5512` pass. -/
theorem node5512_second : fieldsCheck 13 12 5512 node5512 = true := by
  cega

/-- The stored value of the node `5513`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5513 : ℕ :=
  consChunk 288 0x80000000000000005953a8fa8000000000000001329330e27ffffffffffffffc6ef42f0f <|
  consChunk 288 0x800000000000000034e5a34d7fffffffffffffffaae470bd7fffffffffffffff9f996b18 <|
  consChunk 288 0x7fffffffffffffffe28148078000000000000000297a9cf87fffffffffffffffd3d741d8 <|
  consChunk 288 0x8000000000000000102424cb7ffffffffffffffff0f2df5b800000000000000021364dba <|
  consChunk 288 0x7ffffffffffffffff3bb67fb7ffffffffffffffff3c3745080000000000000000fe7ac25 <|
  consChunk 288 0x7ffffffffffffffffc3dbe7480000000000000000e9fb1948000000000000000005691a4 <|
  consChunk 288 0x7ffffffffffffffffd7dd9368000000000000000088dfb967ffffffffffffffff9075d51 <|
  consChunk 288 0x7ffffffffffffffff9e926f47ffffffffffffffffe3a4aa57ffffffffffffffff6b9b87d <|
  consChunk 288 0x800000000001f2a6972abc33800000000057e18e17d7823e7fffffffffffffffff9c10bd <|
  consChunk 288 0x80000000000002fd19e494a48000000000000a746eae5cff80000000000018abefc1868a <|
  consChunk 288 0x8000000000000785fa66b0888000000000000010f69dd4458000000000000180e900b774 <|
  consChunk 288 0x800000000000003282d367f3800000000000002c79642eaf80000000000000e8d056b2e4 <|
  consChunk 288 0x8000000000000000b9b846c78000000000000002b0d063dc8000000000000002b4711410 <|
  consChunk 288 0x80000000000000008e4b674e8000000000000001428523418000000000000005927aceff <|
  consChunk 288 0x8000000000000000297a761480000000000000069a36a0cb80000000000000001c8ee88a <|
  consChunk 288 0x80000000000000017045c578800000000000000041ccef8e800000000000000597b59d17 <|
  consChunk 288 0x800000000000000028716dfd8000000000000000e6f5f386800000000000000279319a61 <|
  0x8000000000007cefe7783391800000000000202b998d3eb38000000000000000193879a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5513` pass. -/
theorem node5513_first : firstCheck 5513 node5513 = true := by
  cega

/-- The fields `13` to `24` of the node `5513` pass. -/
theorem node5513_second : fieldsCheck 13 12 5513 node5513 = true := by
  cega

/-- The stored value of the node `5514`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5514 : ℕ :=
  consChunk 288 0x8000000000000000586c482280000000000000012e48cb8c7ffffffffffffffc7ba8e51e <|
  consChunk 288 0x8000000000000000346cda1c7fffffffffffffffabd17b9c7fffffffffffffffa0b09010 <|
  consChunk 288 0x7fffffffffffffffe2adc0d6800000000000000028f8136a7fffffffffffffffd4370023 <|
  consChunk 288 0x80000000000000001005417a7ffffffffffffffff0fb32c9800000000000000020f47817 <|
  consChunk 288 0x7ffffffffffffffff3c650537ffffffffffffffff3f44c1c80000000000000000fd522c2 <|
  consChunk 288 0x7ffffffffffffffffc30afd480000000000000000e7b57e880000000000000000044a5ab <|
  consChunk 288 0x7ffffffffffffffffd961d8c80000000000000000885ee367ffffffffffffffff923cb36 <|
  consChunk 288 0x7ffffffffffffffff9fa62b67ffffffffffffffffe500ee27ffffffffffffffff6cff222 <|
  consChunk 288 0x800000000001ef4ff3efc56380000000005756ab9c2b7f2c7fffffffffffffffff9153eb <|
  consChunk 288 0x80000000000002fa03e222d68000000000000a5ee8d0869e800000000000188d3965f7f7 <|
  consChunk 288 0x800000000000077ad340c6ae80000000000000109f601039800000000000017d3027ebc3 <|
  consChunk 288 0x8000000000000031fc73779a800000000000002c5600c7c980000000000000e6b2746aae <|
  consChunk 288 0x8000000000000000b640f4e68000000000000002ae0503e98000000000000002b20af294 <|
  consChunk 288 0x80000000000000008de119ba80000000000000013fc1118280000000000000057b724805 <|
  consChunk 288 0x8000000000000000270157ff80000000000000068b2bf92e80000000000000001af0d538 <|
  consChunk 288 0x80000000000000016d95a606800000000000000041b59a9580000000000000058e4e1674 <|
  consChunk 288 0x800000000000000027d5447f8000000000000000e577f71d800000000000000272b16d45 <|
  0x8000000000007cb6f9173c0f800000000000200c910a541e8000000000000000191fb4e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5514` pass. -/
theorem node5514_first : firstCheck 5514 node5514 = true := by
  cega

/-- The fields `13` to `24` of the node `5514` pass. -/
theorem node5514_second : fieldsCheck 13 12 5514 node5514 = true := by
  cega

/-- The stored value of the node `5515`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5515 : ℕ :=
  consChunk 288 0x8000000000000000579a7d1d80000000000000012a21ed617ffffffffffffffc88208cec <|
  consChunk 288 0x8000000000000000340469327fffffffffffffffacabbce77fffffffffffffffa1b2de71 <|
  consChunk 288 0x7fffffffffffffffe2cd810e8000000000000000287bfb5c7fffffffffffffffd4886a25 <|
  consChunk 288 0x80000000000000000fec214e7ffffffffffffffff0facb93800000000000000020be4c78 <|
  consChunk 288 0x7ffffffffffffffff3cac6247ffffffffffffffff424b3f280000000000000000fca4648 <|
  consChunk 288 0x7ffffffffffffffffc1f162780000000000000000e5af93c800000000000000000302dd3 <|
  consChunk 288 0x7ffffffffffffffffdb083d28000000000000000088252bd7ffffffffffffffff9400725 <|
  consChunk 288 0x7ffffffffffffffffa0a39f27ffffffffffffffffe68087b7ffffffffffffffff6e3802a <|
  consChunk 288 0x800000000001ebfbf059b588800000000056ccba255a84b57fffffffffffffffff84a941 <|
  consChunk 288 0x80000000000002f73a48218c8000000000000a493297d1df800000000000186f753064b6 <|
  consChunk 288 0x800000000000076fd8b2d85180000000000000104fddd4a180000000000001796952e655 <|
  consChunk 288 0x800000000000003174553fc1800000000000002c45772f6780000000000000e48afff6e7 <|
  consChunk 288 0x8000000000000000b302ab3b8000000000000002b1235a1c8000000000000002b3446e97 <|
  consChunk 288 0x80000000000000008ed4bf2b80000000000000013d45a849800000000000000565ac9b2f <|
  consChunk 288 0x800000000000000025f0f10180000000000000067c91eb1680000000000000001b53a7c0 <|
  consChunk 288 0x80000000000000016be6ec5a8000000000000000425499e9800000000000000584ad1c82 <|
  consChunk 288 0x8000000000000000273b5e888000000000000000e49f192280000000000000026c4dd29d <|
  0x8000000000007c7e060932fe8000000000001fed98427d29800000000000000019070ceb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5515` pass. -/
theorem node5515_first : firstCheck 5515 node5515 = true := by
  cega

/-- The fields `13` to `24` of the node `5515` pass. -/
theorem node5515_second : fieldsCheck 13 12 5515 node5515 = true := by
  cega

/-- The stored value of the node `5516`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5516 : ℕ :=
  consChunk 288 0x800000000000000056c2e79e800000000000000126026f717ffffffffffffffc9475bd4c <|
  consChunk 288 0x800000000000000033969f207fffffffffffffffad8a23807fffffffffffffffa2b90c6b <|
  consChunk 288 0x7fffffffffffffffe2f29ba5800000000000000027ff831e7fffffffffffffffd4dec071 <|
  consChunk 288 0x80000000000000000fd0b6747ffffffffffffffff0fe8dbb80000000000000002083d93e <|
  consChunk 288 0x7ffffffffffffffff3d230497ffffffffffffffff4543cc580000000000000000fbc1369 <|
  consChunk 288 0x7ffffffffffffffffc100b2a80000000000000000e396e208000000000000000001d7874 <|
  consChunk 288 0x7ffffffffffffffffdc93e1e8000000000000000087cbb177ffffffffffffffff95bb294 <|
  consChunk 288 0x7ffffffffffffffffa1a50417ffffffffffffffffe7e63d77ffffffffffffffff6f7de64 <|
  consChunk 288 0x800000000001e8ac84a545fb80000000005643aade97f81d7fffffffffffffffff79367f <|
  consChunk 288 0x80000000000002f4915a00178000000000000a337f3f9f4580000000000018521f1b75b4 <|
  consChunk 288 0x8000000000000764fc937fcc800000000000001005e3f3e28000000000000175a183f1aa <|
  consChunk 288 0x8000000000000030edcb2abe800000000000002c3fd590e780000000000000e263e60a73 <|
  consChunk 288 0x8000000000000000afd80c0a8000000000000002b857b0d28000000000000002b6ecd2a6 <|
  consChunk 288 0x8000000000000000905af1e880000000000000013b53c9d18000000000000005517d23d5 <|
  consChunk 288 0x800000000000000025eee36280000000000000066e33bbc980000000000000001d796486 <|
  consChunk 288 0x80000000000000016b12a54e8000000000000000431d275c80000000000000057b477b15 <|
  consChunk 288 0x800000000000000026a3b3ad8000000000000000e44e5ded800000000000000265d2f7a7 <|
  0x8000000000007c45028880078000000000001fcea96a86bf800000000000000018ee8603

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5516` pass. -/
theorem node5516_first : firstCheck 5516 node5516 = true := by
  cega

/-- The fields `13` to `24` of the node `5516` pass. -/
theorem node5516_second : fieldsCheck 13 12 5516 node5516 = true := by
  cega

/-- The stored value of the node `5517`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5517 : ℕ :=
  consChunk 288 0x800000000000000055ccd067800000000000000121d0d0117ffffffffffffffca0c088a6 <|
  consChunk 288 0x8000000000000000330fe66a7fffffffffffffffae8164857fffffffffffffffa3d97246 <|
  consChunk 288 0x7fffffffffffffffe32d5c0c8000000000000000277c7f7b7fffffffffffffffd54b646a <|
  consChunk 288 0x80000000000000000fabc1207ffffffffffffffff112180180000000000000002036b992 <|
  consChunk 288 0x7ffffffffffffffff3e509487ffffffffffffffff482845d80000000000000000fa0990f <|
  consChunk 288 0x7ffffffffffffffffc09f4ea80000000000000000e120fcb8000000000000000001062fe <|
  consChunk 288 0x7ffffffffffffffffddce2368000000000000000086f59347ffffffffffffffff9767a58 <|
  consChunk 288 0x7ffffffffffffffffa2c22e27ffffffffffffffffe8fafda7ffffffffffffffff710326e <|
  consChunk 288 0x800000000001e563d4a49d61800000000055bb6b3bb814727fffffffffffffffff71d0eb <|
  consChunk 288 0x80000000000002f1ce397f948000000000000a1e004382bd800000000000183497b9e250 <|
  consChunk 288 0x800000000000075a2cbfe66d800000000000000fb73efbed8000000000000171df0369cd <|
  consChunk 288 0x8000000000000030688f9be1800000000000002c35c84aed80000000000000e04153d262 <|
  consChunk 288 0x8000000000000000aca2359a8000000000000002be6741d88000000000000002b9f53fba <|
  consChunk 288 0x80000000000000009116e4d58000000000000001399c261f80000000000000053d146a23 <|
  consChunk 288 0x8000000000000000258ed63b80000000000000065fe3072280000000000000001fa336a7 <|
  consChunk 288 0x80000000000000016a6ac65c800000000000000043513f318000000000000005722afb05 <|
  consChunk 288 0x8000000000000000260e3baa8000000000000000e40fb5df80000000000000025f19404f <|
  0x8000000000007c0bf412fd198000000000001fafc740be82800000000000000018d61dce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5517` pass. -/
theorem node5517_first : firstCheck 5517 node5517 = true := by
  cega

/-- The fields `13` to `24` of the node `5517` pass. -/
theorem node5517_second : fieldsCheck 13 12 5517 node5517 = true := by
  cega

/-- The stored value of the node `5518`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5518 : ℕ :=
  consChunk 288 0x800000000000000054a7754780000000000000011d7b9fa57ffffffffffffffcad11702c <|
  consChunk 288 0x80000000000000003262f85f7fffffffffffffffaf9f8be27fffffffffffffffa5234176 <|
  consChunk 288 0x7fffffffffffffffe388c758800000000000000026eebd6e7fffffffffffffffd5da1e31 <|
  consChunk 288 0x80000000000000000f785d777ffffffffffffffff13d458880000000000000001fcd2bb9 <|
  consChunk 288 0x7ffffffffffffffff4090d8f7ffffffffffffffff4af4aec80000000000000000f711a81 <|
  consChunk 288 0x7ffffffffffffffffc11260980000000000000000de1b74c8000000000000000000b8582 <|
  consChunk 288 0x7ffffffffffffffffde92564800000000000000008563df27ffffffffffffffff99028be <|
  consChunk 288 0x7ffffffffffffffffa40b7057ffffffffffffffffe999b3d7ffffffffffffffff72e9efa <|
  consChunk 288 0x800000000001e223d304ed9580000000005533e8c7d56a8c7fffffffffffffffff706190 <|
  consChunk 288 0x80000000000002eec38639ce8000000000000a08ee2e402d8000000000001816604fd33f <|
  consChunk 288 0x800000000000074f583e6d08800000000000000f5df91592800000000000016e2d779417 <|
  consChunk 288 0x800000000000002fe4cde92d800000000000002c1a3351ef80000000000000de293a14da <|
  consChunk 288 0x8000000000000000a95d5aa48000000000000002bea763468000000000000002b9a0bcea <|
  consChunk 288 0x8000000000000000903415da800000000000000137a4bbcd800000000000000527002a1d <|
  consChunk 288 0x800000000000000023a0da9b80000000000000065194a77a80000000000000001ffea0b3 <|
  consChunk 288 0x800000000000000169215b8f8000000000000000429ce5fb8000000000000005693aad72 <|
  consChunk 288 0x8000000000000000257aee5f8000000000000000e359dce18000000000000002583e8ddc <|
  0x8000000000007bd2eda4e0388000000000001f90fb2cbaff800000000000000018bdccb2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5518` pass. -/
theorem node5518_first : firstCheck 5518 node5518 = true := by
  cega

/-- The fields `13` to `24` of the node `5518` pass. -/
theorem node5518_second : fieldsCheck 13 12 5518 node5518 = true := by
  cega

/-- The stored value of the node `5519`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5519 : ℕ :=
  consChunk 288 0x8000000000000000534d88b9800000000000000118fd1a777ffffffffffffffcb96e0c92 <|
  consChunk 288 0x8000000000000000318ba3157fffffffffffffffb0e90e387fffffffffffffffa69b597e <|
  consChunk 288 0x7fffffffffffffffe4084e8e80000000000000002654e1ee7fffffffffffffffd68ea678 <|
  consChunk 288 0x80000000000000000f35091a7ffffffffffffffff182893180000000000000001f441b23 <|
  consChunk 288 0x7ffffffffffffffff44008537ffffffffffffffff4da80e080000000000000000f2b782d <|
  consChunk 288 0x7ffffffffffffffffc26f61480000000000000000da766068000000000000000000fa7b2 <|
  consChunk 288 0x7ffffffffffffffffded575f800000000000000008302bd37ffffffffffffffff9a8b107 <|
  consChunk 288 0x7ffffffffffffffffa5863387ffffffffffffffffe9b70d77ffffffffffffffff753d1a7 <|
  consChunk 288 0x800000000001deede37fd3a4800000000054ad14d3f666307fffffffffffffffff757edb <|
  consChunk 288 0x80000000000002eb651c1c8880000000000009f48806b3bb80000000000017f7433d3a62 <|
  consChunk 288 0x800000000000074473c4d7cc800000000000000f011f31df800000000000016aa4c00e3d <|
  consChunk 288 0x800000000000002f669d59e1800000000000002bea4e319180000000000000dc28cadd6f <|
  consChunk 288 0x8000000000000000a61e890a8000000000000002b89296038000000000000002b57c2490 <|
  consChunk 288 0x80000000000000008e167a8f8000000000000001354fe725800000000000000510598153 <|
  consChunk 288 0x80000000000000002051cdec8000000000000006435e265380000000000000001e261e78 <|
  consChunk 288 0x800000000000000166ca9e138000000000000000415ddbe28000000000000005608ac581 <|
  consChunk 288 0x800000000000000024e9c3cf8000000000000000e1e7e36a800000000000000251a56e5a <|
  0x8000000000007b9a2d2eebec8000000000001f726345b2c2800000000000000018a57adc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5519` pass. -/
theorem node5519_first : firstCheck 5519 node5519 = true := by
  cega

/-- The fields `13` to `24` of the node `5519` pass. -/
theorem node5519_second : fieldsCheck 13 12 5519 node5519 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
