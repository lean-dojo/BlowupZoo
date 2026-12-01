/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0664
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5408` to `5415` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5408` to `5415`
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

* `node5408` to `node5415`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5408_first`, `_second` to `node5415_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5408`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5408 : ℕ :=
  consChunk 288 0x80000000000000019c7296c8800000000000000605344dea7ffffffffffffff09be66d6c <|
  consChunk 288 0x8000000000000001025047fd7ffffffffffffffe6b7a7cfd7ffffffffffffffe26f14a41 <|
  consChunk 288 0x7fffffffffffffff6e6b04048000000000000000bf7aa95a7fffffffffffffff29f9d6ce <|
  consChunk 288 0x80000000000000004e23f2a47fffffffffffffffb5a4856480000000000000009fac3956 <|
  consChunk 288 0x7fffffffffffffffc401af3d7fffffffffffffffc5784e4080000000000000004d12b1d6 <|
  consChunk 288 0x7fffffffffffffffed3d74168000000000000000468156fa800000000000000000bb339d <|
  consChunk 288 0x7ffffffffffffffff4fa95bc800000000000000029a226f57fffffffffffffffde5e2efe <|
  consChunk 288 0x7fffffffffffffffe278921c7ffffffffffffffff7c266d67fffffffffffffffd34e1840 <|
  consChunk 288 0x800000000004016dfb712b0d8000000000a7eb0b487b88ce7ffffffffffffffffddc2511 <|
  consChunk 288 0x800000000000045aa3ff43a38000000000001975c8f37c0780000000000027606a7673c0 <|
  consChunk 288 0x8000000000000da64a25df0c8000000000000065ee60d8d2800000000000045a02906131 <|
  consChunk 288 0x8000000000000092d70661d7800000000000003ac50d4ad080000000000002666e08f9b3 <|
  consChunk 288 0x8000000000000005c6c85a7380000000000000041a79ccc980000000000000036e0d7cba <|
  consChunk 288 0x800000000000000205ddb1588000000000000001ec3b66b88000000000000017e9f8ce48 <|
  consChunk 288 0x8000000000000002548c9eca8000000000000012feeab33680000000000000005bdf6f41 <|
  consChunk 288 0x8000000000000003196bb313800000000000000112a2c22f80000000000000098ba70707 <|
  consChunk 288 0x8000000000000000c307baf68000000000000001cc6776f980000000000000081e8ce152 <|
  0x80000000000096b2ee0a7b118000000000003016601a02878000000000000000254710e6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5408` pass. -/
theorem node5408_first : firstCheck 5408 node5408 = true := by
  cega

/-- The fields `13` to `24` of the node `5408` pass. -/
theorem node5408_second : fieldsCheck 13 12 5408 node5408 = true := by
  cega

/-- The stored value of the node `5409`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5409 : ℕ :=
  consChunk 288 0x8000000000000001978954f98000000000000005ee85b98e7ffffffffffffff0d035c18f <|
  consChunk 288 0x8000000000000000ff3bf63c7ffffffffffffffe7095992f7ffffffffffffffe2d2b965a <|
  consChunk 288 0x7fffffffffffffff6ff3b3b78000000000000000bcfaca147fffffffffffffff2c75df8b <|
  consChunk 288 0x80000000000000004d4597557fffffffffffffffb64a183280000000000000009de4d0d0 <|
  consChunk 288 0x7fffffffffffffffc48f12f57fffffffffffffffc65aa4b380000000000000004c54d66b <|
  consChunk 288 0x7fffffffffffffffed42f4cc800000000000000045a598bd80000000000000000091f1cc <|
  consChunk 288 0x7ffffffffffffffff545d7708000000000000000293fafc77fffffffffffffffdee2536b <|
  consChunk 288 0x7fffffffffffffffe2da35967ffffffffffffffff80596e57fffffffffffffffd3d727a0 <|
  consChunk 288 0x800000000003f9fadb7afa608000000000a6e238618feaf87ffffffffffffffffdc6d4f5 <|
  consChunk 288 0x8000000000000458b10d2d69800000000000193486d5f78c800000000000273eaaf2ccdf <|
  consChunk 288 0x8000000000000d93db3778468000000000000063979f5ba4800000000000044b9f88c0cb <|
  consChunk 288 0x8000000000000090c9e1bb6c800000000000003ac899a83a800000000000025f126cf5a2 <|
  consChunk 288 0x8000000000000005aa43837680000000000000040bff522180000000000000036e1c9abf <|
  consChunk 288 0x8000000000000001f676f0ba8000000000000001e9250d0980000000000000176e38e68d <|
  consChunk 288 0x80000000000000024035442d8000000000000012c9290ada800000000000000058d5636d <|
  consChunk 288 0x80000000000000031733dfc180000000000000010a54017880000000000000097bbaf360 <|
  consChunk 288 0x8000000000000000c01f18348000000000000001cbc964298000000000000008016dc29f <|
  0x800000000000966dc38e870d8000000000002fe66fa24593800000000000000025239d7b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5409` pass. -/
theorem node5409_first : firstCheck 5409 node5409 = true := by
  cega

/-- The fields `13` to `24` of the node `5409` pass. -/
theorem node5409_second : fieldsCheck 13 12 5409 node5409 = true := by
  cega

/-- The stored value of the node `5410`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5410 : ℕ :=
  consChunk 288 0x800000000000000192780bd98000000000000005d7f8ea9e7ffffffffffffff10409987e <|
  consChunk 288 0x8000000000000000fc05b8c57ffffffffffffffe75cdcc3a7ffffffffffffffe338121c3 <|
  consChunk 288 0x7fffffffffffffff719cfd638000000000000000ba75e8837fffffffffffffff2f111549 <|
  consChunk 288 0x80000000000000004c5944c07fffffffffffffffb708c62880000000000000009c0276e5 <|
  consChunk 288 0x7fffffffffffffffc52e6b927fffffffffffffffc7387dad80000000000000004b827de1 <|
  consChunk 288 0x7fffffffffffffffed579814800000000000000044c238a880000000000000000072b8ad <|
  consChunk 288 0x7ffffffffffffffff587a69b800000000000000028d1113d7fffffffffffffffdf6385bd <|
  consChunk 288 0x7fffffffffffffffe33dab977ffffffffffffffff83f74c47fffffffffffffffd4658964 <|
  consChunk 288 0x800000000003f29b15d929438000000000a5db0d201ccecc7ffffffffffffffffdb8a94d <|
  consChunk 288 0x8000000000000456817c528580000000000018f45c9813bc800000000000271c25e874c5 <|
  consChunk 288 0x8000000000000d817298d61780000000000000614d9c00ba800000000000043d873ba14e <|
  consChunk 288 0x800000000000008ecadbc227800000000000003ac4fb12128000000000000257e09388ad <|
  consChunk 288 0x80000000000000058e3de2108000000000000003fd3da95480000000000000036d8b3bba <|
  consChunk 288 0x8000000000000001e6c374978000000000000001e6a6f61b8000000000000016f625e53e <|
  consChunk 288 0x80000000000000022c5a7d2b8000000000000012942388f2800000000000000056506288 <|
  consChunk 288 0x80000000000000031524c351800000000000000101b547ca80000000000000096ca268d4 <|
  consChunk 288 0x8000000000000000bd41d64e8000000000000001cb31bbb68000000000000007e49666ab <|
  0x80000000000096289c4660938000000000002fb6a27cb3a2800000000000000025005f88

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5410` pass. -/
theorem node5410_first : firstCheck 5410 node5410 = true := by
  cega

/-- The fields `13` to `24` of the node `5410` pass. -/
theorem node5410_second : fieldsCheck 13 12 5410 node5410 = true := by
  cega

/-- The stored value of the node `5411`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5411 : ℕ :=
  consChunk 288 0x80000000000000018d1663a58000000000000005c16301c17ffffffffffffff1378aa6aa <|
  consChunk 288 0x8000000000000000f88d97ba7ffffffffffffffe7b44fb347ffffffffffffffe3a16a5ab <|
  consChunk 288 0x7fffffffffffffff738160168000000000000000b7e1da867fffffffffffffff31e7d7a1 <|
  consChunk 288 0x80000000000000004b5340997fffffffffffffffb7f374cb800000000000000099edb2cf <|
  consChunk 288 0x7fffffffffffffffc5ed843f7fffffffffffffffc811466180000000000000004a8b7648 <|
  consChunk 288 0x7fffffffffffffffed85baeb800000000000000043cf9ce680000000000000000063bc44 <|
  consChunk 288 0x7ffffffffffffffff5ba887e8000000000000000284cd61a7fffffffffffffffdfe1462e <|
  consChunk 288 0x7fffffffffffffffe3a566997ffffffffffffffff86a75387fffffffffffffffd4fe65cd <|
  consChunk 288 0x800000000003eb54072ea2d68000000000a4d562a8c23f537ffffffffffffffffdb63825 <|
  consChunk 288 0x8000000000000453dc706bc880000000000018b61c537d1280000000000026f80981ba84 <|
  consChunk 288 0x8000000000000d6eebd54e7e800000000000005f21c2a73b800000000000043005c2afe9 <|
  consChunk 288 0x800000000000008ce8142ffc800000000000003aae068da3800000000000025103859205 <|
  consChunk 288 0x800000000000000572904a598000000000000003ebb3d14b80000000000000036a2615f9 <|
  consChunk 288 0x8000000000000001d70a7d478000000000000001e460bdfb8000000000000016854502a0 <|
  consChunk 288 0x8000000000000002192f9f4e80000000000000125fa7563380000000000000005300f3e7 <|
  consChunk 288 0x800000000000000311f065528000000000000000f9086b3680000000000000095eb4723f <|
  consChunk 288 0x8000000000000000ba6fc6058000000000000001c9cbd0d08000000000000007c89ee622 <|
  0x80000000000095e38cff05ba8000000000002f870309c7ba800000000000000024dd4e76

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5411` pass. -/
theorem node5411_first : firstCheck 5411 node5411 = true := by
  cega

/-- The fields `13` to `24` of the node `5411` pass. -/
theorem node5411_second : fieldsCheck 13 12 5411 node5411 = true := by
  cega

/-- The stored value of the node `5412`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5412 : ℕ :=
  consChunk 288 0x800000000000000187528e108000000000000005aab00d5f7ffffffffffffff16acc2752 <|
  consChunk 288 0x8000000000000000f4c579027ffffffffffffffe810a2a617ffffffffffffffe40fc9414 <|
  consChunk 288 0x7fffffffffffffff75ac6a7e8000000000000000b53a0b3a7fffffffffffffff3506a99d <|
  consChunk 288 0x80000000000000004a2e785a7fffffffffffffffb9125c208000000000000000979c2b6e <|
  consChunk 288 0x7fffffffffffffffc6d261b47fffffffffffffffc8e4ce4a800000000000000049689fb4 <|
  consChunk 288 0x7fffffffffffffffedd1dbaf800000000000000042ca6bab800000000000000000679aa8 <|
  consChunk 288 0x7ffffffffffffffff5dc2e1f800000000000000027aed5ce7fffffffffffffffe05b69ec <|
  consChunk 288 0x7fffffffffffffffe412873a7ffffffffffffffff8843a497fffffffffffffffd5a40503 <|
  consChunk 288 0x800000000003e4290d9c74f28000000000a3d11d5f17f2fc7ffffffffffffffffdc179bf <|
  consChunk 288 0x8000000000000450b07a3878800000000000187a62a6dc8280000000000026d1f5d673d7 <|
  consChunk 288 0x8000000000000d5c2f9f8332800000000000005d2907986f80000000000004235a7d65ca <|
  consChunk 288 0x800000000000008b2dc8779e800000000000003a80ff98d7800000000000024a9ea2a9b1 <|
  consChunk 288 0x800000000000000557329e438000000000000003d7d1c1498000000000000003639798ca <|
  consChunk 288 0x8000000000000001c85b426e8000000000000001e22120ab80000000000000161f8393b9 <|
  consChunk 288 0x8000000000000002079e811e80000000000000122ba528e680000000000000004e928428 <|
  consChunk 288 0x80000000000000030cbbd4128000000000000000f10701a6800000000000000952328efe <|
  consChunk 288 0x8000000000000000b7a8b8f88000000000000001c711a41a8000000000000007ae36a4cf <|
  0x800000000000959ec0daf67e8000000000002f57aba32cfc800000000000000024ba5538

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5412` pass. -/
theorem node5412_first : firstCheck 5412 node5412 = true := by
  cega

/-- The fields `13` to `24` of the node `5412` pass. -/
theorem node5412_second : fieldsCheck 13 12 5412 node5412 = true := by
  cega

/-- The stored value of the node `5413`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5413 : ℕ :=
  consChunk 288 0x80000000000000018134c043800000000000000593e6b32d7ffffffffffffff19dc8877d <|
  consChunk 288 0x8000000000000000f0b3e22b7ffffffffffffffe871692767ffffffffffffffe482be829 <|
  consChunk 288 0x7fffffffffffffff7818762e8000000000000000b2805cee7fffffffffffffff3867be71 <|
  consChunk 288 0x800000000000000048ed7f5c7fffffffffffffffba61687180000000000000009512af40 <|
  consChunk 288 0x7fffffffffffffffc7da12e17fffffffffffffffc9b353408000000000000000481d53b5 <|
  consChunk 288 0x7fffffffffffffffee39b66f800000000000000041b432818000000000000000007cd777 <|
  consChunk 288 0x7ffffffffffffffff5ede9a3800000000000000026f9065f7fffffffffffffffe0d224e1 <|
  consChunk 288 0x7fffffffffffffffe484a3c47ffffffffffffffff88e0bd47fffffffffffffffd6555cee <|
  consChunk 288 0x800000000003dd1ac6c94aee8000000000a2ce31eafcb4b57ffffffffffffffffdd964ab <|
  consChunk 288 0x800000000000044d14d41afe800000000000184171c684ad80000000000026aa08d48cfe <|
  consChunk 288 0x8000000000000d4938a9e41a800000000000005b77bafd808000000000000417aa138ad3 <|
  consChunk 288 0x8000000000000089a4acf4bb800000000000003a4630b95c8000000000000244c7212a77 <|
  consChunk 288 0x80000000000000053c28fb648000000000000003c5a0161d80000000000000035bdbfcdd <|
  consChunk 288 0x8000000000000001bc35614f8000000000000001e0352ffb8000000000000015c8e1a923 <|
  consChunk 288 0x8000000000000001f94c09a98000000000000011f817e87780000000000000004a3e97d8 <|
  consChunk 288 0x80000000000000030584a3068000000000000000ea8eadbd800000000000000947749869 <|
  consChunk 288 0x8000000000000000b4ec819b8000000000000001c30db043800000000000000795d29837 <|
  0x800000000000955a4eb8e13d8000000000002f28a9f182d48000000000000000249768a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5413` pass. -/
theorem node5413_first : firstCheck 5413 node5413 = true := by
  cega

/-- The fields `13` to `24` of the node `5413` pass. -/
theorem node5413_second : fieldsCheck 13 12 5413 node5413 = true := by
  cega

/-- The stored value of the node `5414`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5414 : ℕ :=
  consChunk 288 0x80000000000000017add030e80000000000000057d2610677ffffffffffffff1d06375b7 <|
  consChunk 288 0x8000000000000000ec723ce07ffffffffffffffe8d4f74817ffffffffffffffe4f881263 <|
  consChunk 288 0x7fffffffffffffff7ab021d68000000000000000afbca2ab7fffffffffffffff3bf482d5 <|
  consChunk 288 0x80000000000000004799e2c27fffffffffffffffbbd1494280000000000000009263efa4 <|
  consChunk 288 0x7fffffffffffffffc8f974f97fffffffffffffffca7d7586800000000000000046b684f1 <|
  consChunk 288 0x7fffffffffffffffeeb4d9ed80000000000000004092fc568000000000000000009e3bdd <|
  consChunk 288 0x7ffffffffffffffff5f4597980000000000000002632f9377fffffffffffffffe145feeb <|
  consChunk 288 0x7fffffffffffffffe4f9e5a47ffffffffffffffff88c84db7fffffffffffffffd70e5830 <|
  consChunk 288 0x800000000003d626da4df7028000000000a1cca6a57bc45c7ffffffffffffffffdfa3161 <|
  consChunk 288 0x800000000000044937cf567b800000000000180b1514c5448000000000002680c143ff05 <|
  consChunk 288 0x8000000000000d3613a4846a800000000000005a16313449800000000000040ced368868 <|
  consChunk 288 0x80000000000000884da30152800000000000003a0af0b19b800000000000023f7a17fd9a <|
  consChunk 288 0x8000000000000005217065158000000000000003ba1cb8b4800000000000000355dc205e <|
  consChunk 288 0x8000000000000001b397fbdb8000000000000001df3305bb80000000000000158347c87e <|
  consChunk 288 0x8000000000000001ef9ae4cb8000000000000011c4ecd5cb800000000000000047f5b115 <|
  consChunk 288 0x8000000000000002fd04246e8000000000000000e60f806d80000000000000093ebd7e50 <|
  consChunk 288 0x8000000000000000b23af32e8000000000000001be44b2d080000000000000077f61b66b <|
  0x8000000000009515faedb9e58000000000002ef9db1133d980000000000000002474a338

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5414` pass. -/
theorem node5414_first : firstCheck 5414 node5414 = true := by
  cega

/-- The fields `13` to `24` of the node `5414` pass. -/
theorem node5414_second : fieldsCheck 13 12 5414 node5414 = true := by
  cega

/-- The stored value of the node `5415`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5415 : ℕ :=
  consChunk 288 0x8000000000000001747be5578000000000000005669e59a77ffffffffffffff20270d25b <|
  consChunk 288 0x8000000000000000e8270cdd7ffffffffffffffe938c376f7ffffffffffffffe56e5850e <|
  consChunk 288 0x7fffffffffffffff7d532c088000000000000000acfad3237fffffffffffffff3f8ac09f <|
  consChunk 288 0x80000000000000004641fe1d7fffffffffffffffbd4ae9ef80000000000000008fac40a2 <|
  consChunk 288 0x7fffffffffffffffca1fb9e27fffffffffffffffcb4416b580000000000000004547ceff <|
  consChunk 288 0x7fffffffffffffffef36903580000000000000003f6ff0b2800000000000000000c40373 <|
  consChunk 288 0x7ffffffffffffffff5f65e548000000000000000256823a87fffffffffffffffe1b7b701 <|
  consChunk 288 0x7fffffffffffffffe56f754e7ffffffffffffffff8868a0e7fffffffffffffffd7c8c473 <|
  consChunk 288 0x800000000003cf486cfb8cb58000000000a0cc913e5bba5c7ffffffffffffffffe1e34a1 <|
  consChunk 288 0x80000000000004454881d23780000000000017d69feffc128000000000002656d11f531d <|
  consChunk 288 0x8000000000000d22db286e7e8000000000000058f69b84a98000000000000402e7fd4d07 <|
  consChunk 288 0x80000000000000871dd193128000000000000039d8d618f0800000000000023a95ee2655 <|
  consChunk 288 0x800000000000000506fd4c528000000000000003b7584372800000000000000353496e39 <|
  consChunk 288 0x8000000000000001ae2fb2ae8000000000000001df69e38680000000000000154c1c7311 <|
  consChunk 288 0x8000000000000001ea6bdbac80000000000000119205eba1800000000000000048c74602 <|
  consChunk 288 0x8000000000000002f42dc9818000000000000000e32d3cf5800000000000000937d72ac2 <|
  consChunk 288 0x8000000000000000af93e1b38000000000000001b95c2a2380000000000000076a41c7a1 <|
  0x80000000000094d1b932991c8000000000002ecb3801f6588000000000000000245209ce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5415` pass. -/
theorem node5415_first : firstCheck 5415 node5415 = true := by
  cega

/-- The fields `13` to `24` of the node `5415` pass. -/
theorem node5415_second : fieldsCheck 13 12 5415 node5415 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
