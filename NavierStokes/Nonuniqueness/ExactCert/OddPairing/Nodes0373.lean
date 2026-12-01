/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0361
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2984` to `2991` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2984` to `2991`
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

* `node2984` to `node2991`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2984_first`, `_second` to `node2991_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2984`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2984 : ℕ :=
  consChunk 288 0x8000000000002ba50fbb2452800000000000388b86daaa8d7fffffffffffd1c088b9edbb <|
  consChunk 288 0x8000000000000f4e8db2df9f7fffffffffffe60797e23d937fffffffffffeb3a01e8b961 <|
  consChunk 288 0x7ffffffffffff3cc313c5efa800000000000029e266e482e7ffffffffffff21d8496995a <|
  consChunk 288 0x7ffffffffffffdc536db08837ffffffffffff4b4ca815bb3800000000000055e3fb9f908 <|
  consChunk 288 0x7ffffffffffff827e2eb97527ffffffffffffe24000e9bff80000000000003584b1a1b90 <|
  consChunk 288 0x8000000000000012d1f9d17c80000000000001ae22fc90d480000000000002c7be5353be <|
  consChunk 288 0x7ffffffffffffc5a8159a8a380000000000005de603834837fffffffffffff6f8b51ed85 <|
  consChunk 288 0x7ffffffffffffc8b37bfd81c80000000000000f7bc56d0387fffffffffffff77fd796cab <|
  consChunk 288 0x800000007804405934e75d7780000000329b9eee771ee7807ffffffffffffff73889c609 <|
  consChunk 288 0x800000001167300e042f9dbb800000001270f48b10f44443800000002ed82d9f5fefc045 <|
  consChunk 288 0x800000000098ed4fc99afdf0800000000621b1708deb8df78000000007baee456f46ca61 <|
  consChunk 288 0x800000000190abbbf7b691f7800000000210d473aa9ce29a800000000343db014b7529d8 <|
  consChunk 288 0x80000000003d442c831239178000000000e7ec1c4a7e4a7f80000000001d9c12c024f0ad <|
  consChunk 288 0x800000000057562f157a654580000000001c6683c9a51bea80000000009bdffd440b5dec <|
  consChunk 288 0x800000000047810f840ec22480000000001a3968c5a688c680000000001dfbbac034b58e <|
  consChunk 288 0x80000000000bccea51154fa880000000002e1490ef504441800000000027b1188c07cc3a <|
  consChunk 288 0x800000000000061c7931fd0e800000000009e6fdbbaba78e80000000001fe265523982b3 <|
  0x800000000004ba142f023d0b800000000004ea6d0c4357b18000000000000001cb723f76

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2984` pass. -/
theorem node2984_first : firstCheck 2984 node2984 = true := by
  cega

/-- The fields `13` to `24` of the node `2984` pass. -/
theorem node2984_second : fieldsCheck 13 12 2984 node2984 = true := by
  cega

/-- The stored value of the node `2985`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2985 : ℕ :=
  consChunk 288 0x8000000000002dd5379a07998000000000003bfdf54d06d17fffffffffffcf928abcb44c <|
  consChunk 288 0x800000000000104bcb917a587fffffffffffe4c2deadb3227fffffffffffe9d94c3d37a2 <|
  consChunk 288 0x7ffffffffffff317b5fcb42f80000000000002ec29173de77ffffffffffff1795f14e0f9 <|
  consChunk 288 0x7ffffffffffffdd9274b36e87ffffffffffff42817d41dd780000000000005a9befab781 <|
  consChunk 288 0x7ffffffffffff7beea5d028a7ffffffffffffdfe2ecc85328000000000000374278c8a20 <|
  consChunk 288 0x800000000000001fa3caa7fe80000000000001d289dd95b680000000000002d36b4ff57c <|
  consChunk 288 0x7ffffffffffffc4005d15e2280000000000006285e80a6967fffffffffffff5eca4ebf77 <|
  consChunk 288 0x7ffffffffffffc61e32cd50180000000000000eec3f388967fffffffffffff67de7d0e81 <|
  consChunk 288 0x800000007cc01f57ff68068f80000000348a44bf4fad5a4b7fffffffffffffe8d7878485 <|
  consChunk 288 0x80000000121a39a5c0e08cf08000000013210afed73b10528000000030b4789303d4b39e <|
  consChunk 288 0x80000000009e8ce18d7fe38180000000065e4f141fd6424e8000000008074a87efea14d7 <|
  consChunk 288 0x8000000001a1d86f78bbbbc380000000022467aa0055675f800000000365bd94d9d87b7e <|
  consChunk 288 0x80000000003f8b05841379618000000000efcf81aa22a40d80000000001dafbfe440cf04 <|
  consChunk 288 0x80000000005a69187b8400d880000000001d2901c187c1bd8000000000a359754badc911 <|
  consChunk 288 0x80000000004b2df44a465eb180000000001b0ede7906a9d280000000001ec8f764c4160b <|
  consChunk 288 0x80000000000bf5eab394099080000000002f7acd3ce35a1d800000000029165ad768ba04 <|
  consChunk 288 0x800000000000065a815fd6a080000000000a058d0d910bcd8000000000216678789a0c54 <|
  0x800000000004d4cf9c36b90780000000000505cd0ebc4d528000000000000001d6221cc2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2985` pass. -/
theorem node2985_first : firstCheck 2985 node2985 = true := by
  cega

/-- The fields `13` to `24` of the node `2985` pass. -/
theorem node2985_second : fieldsCheck 13 12 2985 node2985 = true := by
  cega

/-- The stored value of the node `2986`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2986 : ℕ :=
  consChunk 288 0x800000000000301bb34fb7638000000000003f97e4efcd467fffffffffffcd4ff7f5824f <|
  consChunk 288 0x8000000000001155590471717fffffffffffe371e8766d537fffffffffffe867c2f14eb8 <|
  consChunk 288 0x7ffffffffffff25ad96316a5800000000000033ee48a50487ffffffffffff0cfc4b06f74 <|
  consChunk 288 0x7ffffffffffffdeffa1b5fc47ffffffffffff395b1c1663480000000000005f7f3bd2a22 <|
  consChunk 288 0x7ffffffffffff751625f06f17ffffffffffffdd64faaf344800000000000038ff9b3bff9 <|
  consChunk 288 0x800000000000002dcd4ea10980000000000001f8f76bdcec80000000000002de54bf5b19 <|
  consChunk 288 0x7ffffffffffffc25a360e64d8000000000000675451de1367fffffffffffff4cfcf92c12 <|
  consChunk 288 0x7ffffffffffffc3729d63df680000000000000e4242ba0f37fffffffffffff56b58ddfbb <|
  consChunk 288 0x8000000081b95d7efdec87b480000000369283d6179d89567fffffffffffffd8f36dfc61 <|
  consChunk 288 0x8000000012d5d7fbee8229718000000013d9cc85ddffbc398000000032a722dc9270af77 <|
  consChunk 288 0x8000000000a4834708be48c880000000069dbae8c7b7dc9880000000085777206eb632ec <|
  consChunk 288 0x8000000001b3d7d067160cc6800000000238e450569304188000000003895208a1dc4a38 <|
  consChunk 288 0x800000000041eff498b709198000000000f805ed1c28772e80000000001dc21c1362c6ae <|
  consChunk 288 0x80000000005da2685f85828680000000001deee70fd9aaad8000000000ab3752e87da336 <|
  consChunk 288 0x80000000004f0b229b2e985b80000000001bee909a3ae6cb80000000001f9d5d393fb08f <|
  consChunk 288 0x80000000000c1d2d5118c0ea800000000030f084b494129780000000002a842980d7ccb8 <|
  consChunk 288 0x800000000000069b65e0ded680000000000a23675799594c800000000022fd4e9e374343 <|
  0x800000000004f033b5293f9c80000000000521cc577c1ffc8000000000000001e125e0d7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2986` pass. -/
theorem node2986_first : firstCheck 2986 node2986 = true := by
  cega

/-- The fields `13` to `24` of the node `2986` pass. -/
theorem node2986_second : fieldsCheck 13 12 2986 node2986 = true := by
  cega

/-- The stored value of the node `2987`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2987 : ℕ :=
  consChunk 288 0x8000000000003278e573df2f800000000000435a46c9fcfb7fffffffffffcaf8bf6898c9 <|
  consChunk 288 0x800000000000126ba541e4947fffffffffffe214987363977fffffffffffe6e4de245f82 <|
  consChunk 288 0x7ffffffffffff19554641988800000000000039694b7caf07ffffffffffff020c09604ad <|
  consChunk 288 0x7ffffffffffffe09f166b7e67ffffffffffff2fd77e07bfb8000000000000648daffbf6b <|
  consChunk 288 0x7ffffffffffff6df29f0b3157ffffffffffffdac4cf2b20280000000000003ab9e6bd1f5 <|
  consChunk 288 0x800000000000003d6be2a70c800000000000022181f8487980000000000002e856161fe3 <|
  consChunk 288 0x7ffffffffffffc0b79e8b65480000000000006c5205e77007fffffffffffff3a15c83f64 <|
  consChunk 288 0x7ffffffffffffc0b0d3797d280000000000000d7b334b3c37fffffffffffff44743a4ee1 <|
  consChunk 288 0x8000000086f372547218ed608000000038b5e3c8fcade1377fffffffffffffc76ba291ff <|
  consChunk 288 0x80000000139a7c4d160b469f80000000149bb0305230207e8000000034b148954755fe4e <|
  consChunk 288 0x8000000000aad64bb03ba6fd8000000006e018dfd74bdf128000000008aba7cd25649249 <|
  consChunk 288 0x8000000001c6b38a88904ef080000000024e5667555af4a48000000003aeaeb44491e6e1 <|
  consChunk 288 0x80000000004474cd48b335e5800000000100933b167bf77b80000000001dd3768faa2b64 <|
  consChunk 288 0x80000000006104588114514880000000001eb82e4c4c6eaa8000000000b37e765dbfda39 <|
  consChunk 288 0x8000000000531ab025d7ed2080000000001cd923d8616bf18000000000207943247d0ef6 <|
  consChunk 288 0x80000000000c429f0d3a73cc8000000000327698f1f9f68980000000002bfa65c59b6dc5 <|
  consChunk 288 0x80000000000006df4afa675780000000000a409aac08c4de800000000024a7aba424e2a6 <|
  0x8000000000050c415bd8dc5d8000000000053e6a984c15c48000000000000001ec809461

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2987` pass. -/
theorem node2987_first : firstCheck 2987 node2987 = true := by
  cega

/-- The fields `13` to `24` of the node `2987` pass. -/
theorem node2987_second : fieldsCheck 13 12 2987 node2987 = true := by
  cega

/-- The stored value of the node `2988`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2988 : ℕ :=
  consChunk 288 0x80000000000034ed1a218a278000000000004745ea8d985c7fffffffffffc88cf3df17e9 <|
  consChunk 288 0x800000000000138f1bc653fa7fffffffffffe0aae2d490c87fffffffffffe5501e3658fb <|
  consChunk 288 0x7ffffffffffff0c6e30839b780000000000003f376d7bc0b7fffffffffffef6c69b28ab7 <|
  consChunk 288 0x7ffffffffffffe27546f49ad7ffffffffffff25f4e1d2a63800000000000069c6c02014b <|
  consChunk 288 0x7ffffffffffff6682278a60c7ffffffffffffd80112ae15a80000000000003c6ecb83215 <|
  consChunk 288 0x800000000000004e9f5ac17e800000000000024c3fa41d0980000000000002f14682ad0c <|
  consChunk 288 0x7ffffffffffffbf1adca98d08000000000000717f9afe1c77fffffffffffff26070bf4ea <|
  consChunk 288 0x7ffffffffffffbdd914f567480000000000000c943c836e47fffffffffffff310bc7e573 <|
  consChunk 288 0x800000008c720bf64eacf8c2800000003af607bbaae473fa7fffffffffffffb41d27663e <|
  consChunk 288 0x8000000014689e7433229a54800000001567342bd7c448ef8000000036d414c74551197b <|
  consChunk 288 0x8000000000b18c278f7d1bf18000000007258f20be25a5ab800000000904135a6c6cde88 <|
  consChunk 288 0x8000000001da75b9af4b22c6800000000264cac47d9768568000000003d5eb37b011edbb <|
  consChunk 288 0x8000000000471b80a4ce43028000000001097b93353fbb4080000000001de439413f8cd2 <|
  consChunk 288 0x800000000064914cbbe2b30380000000001f84d3324a972e8000000000bc33f65f70415a <|
  consChunk 288 0x8000000000575ec1a555417080000000001dcf487c5cd6348000000000215d0b16ed796d <|
  consChunk 288 0x80000000000c66331f8b8ca18000000000340dfe2a57025f80000000002d78ea7f1ef010 <|
  consChunk 288 0x80000000000007265679783280000000000a5d3c21b4493a800000000026665873e45eae <|
  0x80000000000528f8f90c8c6f8000000000055ba6e83cc27c8000000000000001f835597d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2988` pass. -/
theorem node2988_first : firstCheck 2988 node2988 = true := by
  cega

/-- The fields `13` to `24` of the node `2988` pass. -/
theorem node2988_second : fieldsCheck 13 12 2988 node2988 = true := by
  cega

/-- The stored value of the node `2989`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2989 : ℕ :=
  consChunk 288 0x800000000000377880ffa3cf8000000000004b5b74e8977c7fffffffffffc60cd3ed8cc8 <|
  consChunk 288 0x80000000000014c0220bf9d17fffffffffffdf34d0e579af7fffffffffffe3a90f42eba2 <|
  consChunk 288 0x7fffffffffffefef461c1f798000000000000455c8db63c77fffffffffffeeb2e548c457 <|
  consChunk 288 0x7ffffffffffffe486fc338707ffffffffffff1bb1e26e4b880000000000006f296d7b2d8 <|
  consChunk 288 0x7ffffffffffff5ec30bc5ac67ffffffffffffd51875d3cb980000000000003e1b4bfae44 <|
  consChunk 288 0x80000000000000618a5b10ca800000000000027945f7cf2e80000000000002f8f8922ff9 <|
  consChunk 288 0x7ffffffffffffbd8685b709c800000000000076dd6dc74f37fffffffffffff10c307dcc1 <|
  consChunk 288 0x7ffffffffffffbaebd117e5a80000000000000b8a4ceb6017fffffffffffff1c6d6ccbf6 <|
  consChunk 288 0x8000000092391419b7b019ae800000003d54b0fff1fae59c7fffffffffffff9ee2815754 <|
  consChunk 288 0x800000001540bdac4a8ee3ee80000000163cdea82396a723800000003910c2b8816b0c01 <|
  consChunk 288 0x8000000000b8ab8b31e84b0880000000076e46673411d2c9800000000960f408354f6f50 <|
  consChunk 288 0x8000000001ef28f679228b0880000000027c4f3fca9135578000000003ff20a7410ea695 <|
  consChunk 288 0x800000000049e61e95d710f6800000000112c37ca629815680000000001df4f0d2931da7 <|
  consChunk 288 0x8000000000684bd987c6fed480000000002054d37ac3e8a18000000000c55d257e108c81 <|
  consChunk 288 0x80000000005bd98ca801a7e180000000001ed1bb038fc06e80000000002249263e5e2e0a <|
  consChunk 288 0x80000000000c87e4507151b0800000000035b7be7583c8e180000000002eff8c6f9bb32d <|
  consChunk 288 0x8000000000000770afafdeb880000000000a79689437b2688000000000283a239bd896d9 <|
  0x800000000005465a322004b4800000000005797f7874aa44800000000000000204476b71

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2989` pass. -/
theorem node2989_first : firstCheck 2989 node2989 = true := by
  cega

/-- The fields `13` to `24` of the node `2989` pass. -/
theorem node2989_second : fieldsCheck 13 12 2989 node2989 = true := by
  cega

/-- The stored value of the node `2990`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2990 : ℕ :=
  consChunk 288 0x8000000000003a1b266588d98000000000004f9b544fab607fffffffffffc378d32fecf8 <|
  consChunk 288 0x80000000000015ff14efd7787fffffffffffddb285c18c3d7fffffffffffe1ef4d1bee14 <|
  consChunk 288 0x7fffffffffffef0e451a5fd980000000000004bdc8c196897fffffffffffedf469d30b22 <|
  consChunk 288 0x7ffffffffffffe6d956325157ffffffffffff110d90dc3e1800000000000074b42d814c6 <|
  consChunk 288 0x7ffffffffffff56b3df4b24e7ffffffffffffd209b6a5d1080000000000003fbbeb3fdbf <|
  consChunk 288 0x800000000000007652b210fa80000000000002a8a968778680000000000002ff39ca3a5f <|
  consChunk 288 0x7ffffffffffffbbfd863bc3380000000000007c6b935beeb7ffffffffffffefa3c154147 <|
  consChunk 288 0x7ffffffffffffb7e9ae6b13580000000000000a5a10a109d7fffffffffffff068a945f2d <|
  consChunk 288 0x80000000984cb4dc1320e0a8800000003fd3c1acaee00d3f7fffffffffffff8793995f95 <|
  consChunk 288 0x80000000162361339a5ce1ce80000000171d3e8e9a350742800000003b689ee7e57d19d6 <|
  consChunk 288 0x8000000000c03ba9761642bf8000000007ba6a526b64570d8000000009c287d34b7e2aac <|
  consChunk 288 0x800000000204d85ce2ee79e4800000000294f2d900b1e32d80000000042a69a8f95b31e7 <|
  consChunk 288 0x80000000004cd6d750c6fea980000000011c6fef354a3b5a80000000001e0653a411f11c <|
  consChunk 288 0x80000000006c36c927f6074e80000000002128302b6970458000000000ceff94d7715b7b <|
  consChunk 288 0x8000000000608d5866c93ebb80000000001fe144d5be9aee8000000000233e184aecedfe <|
  consChunk 288 0x80000000000ca7b67600d84180000000003774fc7705b4588000000000308e1aee975b49 <|
  consChunk 288 0x80000000000007be7f6d112b80000000000a954587348c8480000000002a23e1c87ebd0a <|
  0x8000000000056463ed61ff6080000000000597f19260593a800000000000000210ba1e34

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2990` pass. -/
theorem node2990_first : firstCheck 2990 node2990 = true := by
  cega

/-- The fields `13` to `24` of the node `2990` pass. -/
theorem node2990_second : fieldsCheck 13 12 2990 node2990 = true := by
  cega

/-- The stored value of the node `2991`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2991 : ℕ :=
  consChunk 288 0x8000000000003cd4eb96fc538000000000005405b41cfe937fffffffffffc0d1a4c81de9 <|
  consChunk 288 0x800000000000174c45ca3b9a7fffffffffffdc24439842597fffffffffffe02287c3da7d <|
  consChunk 288 0x7fffffffffffee23b046741e800000000000052bb3d2d5577fffffffffffed31422bef8a <|
  consChunk 288 0x7ffffffffffffe971cef586a7ffffffffffff0607905c2ed80000000000007a64cf05624 <|
  consChunk 288 0x7ffffffffffff4e538faa5967ffffffffffffced3a715a348000000000000414c9aa9353 <|
  consChunk 288 0x800000000000008d21ae3abd80000000000002da7cce7f4e8000000000000303d2322a25 <|
  consChunk 288 0x7ffffffffffffba832b311a080000000000008229cadf2f17ffffffffffffee264cf9af5 <|
  consChunk 288 0x7ffffffffffffb4d3939499c800000000000008ffec3aa987ffffffffffffeef552c45fe <|
  consChunk 288 0x800000009eb15d29ba7829228000000042753f289c63bb197fffffffffffff6e0597c7f8 <|
  consChunk 288 0x80000000171118c3068fde15800000001808ebf755b225e6800000003ddd07a58f5bc150 <|
  consChunk 288 0x8000000000c8443e8dcefef080000000080a299cabb69402800000000a291097d2ebe6ab <|
  consChunk 288 0x80000000021b8f8b1ec100168000000002aec5cfe390d650800000000457e27dfe70476e <|
  consChunk 288 0x80000000004feffd01ffcf0c800000000126865ee1cb734780000000001e1946ebf52266 <|
  consChunk 288 0x800000000070551efb5f0ec8800000000021feef66039b7a8000000000d921133c9f8618 <|
  consChunk 288 0x8000000000657c7d4063d59d800000000020febd200e463e8000000000243c794ca7fcfc <|
  consChunk 288 0x80000000000cc5b84273993e80000000003946f52293584e800000000032246105bf8839 <|
  consChunk 288 0x800000000000080feff239a680000000000ab1023e905aed80000000002c246dfdd89502 <|
  0x800000000005831418cbe8dd800000000005b9ee6c505ae280000000000000021d90ddb7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2991` pass. -/
theorem node2991_first : firstCheck 2991 node2991 = true := by
  cega

/-- The fields `13` to `24` of the node `2991` pass. -/
theorem node2991_second : fieldsCheck 13 12 2991 node2991 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
