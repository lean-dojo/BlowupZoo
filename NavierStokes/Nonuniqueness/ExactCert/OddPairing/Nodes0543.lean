/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0531
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4344` to `4351` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4344` to `4351`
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

* `node4344` to `node4351`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4344_first`, `_second` to `node4351_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4344`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4344 : ℕ :=
  consChunk 288 0x80000000000002a5f01da86a80000000000002da943f9e4f7ffffffffffffd41ed01a1ed <|
  consChunk 288 0x8000000000000168f2a9cbff7ffffffffffffe3fb4cbb1867ffffffffffffdd8bfa7a47f <|
  consChunk 288 0x7fffffffffffff303382ab028000000000000057987f33167ffffffffffffef4fd006472 <|
  consChunk 288 0x80000000000000420df3e22e7fffffffffffff8d8fa3e4ce800000000000009cdc0a757c <|
  consChunk 288 0x7fffffffffffffab08d927787fffffffffffffc4c72b9f5980000000000000591ec8fbb2 <|
  consChunk 288 0x7fffffffffffffe273530049800000000000004ec1c4501d800000000000000fdf950950 <|
  consChunk 288 0x7ffffffffffffff6e64aa17e800000000000002ff184f9547fffffffffffffcd708b2d7f <|
  consChunk 288 0x7fffffffffffffdde186d2607ffffffffffffffb5b0f632f7fffffffffffffd135457398 <|
  consChunk 288 0x80000006f9a57a1fb2ea9011800000078a868bf648c1b8ec8000000000000003a73f6df1 <|
  consChunk 288 0x800000015b176b666ae3eb3a800000026fded9d49062e58d80000004b9b75604dd1c3dac <|
  consChunk 288 0x800000000d636502532b56758000000077a13c85d3188b8a80000000d3d7c1782dd3f0af <|
  consChunk 288 0x800000001c417abdde6fa7ec800000003270ee7194564dc88000000051f60190c4d30886 <|
  consChunk 288 0x8000000009aa9c31bde1a82780000000102f7ddbc8604cb4800000000833703e2f70adee <|
  consChunk 288 0x80000000097f9cf40d0d503c8000000000619f0002853887800000000cf175f8d1b8251f <|
  consChunk 288 0x8000000003d216cb1a5cc90280000000034bc4cee7360112800000000195d1be7b2abf15 <|
  consChunk 288 0x80000000001349815b5db751800000000442f345b5bb3c2080000000002c9601d9e68091 <|
  consChunk 288 0x80000000000000002684796480000000000c7c03e978e0d08000000002cb10785951d231 <|
  0x8000000000083c4e54cf6c598000000000083c638ad12672800000000000000002e7add3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4344` pass. -/
theorem node4344_first : firstCheck 4344 node4344 = true := by
  cega

/-- The fields `13` to `24` of the node `4344` pass. -/
theorem node4344_second : fieldsCheck 13 12 4344 node4344 = true := by
  cega

/-- The stored value of the node `4345`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4345 : ℕ :=
  consChunk 288 0x80000000000002b0d1adb39780000000000002e834faee147ffffffffffffd339391d64b <|
  consChunk 288 0x800000000000016d0f42461a7ffffffffffffe3a5bfedd887ffffffffffffdd145beeb15 <|
  consChunk 288 0x7fffffffffffff2d803c55058000000000000058a87549417ffffffffffffef1dbd9328d <|
  consChunk 288 0x8000000000000042e452ba137fffffffffffff8bec588e37800000000000009f08e72079 <|
  consChunk 288 0x7fffffffffffffaa064679537fffffffffffffc3c3b24389800000000000005a51596ce7 <|
  consChunk 288 0x7fffffffffffffe218839c6a800000000000004f93fa2b268000000000000010015f26a0 <|
  consChunk 288 0x7ffffffffffffff6d31b30ad80000000000000307d6f750a7fffffffffffffcd02ec9138 <|
  consChunk 288 0x7fffffffffffffdd506dc96d7ffffffffffffffb4b999dc07fffffffffffffd095ad7a71 <|
  consChunk 288 0x80000006f5be1dd3f721a4338000000787f4d50e0b0273e08000000000000003bafbd1cb <|
  consChunk 288 0x80000001594107b0f48aeb91800000026ce906137c3c277080000004b577105bd2b48774 <|
  consChunk 288 0x800000000d5796ab8ce2ab3180000000772c62e9484cf29780000000d2cff9c376b0e139 <|
  consChunk 288 0x800000001c28d4f8ab36099080000000324cae01c2d6a6ae8000000051baef5e3d3be5b7 <|
  consChunk 288 0x8000000009a0a15a9b69285d80000000101a335d19d91bf480000000082a3306b514d5bc <|
  consChunk 288 0x80000000096df0e32760e30f800000000060b69110aae58a800000000cdbf365110f9b1c <|
  consChunk 288 0x8000000003cfb5dc363807028000000003464532454a3f498000000001943557e2d70c54 <|
  consChunk 288 0x8000000000131e07a8224fe28000000004421f65663b013b80000000002c88746d3baf33 <|
  consChunk 288 0x800000000000000026ae51be80000000000c9b99060582c08000000002cbb2b907606fc3 <|
  0x8000000000083c7b3102ab768000000000083c91c9ef4b14800000000000000002ea125e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4345` pass. -/
theorem node4345_first : firstCheck 4345 node4345 = true := by
  cega

/-- The fields `13` to `24` of the node `4345` pass. -/
theorem node4345_second : fieldsCheck 13 12 4345 node4345 = true := by
  cega

/-- The stored value of the node `4346`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4346 : ℕ :=
  consChunk 288 0x80000000000002bb9b7208eb80000000000002f5c0f45c637ffffffffffffd254a3e368b <|
  consChunk 288 0x800000000000017120f38b397ffffffffffffe351399d5b47ffffffffffffdc9e10ec92d <|
  consChunk 288 0x7fffffffffffff2ad16aeba18000000000000059b68b8fe37ffffffffffffeeec0f87048 <|
  consChunk 288 0x8000000000000043b7beb5f57fffffffffffff8a4d59e53580000000000000a13153f2d2 <|
  consChunk 288 0x7fffffffffffffa90712b7947fffffffffffffc2c2abd378800000000000005b8011f43d <|
  consChunk 288 0x7fffffffffffffe1bdcb44b680000000000000506376351b800000000000001021e54f1c <|
  consChunk 288 0x7ffffffffffffff6bffcb8518000000000000031092d098d7fffffffffffffcc96ab9882 <|
  consChunk 288 0x7fffffffffffffdcc02e435f7ffffffffffffffb3bb7a8f57fffffffffffffcff61cf714 <|
  consChunk 288 0x80000006f1cd02bd2fd8ad6e800000078558068a399827f68000000000000003cf513093 <|
  consChunk 288 0x80000001576c6b3c71ce4c668000000269f3a3cfb6d7973280000004b132887ee72c44dc <|
  consChunk 288 0x800000000d4bd6d108f2b9fd8000000076b8385722e7709980000000d1c9bb2b04e550f7 <|
  consChunk 288 0x800000001c0ff401a4199dd980000000322830abc0c9a2de80000000517fe08d5cb6d587 <|
  consChunk 288 0x8000000009969e4d63c54a2d800000001004ccc042ddf8c3800000000820e4a967b89f5d <|
  consChunk 288 0x80000000095c7a87c7fcc84c80000000005fcfb25608654d800000000cc683ce44b19981 <|
  consChunk 288 0x8000000003cd6ab6c31d9089800000000340dd9bfd4ed4fb800000000192b0ecbb15d62c <|
  consChunk 288 0x800000000012f2858261ada280000000044144141c09931080000000002c7a9e6132c152 <|
  consChunk 288 0x800000000000000026d9538580000000000cc108687ef2bf8000000002cc593bbefb2f35 <|
  0x8000000000083c9f4f14872d8000000000083cb74c270e6e800000000000000002ec7017

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4346` pass. -/
theorem node4346_first : firstCheck 4346 node4346 = true := by
  cega

/-- The fields `13` to `24` of the node `4346` pass. -/
theorem node4346_second : fieldsCheck 13 12 4346 node4346 = true := by
  cega

/-- The stored value of the node `4347`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4347 : ℕ :=
  consChunk 288 0x80000000000002c64cf4e65f8000000000000303379cc24f7ffffffffffffd171194170a <|
  consChunk 288 0x800000000000017527ad0d747ffffffffffffe2fdbbf45fd7ffffffffffffdc291de7139 <|
  consChunk 288 0x7fffffffffffff28272ea6ec800000000000005ac2ba4f5d7ffffffffffffeebac6fd207 <|
  consChunk 288 0x8000000000000044882d62c37fffffffffffff88b2c1e82580000000000000a3552b9ac2 <|
  consChunk 288 0x7fffffffffffffa80b37e4e27fffffffffffffc1c424943f800000000000005caaed4f6a <|
  consChunk 288 0x7fffffffffffffe1632391068000000000000051303f89c080000000000000104120081c <|
  consChunk 288 0x7ffffffffffffff6ace6eb59800000000000003194bb2c7f7fffffffffffffcc2bc2f365 <|
  consChunk 288 0x7fffffffffffffdc30e095a47ffffffffffffffb2b5fcc897fffffffffffffcf56a4f4ec <|
  consChunk 288 0x80000006edd20b6a8ae77c588000000782affa80c2039ada8000000000000003e4422414 <|
  consChunk 288 0x8000000155998b345b74b69b8000000266feaa816728da0b80000004ace9b07963796110 <|
  consChunk 288 0x800000000d40242d1ef07f08800000007644b2549d37773a80000000d0c4f909fbe6b8d9 <|
  consChunk 288 0x800000001bf6d57a990a172380000000320371aac60467be800000005144ccf32c6b7b0d <|
  consChunk 288 0x80000000098c9378e1ef343c800000000fef49c80fb141238000000008178472152ae4bb <|
  consChunk 288 0x80000000094b39ad8c10767e80000000005eeaaf24698146800000000cb127e0a0456f7a <|
  consChunk 288 0x8000000003cb32f5597c079180000000033b8dc80e5269c980000000019143e4b1816e94 <|
  consChunk 288 0x800000000012c757880801ae8000000004406100c2a34cc280000000002c6c59530fd4d4 <|
  consChunk 288 0x80000000000000002705874c80000000000cec8ed5fec3d28000000002cd041defb8b1ca <|
  0x8000000000083cba5b9bf4348000000000083cd3be0c257d800000000000000002eec6e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4347` pass. -/
theorem node4347_first : firstCheck 4347 node4347 = true := by
  cega

/-- The fields `13` to `24` of the node `4347` pass. -/
theorem node4347_second : fieldsCheck 13 12 4347 node4347 = true := by
  cega

/-- The stored value of the node `4348`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4348 : ℕ :=
  consChunk 288 0x80000000000002d0e57e0ce98000000000000310981e495d7ffffffffffffd08ea64ede8 <|
  consChunk 288 0x80000000000001792331424a7ffffffffffffe2ab4c38c387ffffffffffffdbb58ad8144 <|
  consChunk 288 0x7fffffffffffff2581c9f4b0800000000000005bccec7a127ffffffffffffee89e77516e <|
  consChunk 288 0x80000000000000455587695b7fffffffffffff871cc00d1c80000000000000a5742c6733 <|
  consChunk 288 0x7fffffffffffffa712bf91a07fffffffffffffc0c82c149f800000000000005dd1d4cc12 <|
  consChunk 288 0x7fffffffffffffe1089071cb8000000000000051fa51e57580000000000000105f0bc380 <|
  consChunk 288 0x7ffffffffffffff699ce9b038000000000000032200b31f27fffffffffffffcbc2316084 <|
  consChunk 288 0x7fffffffffffffdba2a359b17ffffffffffffffb1a8546b97fffffffffffffceb7603762 <|
  consChunk 288 0x80000006e9cccd066f070717800000077ffc4241289d99c88000000000000003f9d33f05 <|
  consChunk 288 0x8000000153c83f8cb24fb4da800000026409e62aac13599c80000004a89c387d6dd787d5 <|
  consChunk 288 0x800000000d347c269a3807ab8000000075d1bab7d19b2a1c80000000cfc1930ab1438497 <|
  consChunk 288 0x800000001bdd73132526d6b58000000031de66292ff376f8800000005109a3f49b74df38 <|
  consChunk 288 0x800000000982812bcda70ec7800000000fd9a777e4e3fa9c80000000080e103cdc826f1f <|
  consChunk 288 0x80000000093a2cfc1b0396e280000000005e07eefa2dcef8800000000c9bde188e454c3e <|
  consChunk 288 0x8000000003c90bae61147e19800000000336554d50e1314e80000000018fed27a7534949 <|
  consChunk 288 0x8000000000129cea2e58308380000000043f758e74a9c1b180000000002c5d883c86905d <|
  consChunk 288 0x80000000000000002732f5c780000000000d1e6b63b3295f8000000002cdb32dcee752f6 <|
  0x8000000000083ccbe8ea007b8000000000083ce6b1ec4e74800000000000000002f116ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4348` pass. -/
theorem node4348_first : firstCheck 4348 node4348 = true := by
  cega

/-- The fields `13` to `24` of the node `4348` pass. -/
theorem node4348_second : fieldsCheck 13 12 4348 node4348 = true := by
  cega

/-- The stored value of the node `4349`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4349 : ℕ :=
  consChunk 288 0x80000000000002db641eb319800000000000031de168f3967ffffffffffffcfad5ba50b0 <|
  consChunk 288 0x800000000000017d131de6f47ffffffffffffe259f2395307ffffffffffffdb43629bafd <|
  consChunk 288 0x7fffffffffffff22e19b2347800000000000005cd50221f77ffffffffffffee59766286e <|
  consChunk 288 0x80000000000000461fab27977fffffffffffff858b95058b80000000000000a78dfdb08a <|
  consChunk 288 0x7fffffffffffffa61dbfd2f47fffffffffffffbfced4b4ab800000000000005ef4a3cb62 <|
  consChunk 288 0x7fffffffffffffe0ae1e3cb68000000000000052c19fac5580000000000000107ba7ffde <|
  consChunk 288 0x7ffffffffffffff686a669aa8000000000000032ab04695d7fffffffffffffcb59f92093 <|
  consChunk 288 0x7fffffffffffffdb159a4a707ffffffffffffffb091919bc7fffffffffffffce18719d14 <|
  consChunk 288 0x80000006e5bcae3b680f2b4e800000077d3c43f0ed08d1a08000000000000004100a66f3 <|
  consChunk 288 0x8000000151f84dd2d05354d380000002611507a80aa2fcf780000004a449a854a4b9a9df <|
  consChunk 288 0x800000000d28db53bd033c9880000000755f3421fe66daf180000000cebf5c8584e731e9 <|
  consChunk 288 0x800000001bc3c41892c630aa8000000031b8ffa35a9f65c08000000050ce4fd6eedf7a0b <|
  consChunk 288 0x8000000009786794b31b4503800000000fc3e132419355ea8000000008048507afd82139 <|
  consChunk 288 0x8000000009295261813a81fb80000000005d27e6741c7a41800000000c86a3a7d8b30989 <|
  consChunk 288 0x8000000003c6f1b2a6b905d580000000033133a1313baf8c80000000018eab56f5254001 <|
  consChunk 288 0x80000000001273b62a9f933e80000000043e80f141d551b680000000002c4e1822512468 <|
  consChunk 288 0x80000000000000002761a7c980000000000d56daa8e48cd48000000002ce65f9e7b30788 <|
  0x8000000000083cd3892633a68000000000083cefb9ebb76e800000000000000002f35f5a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4349` pass. -/
theorem node4349_first : firstCheck 4349 node4349 = true := by
  cega

/-- The fields `13` to `24` of the node `4349` pass. -/
theorem node4349_second : fieldsCheck 13 12 4349 node4349 = true := by
  cega

/-- The stored value of the node `4350`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4350 : ℕ :=
  consChunk 288 0x80000000000002e5c7c990b1800000000000032b124bf0597ffffffffffffcecd4bda50a <|
  consChunk 288 0x8000000000000180f6fc5f687ffffffffffffe209b72ab787ffffffffffffdad2b1a6cf7 <|
  consChunk 288 0x7fffffffffffff2047100751800000000000005ddad548437ffffffffffffee297a502dc <|
  consChunk 288 0x8000000000000046e671ab387fffffffffffff83ff8a979080000000000000a9a23a4ea7 <|
  consChunk 288 0x7fffffffffffffa52c5561cb7fffffffffffffbed8328bb98000000000000060132e81db <|
  consChunk 288 0x7fffffffffffffe053de000f80000000000000538615facf800000000000001096f5c2ed <|
  consChunk 288 0x7ffffffffffffff6735fece480000000000000333588359c7fffffffffffffcaf31ea841 <|
  consChunk 288 0x7fffffffffffffda89ebef2a7ffffffffffffffaf70b62fb7fffffffffffffcd7a00e26d <|
  consChunk 288 0x80000006e1a1101960672c6c800000077a6f617535faed64800000000000000426edbd8a <|
  consChunk 288 0x80000001502977d96d7d53dc800000025e1fbabda49922bc800000049ff1817339b3a11c <|
  consChunk 288 0x800000000d1d3e29fdb494b58000000074ed00021d50dba280000000cdbe2674f7a903a2 <|
  consChunk 288 0x800000001ba9bf8da6933df38000000031932f1c2aea5058800000005092ba2f4bfa23d0 <|
  consChunk 288 0x80000000096e46c8b9c05858800000000fadf2327ed163808000000007fadfb526b7176b <|
  consChunk 288 0x800000000918a79ee55e77a980000000005c4b056c771220800000000c71759da0936f5e <|
  consChunk 288 0x8000000003c4e1da37ec58c580000000032c282274878c5e80000000018d7d10d914e177 <|
  consChunk 288 0x8000000000124c3adb3449c780000000043d8259a569943180000000002c3dff3b5b3430 <|
  consChunk 288 0x80000000000000002791a64f80000000000d9610d9acfb3a8000000002cf1beb0516ef3c <|
  0x8000000000083cd0e79308dc8000000000083cee81497ff8800000000000000002f5a0cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4350` pass. -/
theorem node4350_first : firstCheck 4350 node4350 = true := by
  cega

/-- The fields `13` to `24` of the node `4350` pass. -/
theorem node4350_second : fieldsCheck 13 12 4350 node4350 = true := by
  cega

/-- The stored value of the node `4351`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4351 : ℕ :=
  consChunk 288 0x80000000000002f00f71b901800000000000033829962bd97ffffffffffffcdee898dd10 <|
  consChunk 288 0x8000000000000184ce56935f7ffffffffffffe1baa433a657ffffffffffffda638461581 <|
  consChunk 288 0x7fffffffffffff1db29655b4800000000000005ede3ff7507ffffffffffffedf9f9c72cf <|
  consChunk 288 0x8000000000000047a9b4f5317fffffffffffff8278e9591580000000000000abb07dcdfc <|
  consChunk 288 0x7fffffffffffffa43e9c303c7fffffffffffffbde459e9a280000000000000612d4a749b <|
  consChunk 288 0x7fffffffffffffdff9e0ef16800000000000005447a1d8e98000000000000010b0f5c676 <|
  consChunk 288 0x7ffffffffffffff65fecfeb58000000000000033bf7738347fffffffffffffca8da6d95a <|
  consChunk 288 0x7fffffffffffffd9ffbe93817ffffffffffffffae44cf1617fffffffffffffccdc3677c3 <|
  consChunk 288 0x80000006dd7977ff6c1489e8800000077795201d3ce8f1cc80000000000000043e82562e <|
  consChunk 288 0x800000014e5b8b05bad981c0800000025b29bd0871c0835a800000049b93623149f84181 <|
  consChunk 288 0x800000000d11a1b3f1d3f06280000000747b04cdf5b0c96b80000000ccbdc9ce835d0a37 <|
  consChunk 288 0x800000001b8f5e54e95156f980000000316ce86ff0f870d9800000005056d078db8bca52 <|
  consChunk 288 0x8000000009641ecfc5a2a7d8800000000f97d70e5bbf0cde8000000007f11dd5d20ee0cf <|
  consChunk 288 0x8000000009082ad88a2ce8c580000000005b71a60e2b9f84800000000c5c520f6ed084f6 <|
  consChunk 288 0x8000000003c2d94f2027786e8000000003273228a6353f9580000000018c612f22032452 <|
  consChunk 288 0x80000000001226f7e6d6f1e780000000043c79252484caa480000000002c2d3ad1012b67 <|
  consChunk 288 0x800000000000000027c2fa7c80000000000ddc34188b7cdf8000000002cfd462b3558606 <|
  0x8000000000083cc3dd0b0ad98000000000083ce2e0dcdc54800000000000000002f7daf4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4351` pass. -/
theorem node4351_first : firstCheck 4351 node4351 = true := by
  cega

/-- The fields `13` to `24` of the node `4351` pass. -/
theorem node4351_second : fieldsCheck 13 12 4351 node4351 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
