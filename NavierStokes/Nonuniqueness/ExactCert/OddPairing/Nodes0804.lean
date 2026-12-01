/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0792
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6432` to `6439` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6432` to `6439`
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

* `node6432` to `node6439`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6432_first`, `_second` to `node6439_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6432`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6432 : ℕ :=
  consChunk 288 0x7ffffffffffffffe6761fd5f7ffffffffffffffd05568958800000000000000073eb1633 <|
  consChunk 288 0x7fffffffffffffff239126428000000000000000ec3390db8000000000000001578b7204 <|
  consChunk 288 0x800000000000000084eee8837fffffffffffffffbb14b7c980000000000000008bdb48d6 <|
  consChunk 288 0x7fffffffffffffffdf15470880000000000000004ff2e1e67fffffffffffffffa7a3ce33 <|
  consChunk 288 0x8000000000000000359667b18000000000000000261d0ed67fffffffffffffffcec44924 <|
  consChunk 288 0x80000000000000000fa9770c7fffffffffffffffd884cad57ffffffffffffffff978740f <|
  consChunk 288 0x8000000000000000077c88437fffffffffffffffe0cb4c1880000000000000001c291ae3 <|
  consChunk 288 0x8000000000000000174cd05780000000000000000404236c80000000000000001c331b76 <|
  consChunk 288 0x80000000000596d737f8c24180000000000045eafc3dbab47fffffffffffffffff3a5b12 <|
  consChunk 288 0x80000000000081ecd5d681d88000000000010f7f5700bb888000000000016f18df6f730f <|
  consChunk 288 0x8000000000000b560ab0cb9d8000000000002d8d958375ed8000000000006d8bbe2a11ef <|
  consChunk 288 0x8000000000000e28037ad289800000000000125f52b00e3f80000000000027bb3b0f81e5 <|
  consChunk 288 0x800000000000035c1757d03e80000000000005ab834a0770800000000000029ff4633c62 <|
  consChunk 288 0x80000000000003ac49caadfe8000000000000016dc8c144e800000000000066639dba5a9 <|
  consChunk 288 0x800000000000023178f7f1c080000000000001ce2dae5330800000000000009174580ef1 <|
  consChunk 288 0x800000000000000a2f6b5ffd80000000000001daf7bceedc800000000000001fb0664ca2 <|
  consChunk 288 0x800000000000000007d6cc9d800000000000000059cbe03c800000000000013a305e15aa <|
  0x80000000000046a2de61601280000000000008e72b63bdf18000000000000000281bae15

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6432` pass. -/
theorem node6432_first : firstCheck 6432 node6432 = true := by
  cega

/-- The fields `13` to `24` of the node `6432` pass. -/
theorem node6432_second : fieldsCheck 13 12 6432 node6432 = true := by
  cega

/-- The stored value of the node `6433`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6433 : ℕ :=
  consChunk 288 0x7ffffffffffffffe60bf71007ffffffffffffffcf8cb43af800000000000000075eb0952 <|
  consChunk 288 0x7fffffffffffffff2009677c8000000000000000effaca0f80000000000000015d1caeff <|
  consChunk 288 0x80000000000000008705ae087fffffffffffffffb9f6e73c80000000000000008e0b676c <|
  consChunk 288 0x7fffffffffffffffde972f6980000000000000005130cca27fffffffffffffffa648ad69 <|
  consChunk 288 0x8000000000000000366a9d3c800000000000000026c152d07fffffffffffffffce07d72e <|
  consChunk 288 0x80000000000000000fddf7fb7fffffffffffffffd7e5cae67ffffffffffffffff9542b90 <|
  consChunk 288 0x800000000000000007a482577fffffffffffffffe0515bc180000000000000001ca244a0 <|
  consChunk 288 0x800000000000000017adbe758000000000000000041cca1f80000000000000001ca4d638 <|
  consChunk 288 0x800000000005aded9b42c5d6800000000000471f0e152dec7fffffffffffffffff310fce <|
  consChunk 288 0x80000000000083eaf9500e9e80000000000113c00f6f719280000000000174e2838ea4e1 <|
  consChunk 288 0x8000000000000b832817872a8000000000002e3929dff4818000000000006f3842d7b577 <|
  consChunk 288 0x8000000000000e5bfbd632b280000000000012a1c6dfdf9e8000000000002850e41f3321 <|
  consChunk 288 0x800000000000036a9d01870b80000000000005bf11e4b50f80000000000002a8e707e057 <|
  consChunk 288 0x80000000000003ba3e94f82e800000000000001779509b09800000000000067d7127de4d <|
  consChunk 288 0x800000000000023932d6a84b80000000000001d5fa8efaa38000000000000092ece3ddb0 <|
  consChunk 288 0x800000000000000a7d5dc23180000000000001e20e8758f9800000000000002076632811 <|
  consChunk 288 0x800000000000000007f91c5b80000000000000006043a8a2800000000000013f1e7ef637 <|
  0x80000000000046eee5978b6480000000000008fa5d11c24c8000000000000000281c89ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6433` pass. -/
theorem node6433_first : firstCheck 6433 node6433 = true := by
  cega

/-- The fields `13` to `24` of the node `6433` pass. -/
theorem node6433_second : fieldsCheck 13 12 6433 node6433 = true := by
  cega

/-- The stored value of the node `6434`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6434 : ℕ :=
  consChunk 288 0x7ffffffffffffffe5a07ea3a7ffffffffffffffcec149904800000000000000077efa99f <|
  consChunk 288 0x7fffffffffffffff1c779aca8000000000000000f3ccc189800000000000000162bf4333 <|
  consChunk 288 0x800000000000000089218d2a7fffffffffffffffb8d5d4a880000000000000009040bd9f <|
  consChunk 288 0x7fffffffffffffffde1877b08000000000000000527166007fffffffffffffffa4eaf2c8 <|
  consChunk 288 0x8000000000000000374080fd800000000000000027681efb7fffffffffffffffcd4a63f4 <|
  consChunk 288 0x8000000000000000101216f77fffffffffffffffd7453fa77ffffffffffffffff92ea8fc <|
  consChunk 288 0x800000000000000007cdb5c07fffffffffffffffdfd69c8180000000000000001d1d4ced <|
  consChunk 288 0x8000000000000000180fe033800000000000000004366c5980000000000000001d17b1d3 <|
  consChunk 288 0x800000000005c54a73e85c1e8000000000004856d8cdb39f7fffffffffffffffff271e56 <|
  consChunk 288 0x80000000000085eca399f433800000000001180a9217a7988000000000017aba09e31f5b <|
  consChunk 288 0x8000000000000bb09d20c4668000000000002ee54584d7d380000000000070e7a4cdfe42 <|
  consChunk 288 0x8000000000000e8ffd52e56e80000000000012e42cec0f7a80000000000028e70824eec0 <|
  consChunk 288 0x80000000000003795ce945c880000000000005d2843ac34c80000000000002b1cb5f56de <|
  consChunk 288 0x80000000000003c84161b4b880000000000000181e66c8518000000000000694a5c08ea0 <|
  consChunk 288 0x8000000000000240e635b4c480000000000001dde6b9fbfd800000000000009456f63287 <|
  consChunk 288 0x800000000000000ad01e8b8180000000000001e92d309fe98000000000000021451f62ed <|
  consChunk 288 0x8000000000000000081bf451800000000000000067ba5d508000000000000144182548dd <|
  0x800000000000473aeb1e942b800000000000090da213b94f8000000000000000281da4c1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6434` pass. -/
theorem node6434_first : firstCheck 6434 node6434 = true := by
  cega

/-- The fields `13` to `24` of the node `6434` pass. -/
theorem node6434_second : fieldsCheck 13 12 6434 node6434 = true := by
  cega

/-- The stored value of the node `6435`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6435 : ℕ :=
  consChunk 288 0x7ffffffffffffffe532e712b7ffffffffffffffcdf24ffc680000000000000007a052076 <|
  consChunk 288 0x7fffffffffffffff18d18d1f8000000000000000f7b4391e8000000000000001687edd5c <|
  consChunk 288 0x80000000000000008b4afa547fffffffffffffffb7ae4f128000000000000000928448dd <|
  consChunk 288 0x7fffffffffffffffdd95604d800000000000000053bab10b7fffffffffffffffa3833141 <|
  consChunk 288 0x8000000000000000381c74f680000000000000002811486b7fffffffffffffffcc86d086 <|
  consChunk 288 0x800000000000000010491e987fffffffffffffffd6a0c12b7ffffffffffffffff909e7dc <|
  consChunk 288 0x800000000000000007f662d27fffffffffffffffdf580f8880000000000000001d9a0f5c <|
  consChunk 288 0x80000000000000001873fe398000000000000000044f464680000000000000001d8d4e36 <|
  consChunk 288 0x800000000005dd1b97baa73b800000000000499bcc25651d7fffffffffffffffff1df9de <|
  consChunk 288 0x80000000000087fd013644f18000000000011c704fee48f380000000000180b604295543 <|
  consChunk 288 0x8000000000000bdf62b00c8a8000000000002f97729b3fd380000000000072a3959bad5e <|
  consChunk 288 0x8000000000000ec61621799380000000000013296ccb2b2d80000000000029827f8c6f31 <|
  consChunk 288 0x80000000000003884fa43f5e80000000000005e6f798be3580000000000002bb2ec5e5c9 <|
  consChunk 288 0x80000000000003d6be1a92298000000000000018bdc4455c80000000000006acd95f8041 <|
  consChunk 288 0x8000000000000248fa42ac2080000000000001e5edc856838000000000000095ec815a3e <|
  consChunk 288 0x800000000000000b1f58a07f80000000000001f087baa95080000000000000220e2e2d4f <|
  consChunk 288 0x8000000000000000083f567480000000000000006ee8d99e800000000000014931caf78b <|
  0x8000000000004786fa0ff4158000000000000920fd8fa0d08000000000000000281ef0a6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6435` pass. -/
theorem node6435_first : firstCheck 6435 node6435 = true := by
  cega

/-- The fields `13` to `24` of the node `6435` pass. -/
theorem node6435_second : fieldsCheck 13 12 6435 node6435 = true := by
  cega

/-- The stored value of the node `6436`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6436 : ℕ :=
  consChunk 288 0x7ffffffffffffffe4c277e557ffffffffffffffcd1f060f780000000000000007c36311b <|
  consChunk 288 0x7fffffffffffffff150e2e1d8000000000000000fbbac03c80000000000000016e65e240 <|
  consChunk 288 0x80000000000000008d8977e07fffffffffffffffb67d7ff0800000000000000094de05da <|
  consChunk 288 0x7fffffffffffffffdd0a964d8000000000000000551205147fffffffffffffffa20ad04d <|
  consChunk 288 0x800000000000000039025dbc800000000000000028bca9567fffffffffffffffcbb89081 <|
  consChunk 288 0x80000000000000001085fad97fffffffffffffffd5f62c627ffffffffffffffff8e7aa27 <|
  consChunk 288 0x8000000000000000081cfc547fffffffffffffffded30bfa80000000000000001e186bab <|
  consChunk 288 0x800000000000000018daca5280000000000000000465c73080000000000000001e071d03 <|
  consChunk 288 0x800000000005f589fe910a848000000000004af5da4f6d0b7fffffffffffffffff16ec3d <|
  consChunk 288 0x8000000000008a25f6bcf2e98000000000012100c54b350b80000000000186ea78b1888c <|
  consChunk 288 0x8000000000000c1054b7db0280000000000030549591bc0a8000000000007474a9d6e6f2 <|
  consChunk 288 0x8000000000000f0015fd0e3580000000000013741547d3148000000000002a279124a13e <|
  consChunk 288 0x80000000000003976e9634b780000000000005fd669316e480000000000002c58cc3ef8d <|
  consChunk 288 0x80000000000003e613f4c18380000000000000194a548fdf80000000000006c6eeb7f02a <|
  consChunk 288 0x8000000000000251c9713d7b80000000000001ee0bc3a2018000000000000097dfab99e4 <|
  consChunk 288 0x800000000000000b6331018780000000000001f84c02b6538000000000000022c451130d <|
  consChunk 288 0x8000000000000000086344bf8000000000000000745fb7b8800000000000014e7d71bb94 <|
  0x80000000000047d340398e7c80000000000009347bed14c5800000000000000028203722

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6436` pass. -/
theorem node6436_first : firstCheck 6436 node6436 = true := by
  cega

/-- The fields `13` to `24` of the node `6436` pass. -/
theorem node6436_second : fieldsCheck 13 12 6436 node6436 = true := by
  cega

/-- The stored value of the node `6437`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6437 : ℕ :=
  consChunk 288 0x7ffffffffffffffe44eb77017ffffffffffffffcc46ea2c680000000000000007e89dbc9 <|
  consChunk 288 0x7fffffffffffffff112789358000000000000000ffe69f2a8000000000000001747b2df3 <|
  consChunk 288 0x80000000000000008fe1f11b7fffffffffffffffb541891a80000000000000009753309b <|
  consChunk 288 0x7fffffffffffffffdc75eeed8000000000000000567ae19a7fffffffffffffffa07d7f27 <|
  consChunk 288 0x800000000000000039f4c7898000000000000000296a2b5f7fffffffffffffffcadcaaac <|
  consChunk 288 0x800000000000000010ca93787fffffffffffffffd5441ad07ffffffffffffffff8c913e0 <|
  consChunk 288 0x80000000000000000840803c7fffffffffffffffde45d4c880000000000000001e984e4a <|
  consChunk 288 0x80000000000000001944b91080000000000000000478eac880000000000000001e8610b6 <|
  consChunk 288 0x8000000000060eb0f7f73e368000000000004c69bf3d81837fffffffffffffffff12cc8e <|
  consChunk 288 0x8000000000008c6dfca6ebaf80000000000125c61f71f5478000000000018d648bfb2fa6 <|
  consChunk 288 0x8000000000000c4402b01be2800000000000311fdf36450e80000000000076607df6e62a <|
  consChunk 288 0x8000000000000f3f2ab9fc6580000000000013c5cfd186ba8000000000002ad90658d606 <|
  consChunk 288 0x80000000000003a6b5906914800000000000061673c8604880000000000002d134e2dd6e <|
  consChunk 288 0x80000000000003f680e1ce868000000000000019bb3e9fcd80000000000006e378f3d9ce <|
  consChunk 288 0x800000000000025b8e36d8f280000000000001f63e1934f8800000000000009a50a1e374 <|
  consChunk 288 0x800000000000000b964f611b800000000000020097d2dbce80000000000000235eb3f224 <|
  consChunk 288 0x80000000000000000887c1328000000000000000770a34bf800000000000015406b56f00 <|
  0x80000000000048200a7f60d58000000000000948310bfb45800000000000000028212351

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6437` pass. -/
theorem node6437_first : firstCheck 6437 node6437 = true := by
  cega

/-- The fields `13` to `24` of the node `6437` pass. -/
theorem node6437_second : fieldsCheck 13 12 6437 node6437 = true := by
  cega

/-- The stored value of the node `6438`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6438 : ℕ :=
  consChunk 288 0x7ffffffffffffffe3d7856c67ffffffffffffffcb69d5c9f80000000000000008101cae4 <|
  consChunk 288 0x7fffffffffffffff0d1c17cc80000000000000010439725180000000000000017ac092f8 <|
  consChunk 288 0x80000000000000009255a0627fffffffffffffffb3f9eea9800000000000000099e51843 <|
  consChunk 288 0x7fffffffffffffffdbd6e516800000000000000057f625157fffffffffffffff9eda2d96 <|
  consChunk 288 0x80000000000000003af4538180000000000000002a19cea17fffffffffffffffc9f2650c <|
  consChunk 288 0x800000000000000011175ce17fffffffffffffffd48a32c47ffffffffffffffff8ae67d0 <|
  consChunk 288 0x80000000000000000860b3437fffffffffffffffddaffd0f80000000000000001f19b645 <|
  consChunk 288 0x800000000000000019b1e84280000000000000000488750d80000000000000001f0a6676 <|
  consChunk 288 0x80000000000628984fce4fc28000000000004df8058230d27fffffffffffffffff11cdda <|
  consChunk 288 0x8000000000008ed6bb6bb0e88000000000012ac30a657c448000000000019427aba11a58 <|
  consChunk 288 0x8000000000000c7a90a4eb8280000000000031fa1ecc004e80000000000078688152daeb <|
  consChunk 288 0x8000000000000f83a039fb88800000000000141f06db31838000000000002b9792f4d456 <|
  consChunk 288 0x80000000000003b623ff99388000000000000632480e27bb80000000000002de3a456cd9 <|
  consChunk 288 0x8000000000000408146ad087800000000000001a0e4e43ec80000000000007029ca2edf3 <|
  consChunk 288 0x800000000000026656dbb13d80000000000001fe845a1a05800000000000009d476f3c10 <|
  consChunk 288 0x800000000000000bb7640cfd8000000000000209729e76748000000000000023db3e47dc <|
  consChunk 288 0x800000000000000008accdd1800000000000000076a0ade88000000000000159d06390da <|
  0x800000000000486d213ee5e2800000000000095c0fa119e880000000000000002821f13b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6438` pass. -/
theorem node6438_first : firstCheck 6438 node6438 = true := by
  cega

/-- The fields `13` to `24` of the node `6438` pass. -/
theorem node6438_second : fieldsCheck 13 12 6438 node6438 = true := by
  cega

/-- The stored value of the node `6439`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6439 : ℕ :=
  consChunk 288 0x7ffffffffffffffe35d224d27ffffffffffffffca880511780000000000000008399e672 <|
  consChunk 288 0x7fffffffffffffff08ef1f1f800000000000000108afc720800000000000000181326f2e <|
  consChunk 288 0x800000000000000094e1c0c07fffffffffffffffb2a7b47b80000000000000009c90cb49 <|
  consChunk 288 0x7fffffffffffffffdb2ebc0380000000000000005981d4b77fffffffffffffff9d235171 <|
  consChunk 288 0x80000000000000003bff8eb780000000000000002acbabff7fffffffffffffffc8fb751b <|
  consChunk 288 0x8000000000000000116b390d7fffffffffffffffd3c93d9e7ffffffffffffffff896f4b9 <|
  consChunk 288 0x8000000000000000087e31ab7fffffffffffffffdd12841c80000000000000001f9cb72d <|
  consChunk 288 0x80000000000000001a22181f80000000000000000495031280000000000000001f9396f7 <|
  consChunk 288 0x80000000000643329ff0f8e58000000000004f9cedb271ec7fffffffffffffffff137112 <|
  consChunk 288 0x800000000000915cab400a7e8000000000012ff2164f42a08000000000019b2cc9f2298f <|
  consChunk 288 0x8000000000000cb3aed5b7a980000000000032e192e175c88000000000007a89a1ec6106 <|
  consChunk 288 0x8000000000000fcccecb5fcd800000000000147ecd9245978000000000002c61aba9a760 <|
  consChunk 288 0x80000000000003c5bd593c228000000000000650892c886b80000000000002ec6f5f32cc <|
  consChunk 288 0x800000000000041aac41731d800000000000001a48a3c9928000000000000724074a17da <|
  consChunk 288 0x80000000000002720241ff818000000000000206e08d7bd580000000000000a0b247866e <|
  consChunk 288 0x800000000000000bc993558a8000000000000212cbf5f17180000000000000243f358466 <|
  consChunk 288 0x800000000000000008d26ca9800000000000000073c651b6800000000000015fd3fd195f <|
  0x80000000000048ba5534de5b80000000000009700a3d0b7980000000000000002822dbfc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6439` pass. -/
theorem node6439_first : firstCheck 6439 node6439 = true := by
  cega

/-- The fields `13` to `24` of the node `6439` pass. -/
theorem node6439_second : fieldsCheck 13 12 6439 node6439 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
