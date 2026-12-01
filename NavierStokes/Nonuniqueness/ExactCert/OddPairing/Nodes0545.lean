/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0533
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4360` to `4367` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4360` to `4367`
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

* `node4360` to `node4367`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4360_first`, `_second` to `node4367_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4360`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4360 : ℕ :=
  consChunk 288 0x800000000000034753f9aac280000000000003a914339a877ffffffffffffc65abfc2d1d <|
  consChunk 288 0x80000000000001a51d2c03677ffffffffffffdf28ae8711f7ffffffffffffd6c24119a3a <|
  consChunk 288 0x7fffffffffffff07a613b38380000000000000678953bd477ffffffffffffec6549d06ae <|
  consChunk 288 0x800000000000004de39337c67fffffffffffff75c0d10e5480000000000000bd096a36e8 <|
  consChunk 288 0x7fffffffffffff9c856093ac7fffffffffffffb5d7da2a0c800000000000006a4f40f61f <|
  consChunk 288 0x7fffffffffffffdcdaf86dee800000000000005a94b4d43b80000000000000115bd26188 <|
  consChunk 288 0x7ffffffffffffff5a37d082e800000000000003877617b337fffffffffffffc7390850c7 <|
  consChunk 288 0x7fffffffffffffd576e32a387ffffffffffffffa17f8883c7fffffffffffffc77c923e98 <|
  consChunk 288 0x80000006b62d5f5226b51293800000075bbba6b05d5c19ba80000000000000052ffdd6dc <|
  consChunk 288 0x800000013e551ecb48574c3c800000024080213ab3cdd2258000000473656580318a90eb <|
  consChunk 288 0x800000000ca98ca22435c433800000007085ea62e4ec5e8d80000000c3e722a206bb86f8 <|
  consChunk 288 0x800000001a93e4e9e61ce7b28000000030024e6d311fc2fc800000004e2f42238ed1be2c <|
  consChunk 288 0x80000000090796faada4e2e6800000000ecba3ce6584cf3b8000000007952fbe312b5295 <|
  consChunk 288 0x80000000087c3faa9b6274fc8000000000546be0c69c4572800000000ba2296c2c7b7827 <|
  consChunk 288 0x8000000003b0faeddc0dda058000000002fe109df3bb07b380000000018589d809002710 <|
  consChunk 288 0x8000000000117f3236150ba8800000000431961b74af452280000000002b796793443d49 <|
  consChunk 288 0x800000000000000029c13d2b80000000001182833b019ed98000000002d692dad542f0a5 <|
  0x8000000000083a9fb330697a8000000000083acba455fd4f8000000000000000030a8cd2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4360` pass. -/
theorem node4360_first : firstCheck 4360 node4360 = true := by
  cega

/-- The fields `13` to `24` of the node `4360` pass. -/
theorem node4360_second : fieldsCheck 13 12 4360 node4360 = true := by
  cega

/-- The stored value of the node `4361`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4361 : ℕ :=
  consChunk 288 0x80000000000003506db280fd80000000000003b50f8dbcb97ffffffffffffc58ac674856 <|
  consChunk 288 0x80000000000001a876005dd07ffffffffffffdee57067c237ffffffffffffd662f39ff45 <|
  consChunk 288 0x7fffffffffffff055453f9b680000000000000687356e7827ffffffffffffec3ac80a1ba <|
  consChunk 288 0x800000000000004e832dbf567fffffffffffff74739ac9ae80000000000000bed590a820 <|
  consChunk 288 0x7fffffffffffff9bb9de16587fffffffffffffb5026c10b2800000000000006b3e3c40fa <|
  consChunk 288 0x7fffffffffffffdc82ac552b800000000000005b3ad550338000000000000011670ed774 <|
  consChunk 288 0x7ffffffffffffff58c9d98f78000000000000038f9cf72417fffffffffffffc6e0755c26 <|
  consChunk 288 0x7fffffffffffffd5000238317ffffffffffffff9fd24ba317fffffffffffffc6e9a030d1 <|
  consChunk 288 0x80000006b1a2f926ca52fb6880000007586e1352fd71aa3c80000000000000054d7d834a <|
  consChunk 288 0x800000013c968261b6ed203e800000023d8eacf7523fb7c4800000046ede45642d8bb99e <|
  consChunk 288 0x800000000c9e22a0f0210ea2800000007017b0bb748e1a9380000000c2f27283f06d376f <|
  consChunk 288 0x800000001a76da2fc3570f99800000002fd8a0e73aad0aa8800000004df1547fde7d181c <|
  consChunk 288 0x8000000008fd36a84b3269a2800000000eb4c9886a6db0d380000000078ab19a44bf436d <|
  consChunk 288 0x80000000086dba5c221ea56a800000000053b4938223cd79800000000b8e447f05ca5ad0 <|
  consChunk 288 0x8000000003aefba7198030338000000002f9dec9f81846c98000000001851e36fa1f2a2c <|
  consChunk 288 0x80000000001185c52b56b85d80000000043045e45ec9d31880000000002b62a11de0bcab <|
  consChunk 288 0x80000000000000002a0208bb80000000001208db80bb0b628000000002d754fe72d3b684 <|
  0x8000000000083a362c8ad0b18000000000083a6392c1275f8000000000000000030c785e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4361` pass. -/
theorem node4361_first : firstCheck 4361 node4361 = true := by
  cega

/-- The fields `13` to `24` of the node `4361` pass. -/
theorem node4361_second : fieldsCheck 13 12 4361 node4361 = true := by
  cega

/-- The stored value of the node `4362`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4362 : ℕ :=
  consChunk 288 0x8000000000000359675033ce80000000000003c0ebf857537ffffffffffffc4bc70feb24 <|
  consChunk 288 0x80000000000001abc22b86a07ffffffffffffdea364c95557ffffffffffffd6054b482a2 <|
  consChunk 288 0x7fffffffffffff0309d02b4580000000000000695ab1c5577ffffffffffffec10c98e310 <|
  consChunk 288 0x800000000000004f1f3c2bab7fffffffffffff732c5cd2e080000000000000c09a8b2de5 <|
  consChunk 288 0x7fffffffffffff9af177ef297fffffffffffffb4304153c8800000000000006c291caf47 <|
  consChunk 288 0x7fffffffffffffdc2a82c2da800000000000005bde6641eb800000000000001170ada457 <|
  consChunk 288 0x7ffffffffffffff57537b03080000000000000397b42a3b77fffffffffffffc6890ed7c9 <|
  consChunk 288 0x7fffffffffffffd48b639b527ffffffffffffff9e16d16a07fffffffffffffc658319b43 <|
  consChunk 288 0x80000006ad0f9c0378088915800000075515a3744efd542e80000000000000056b6a8c27 <|
  consChunk 288 0x800000013ad9aed0df4296a2800000023a9e3f77a3b22f3d800000046a53fd107989c284 <|
  consChunk 288 0x800000000c92bd6e0de3eaba800000006fa9d6c454248d3280000000c1fefed9f62423f8 <|
  consChunk 288 0x800000001a5994e7c67acb68800000002faea44ee2cf9ae1800000004db334dbf0431390 <|
  consChunk 288 0x8000000008f2d2de32dc2639800000000e9dea859f99e6ae8000000007802525fdb76d3f <|
  consChunk 288 0x80000000085f670f227dc07c800000000053012f3f09238b800000000b7a8ac323d5a247 <|
  consChunk 288 0x8000000003acf613fc8427f48000000002f5bf1007b2f9ac800000000184c00a772b9e1c <|
  consChunk 288 0x80000000001192c9e492abf280000000042ef22c8299328180000000002b4b9d01a31b53 <|
  consChunk 288 0x80000000000000002a449a5d800000000012948f093f23b48000000002d8147226867252 <|
  0x80000000000839c30103e7eb80000000000839f1dd510bca8000000000000000030e5b7f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4362` pass. -/
theorem node4362_first : firstCheck 4362 node4362 = true := by
  cega

/-- The fields `13` to `24` of the node `4362` pass. -/
theorem node4362_second : fieldsCheck 13 12 4362 node4362 = true := by
  cega

/-- The stored value of the node `4363`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4363 : ℕ :=
  consChunk 288 0x80000000000003623fd67e0480000000000003cca84ea8cd7ffffffffffffc3efd16dd8c <|
  consChunk 288 0x80000000000001af013da9a07ffffffffffffde6293f54db7ffffffffffffd5a95363827 <|
  consChunk 288 0x7fffffffffffff00c6f6d235800000000000006a3f3dba7e7ffffffffffffebe754efca7 <|
  consChunk 288 0x800000000000004fb7a09a677fffffffffffff71eb54f23e80000000000000c257fb2986 <|
  consChunk 288 0x7fffffffffffff9a2c470d377fffffffffffffb3616c448c800000000000006d0fc17539 <|
  consChunk 288 0x7fffffffffffffdbd2956f26800000000000005c7f52a178800000000000001178b2de1c <|
  consChunk 288 0x7ffffffffffffff55d3cd4348000000000000039fb918a617fffffffffffffc632d9fbe5 <|
  consChunk 288 0x7fffffffffffffd41923453c7ffffffffffffff9c4c8baef7fffffffffffffc5c87130e3 <|
  consChunk 288 0x80000006a872ae71d07c1b268000000751b1bd3da50b205a800000000000000589c02e13 <|
  consChunk 288 0x80000001391e67e5de7d950e8000000237ae8715b2634d358000000465c612b2a42c603c <|
  consChunk 288 0x800000000c8759ad045d9982800000006f3c3f6d05fd1bec80000000c10c9a94250a4de0 <|
  consChunk 288 0x800000001a3c0c99fa93785a800000002f844a367ea42611800000004d74cde53b837e57 <|
  consChunk 288 0x8000000008e86bb9f9b0e460800000000e87027f52c21ecb800000000775878d73f4e48a <|
  consChunk 288 0x80000000085142f9edf8e71c8000000000525214da29c59a800000000b66f8d8ae21c63d <|
  consChunk 288 0x8000000003aae7f1f7c022618000000002f1b0d7d41f1d7d8000000001846d786063e2a9 <|
  consChunk 288 0x800000000011a6a54a16d80080000000042d9aabcca5d6c580000000002b348a8d4f36bd <|
  consChunk 288 0x80000000000000002a88fd4e800000000013255e2a513efb8000000002d8cf9c7a1ab138 <|
  0x8000000000083945d68b9e68800000000008397629f20d5d80000000000000000310361a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4363` pass. -/
theorem node4363_first : firstCheck 4363 node4363 = true := by
  cega

/-- The fields `13` to `24` of the node `4363` pass. -/
theorem node4363_second : fieldsCheck 13 12 4363 node4363 = true := by
  cega

/-- The stored value of the node `4364`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4364 : ℕ :=
  consChunk 288 0x800000000000036af640bdfc80000000000003d8436263b77ffffffffffffc324fa66df4 <|
  consChunk 288 0x80000000000001b232c185b87ffffffffffffde230690ca97ffffffffffffd54f17ad2df <|
  consChunk 288 0x7ffffffffffffefe8c3a5df4800000000000006b20d28c117ffffffffffffebbe710e287 <|
  consChunk 288 0x80000000000000504c3c7ae87fffffffffffff70b0c2447380000000000000c40d7f8747 <|
  consChunk 288 0x7fffffffffffff996a6608937fffffffffffffb295ffebff800000000000006df208a024 <|
  consChunk 288 0x7fffffffffffffdb7aff921d800000000000005d1d838c2080000000000000117f22e551 <|
  consChunk 288 0x7ffffffffffffff5449efb99800000000000003a7a90c15c7fffffffffffffc5dddd26b1 <|
  consChunk 288 0x7fffffffffffffd3a95d42fa7ffffffffffffff9a72fa9847fffffffffffffc53a8ade13 <|
  consChunk 288 0x80000006a3cbae1f1698c5b4800000074e41de0779afb0888000000000000005a878b349 <|
  consChunk 288 0x80000001376477d969531ee48000000234bf3c61d76452678000000461341df3f9deebe4 <|
  consChunk 288 0x800000000c7bf45c627f582d800000006eced0a79bb29d7e80000000c01b1d2967f917d6 <|
  consChunk 288 0x800000001a1e3a07318e4f6c800000002f598608ed052722800000004d360cc409c835ca <|
  consChunk 288 0x8000000008de01485f0c3c22800000000e700e07e6f1779a80000000076ad66c5af1ab28 <|
  consChunk 288 0x8000000008434b8630e84ca8800000000051a794b8f3c1fe800000000b538bf874cb7ce7 <|
  consChunk 288 0x8000000003a8cf40c03f48fd8000000002edb37ea18e045580000000018424d3a0969b4c <|
  consChunk 288 0x800000000011c1b2bef5719680000000042c3f25c6d8770580000000002b1d9e5e6c1c01 <|
  consChunk 288 0x80000000000000002acf3cfe800000000013bafc5fdf5c788000000002d984d9daf63160 <|
  0x80000000000838be78a5ed6e80000000000838f044249bc8800000000000000003120814

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4364` pass. -/
theorem node4364_first : firstCheck 4364 node4364 = true := by
  cega

/-- The fields `13` to `24` of the node `4364` pass. -/
theorem node4364_second : fieldsCheck 13 12 4364 node4364 = true := by
  cega

/-- The stored value of the node `4365`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4365 : ℕ :=
  consChunk 288 0x800000000000037389a1370880000000000003e3bc1cbbf87ffffffffffffc25bfd2b5bd <|
  consChunk 288 0x80000000000001b556516a147ffffffffffffdde4c4259e67ffffffffffffd4f6a29fdab <|
  consChunk 288 0x7ffffffffffffefc5a017a8e800000000000006bff4c7d307ffffffffffffeb9623faf6c <|
  consChunk 288 0x8000000000000050dcf6c3357fffffffffffff6f7cdb051f80000000000000c5bac1ea37 <|
  consChunk 288 0x7fffffffffffff98abe9c2b67fffffffffffffb1ce0e71b7800000000000006ecfd7804f <|
  consChunk 288 0x7fffffffffffffdb23d960f8800000000000005db8e5854a80000000000000118400ada4 <|
  consChunk 288 0x7ffffffffffffff52b51c338800000000000003af818332f7fffffffffffffc58a1df5e9 <|
  consChunk 288 0x7fffffffffffffd33c2aa54c7ffffffffffffff9889c42f97fffffffffffffc4aea78a3b <|
  consChunk 288 0x800000069f1a539318d161e4800000074ac5bc15ad34166a8000000000000005c78c46fa <|
  consChunk 288 0x8000000135abbc2fbb1b6c678000000231d0359aa0813702800000045c9de6043d922e58 <|
  consChunk 288 0x800000000c708b71711f41bb800000006e6178af4309474380000000bf2a6b411a067d7d <|
  consChunk 288 0x800000001a00190f0d482840800000002f2e50008f6e730c800000004cf6e51f0e207e64 <|
  consChunk 288 0x8000000008d393929b2e9f31800000000e590bc845abf749800000000760107aa6b052f3 <|
  consChunk 288 0x8000000008357ec2a6c4bfaf80000000005101dfc96c2d37800000000b4042dbc544c633 <|
  consChunk 288 0x8000000003a6aa7c14e1595d8000000002e9c666d23b692e800000000183e4c62d73f39e <|
  consChunk 288 0x800000000011e43f7bdcc11080000000042adf99fd7d7a1980000000002b070f48865352 <|
  consChunk 288 0x80000000000000002b176512800000000014550d51a407a28000000002da329dc8b9f5b5 <|
  0x800000000008382ceab508ed80000000000838602f476a1980000000000000000313d150

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4365` pass. -/
theorem node4365_first : firstCheck 4365 node4365 = true := by
  cega

/-- The fields `13` to `24` of the node `4365` pass. -/
theorem node4365_second : fieldsCheck 13 12 4365 node4365 = true := by
  cega

/-- The stored value of the node `4366`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4366 : ℕ :=
  consChunk 288 0x800000000000037bf93b6d0480000000000003ef119a55737ffffffffffffc194e7ec285 <|
  consChunk 288 0x80000000000001b86ba8bf927ffffffffffffdda7d1e80997ffffffffffffd49ffc0f0b1 <|
  consChunk 288 0x7ffffffffffffefa309a1331800000000000006cda9162c47ffffffffffffeb6e720fc0d <|
  consChunk 288 0x800000000000005169c108d27fffffffffffff6e4fc4261180000000000000c75f818ed3 <|
  consChunk 288 0x7fffffffffffff97f0db55e27fffffffffffffb109a7ab71800000000000006fa9219054 <|
  consChunk 288 0x7fffffffffffffdacd34691e800000000000005e516cdd8b8000000000000011874c70bc <|
  consChunk 288 0x7ffffffffffffff5114b5050800000000000003b740762847fffffffffffffc5379f915a <|
  consChunk 288 0x7fffffffffffffd2d19ed61c7ffffffffffffff9690c63127fffffffffffffc424e97db1 <|
  consChunk 288 0x800000069a5ea8dbc7b3bee780000007473d5bb963a032428000000000000005e6f01419 <|
  consChunk 288 0x8000000133f42e3c89473db6800000022ee173798a97c1ad800000045803750ea4bcfc27 <|
  consChunk 288 0x800000000c651e3d875f20c6800000006df4317850f49f9680000000be3a7c64983d1326 <|
  consChunk 288 0x8000000019e1a9e7918c39c6800000002f02a713079a4a97800000004cb753b526f9ae28 <|
  consChunk 288 0x8000000008c922ac4b2be9d9800000000e41fd449cecf3ca80000000075535fa9ffba22a <|
  consChunk 288 0x800000000827dbac7ef950ed80000000005060feb86b0c07800000000b2d1e47e7f700b6 <|
  consChunk 288 0x8000000003a478bf43f4a5608000000002e5e9064ced62ea800000000183ac65de296346 <|
  consChunk 288 0x8000000000120e87c3711bb18000000004297c67b8e6cee880000000002af11387a7a3bc <|
  consChunk 288 0x80000000000000002b618166800000000014f323fc3eb7218000000002dad78c32953afb <|
  0x800000000008379151b230e080000000000837c61050431f8000000000000000031591b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4366` pass. -/
theorem node4366_first : firstCheck 4366 node4366 = true := by
  cega

/-- The fields `13` to `24` of the node `4366` pass. -/
theorem node4366_second : fieldsCheck 13 12 4366 node4366 = true := by
  cega

/-- The stored value of the node `4367`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4367 : ℕ :=
  consChunk 288 0x80000000000003844493d3d780000000000003fa433bf5807ffffffffffffc0cfc4c84e8 <|
  consChunk 288 0x80000000000001bb72ae45317ffffffffffffdd6c31fe07c7ffffffffffffd44b2852d73 <|
  consChunk 288 0x7ffffffffffffef81031d8cb800000000000006db29391497ffffffffffffeb475d6605e <|
  consChunk 288 0x8000000000000051f29a5e887fffffffffffff6d298c8b8080000000000000c8fb99820b <|
  consChunk 288 0x7fffffffffffff973934aa7e7fffffffffffffb048d8256d80000000000000707dec545f <|
  consChunk 288 0x7fffffffffffffda77199651800000000000005ee71847cd8000000000000011890315f4 <|
  consChunk 288 0x7ffffffffffffff4f684ae5d800000000000003bee47ddce7fffffffffffffc4e6618619 <|
  consChunk 288 0x7fffffffffffffd269c5ef377ffffffffffffff94881e3e97fffffffffffffc39d6a32f9 <|
  consChunk 288 0x8000000695990e4d753167e78000000743a9134af58363e480000000000000060695e21b <|
  consChunk 288 0x80000001323de57c3e345998800000022bf32499ecfaf3968000000453651cedbd72fcfe <|
  consChunk 288 0x800000000c59ad873738bf41800000006d87018d749fb39680000000bd4b5c837932a2cf <|
  consChunk 288 0x8000000019c2f16274ea517b800000002ed6916611b66a17800000004c775efc9af1e474 <|
  consChunk 288 0x8000000008beaebef6c8b5d9800000000e2ae6fe797d244880000000074a48d0a9a682e6 <|
  consChunk 288 0x80000000081a624170fc47c780000000004fc4d14130ef0e800000000b1a21204cf877be <|
  consChunk 288 0x8000000003a239cb1f77a54a8000000002e21af0a401fd158000000001837b304eb77384 <|
  consChunk 288 0x80000000001240b66d7e3291800000000428165cbc8d9ffa80000000002adbded312dac7 <|
  consChunk 288 0x80000000000000002bad9e1180000000001594c4449a83078000000002db728594e1e309 <|
  0x80000000000836ebf80d2215800000000008372231ab79b2800000000000000003174925

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4367` pass. -/
theorem node4367_first : firstCheck 4367 node4367 = true := by
  cega

/-- The fields `13` to `24` of the node `4367` pass. -/
theorem node4367_second : fieldsCheck 13 12 4367 node4367 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
