/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0983
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7960` to `7967` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7960` to `7967`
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

* `node7960` to `node7967`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7960_first`, `_second` to `node7967_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7960`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7960 : ℕ :=
  consChunk 288 0x7fffffffffffffe95413d5c87fffffffffffffe9c0e618ba800000000000001551844014 <|
  consChunk 288 0x7fffffffffffffeec1c488c68000000000000012a55b2caa80000000000000143abd230a <|
  consChunk 288 0x800000000000000cdaf424ff7ffffffffffffffaaace60a6800000000000000e8348e6e9 <|
  consChunk 288 0x7ffffffffffffffc426963db8000000000000007fce220d57ffffffffffffff5992a1845 <|
  consChunk 288 0x80000000000000054c7a54878000000000000007d68ddeab7ffffffffffffff98f6cb7f5 <|
  consChunk 288 0x8000000000000000d2600eea7ffffffffffffffa0eb4ff387ffffffffffffffed94bc5fd <|
  consChunk 288 0x8000000000000001d516524d7ffffffffffffffcc129dadf8000000000000002fdb1892a <|
  consChunk 288 0x8000000000000001b8bb97ff80000000000000007174246680000000000000031ec68c35 <|
  consChunk 288 0x800000000c0cfa312f1aaee9800000000b15c783d31cdd5e7fffffffffffffffe2633392 <|
  consChunk 288 0x8000000006a3c229b0dc6bd68000000008513dd59eaaf8cf800000000b1d9f86cfe2b9c9 <|
  consChunk 288 0x80000000007caf4e333595c48000000003ede1f706da721380000000057a10c5fe722f3b <|
  consChunk 288 0x8000000001643b696ea4ec4a80000000024400eff1e773a4800000000329ff6701336911 <|
  consChunk 288 0x8000000000317270f54c6b528000000000fb8fc107305bd48000000000804f328a264dc4 <|
  consChunk 288 0x800000000063e46f3562f39b80000000001691e6f66e037d8000000000bd130819541745 <|
  consChunk 288 0x800000000061c51826ba872580000000000f01e4e2bae1b1800000000050cff20b40643c <|
  consChunk 288 0x8000000000176ffafa0689bc800000000037f9fa993ca0cc8000000000146a793e80a368 <|
  consChunk 288 0x8000000000000000063eb652800000000011533c032d4ada80000000001ca604b80d667f <|
  0x80000000000116b1e3bd96d4800000000000975458b2a50f80000000000000000132fbda

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7960` pass. -/
theorem node7960_first : firstCheck 7960 node7960 = true := by
  cega

/-- The fields `13` to `24` of the node `7960` pass. -/
theorem node7960_second : fieldsCheck 13 12 7960 node7960 = true := by
  cega

/-- The stored value of the node `7961`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7961 : ℕ :=
  consChunk 288 0x7fffffffffffffea74041a1d7fffffffffffffeadddb7cf9800000000000001443af05ee <|
  consChunk 288 0x7fffffffffffffef9cf9ef558000000000000011b7beea95800000000000001338760756 <|
  consChunk 288 0x800000000000000c35fb5c467ffffffffffffffaed01a5f2800000000000000dc9866644 <|
  consChunk 288 0x7ffffffffffffffc7ce637098000000000000007945e30497ffffffffffffff621623fa9 <|
  consChunk 288 0x8000000000000005066047948000000000000007b5d7cc367ffffffffffffff9e4cb6ed9 <|
  consChunk 288 0x8000000000000000a8adc1ea7ffffffffffffffa412faf067ffffffffffffffec6265ed9 <|
  consChunk 288 0x8000000000000001e6808e767ffffffffffffffcf3568ffd8000000000000002f660cbbe <|
  consChunk 288 0x80000000000000019fdf8e1380000000000000008cad521f8000000000000002fb84cf8a <|
  consChunk 288 0x800000000b44eb51ba65894c800000000a5e0477ffd4020e7fffffffffffffffc6dff812 <|
  consChunk 288 0x800000000635ad6241dfd6dc8000000007c714bf5fef6504800000000a6504bde6ca8346 <|
  consChunk 288 0x800000000074bb559f8444688000000003ad45de12256d1780000000051f9b19798af88a <|
  consChunk 288 0x80000000014e0e1ed6b3acbe80000000021f5fc759093e638000000002f662a492ee262a <|
  consChunk 288 0x80000000003085e79f9f46998000000000ec48384d3e902d800000000078552c6105ff6b <|
  consChunk 288 0x80000000005ea3327bffc69980000000001583bcad4eb62b8000000000b1e9073126b73e <|
  consChunk 288 0x80000000005c8e65fcba31b880000000000e7b6e1435b08e80000000004c6aee789ebc61 <|
  consChunk 288 0x8000000000169ffda9ee0f828000000000352f3742fa654e800000000013d6bd7876914e <|
  consChunk 288 0x80000000000000000617c508800000000010cdf0279bf9d580000000001b514109377d3b <|
  0x80000000000111816230aeda80000000000091bca14932448000000000000000013a10e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7961` pass. -/
theorem node7961_first : firstCheck 7961 node7961 = true := by
  cega

/-- The fields `13` to `24` of the node `7961` pass. -/
theorem node7961_second : fieldsCheck 13 12 7961 node7961 = true := by
  cega

/-- The stored value of the node `7962`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7962 : ℕ :=
  consChunk 288 0x7fffffffffffffeb8d26379b7fffffffffffffebf3fbe3ef80000000000000133c4e28e3 <|
  consChunk 288 0x7ffffffffffffff07398577e8000000000000010cf6af82e80000000000000123c29a2ad <|
  consChunk 288 0x800000000000000b93dc49007ffffffffffffffb2dffe889800000000000000d135e29b1 <|
  consChunk 288 0x7ffffffffffffffcb6a6724b80000000000000072d2e051f7ffffffffffffff6a78c422e <|
  consChunk 288 0x8000000000000004c0cc4faa800000000000000794de0e0d7ffffffffffffffa39577f43 <|
  consChunk 288 0x80000000000000007f61a65f7ffffffffffffffa738f16947ffffffffffffffeb35a1136 <|
  consChunk 288 0x8000000000000001f7aa6fbe7ffffffffffffffd2543600e8000000000000002eef4a489 <|
  consChunk 288 0x8000000000000001874c08a88000000000000000a7b3bad08000000000000002d8706318 <|
  consChunk 288 0x800000000a85b739e20b6c168000000009ae622d81ef1cd07fffffffffffffffab87dfe6 <|
  consChunk 288 0x8000000005cc611074b4694e800000000742fd68c1a3a2208000000009b490c83b9c050f <|
  consChunk 288 0x80000000006d1ae05a904f9180000000036f5d32526a76d68000000004c902b066fc6141 <|
  consChunk 288 0x800000000138b21c4e529ec58000000001fc2b595dfd70d38000000002c4dc327b61cb7d <|
  consChunk 288 0x80000000002f9c1c6404bba38000000000dd83d5a1cfe2d5800000000070a6254c4743e9 <|
  consChunk 288 0x80000000005982c51ef07de28000000000148076f7a171958000000000a716425319d630 <|
  consChunk 288 0x80000000005771bcb0b4e00780000000000dfa7a655896c680000000004825664090ed55 <|
  consChunk 288 0x800000000015d0d73b0d920c8000000000326fbd6e049856800000000013468aeb353eef <|
  consChunk 288 0x800000000000000005f123da80000000001047345c16a31880000000001a00707b58d280 <|
  0x8000000000010c4decf7b65d8000000000008c3cc2379318800000000000000001418182

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7962` pass. -/
theorem node7962_first : firstCheck 7962 node7962 = true := by
  cega

/-- The fields `13` to `24` of the node `7962` pass. -/
theorem node7962_second : fieldsCheck 13 12 7962 node7962 = true := by
  cega

/-- The stored value of the node `7963`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7963 : ℕ :=
  consChunk 288 0x7fffffffffffffec9f639c017fffffffffffffed033231d680000000000000123b74f070 <|
  consChunk 288 0x7ffffffffffffff14582d183800000000000000fec78f1a6800000000000001145ef3424 <|
  consChunk 288 0x800000000000000af4b815cd7ffffffffffffffb6dbd9681800000000000000c60ee7210 <|
  consChunk 288 0x7ffffffffffffffcef9741908000000000000006c76ed7917ffffffffffffff72b87002b <|
  consChunk 288 0x80000000000000047bd6f984800000000000000773a261b17ffffffffffffffa8cf51fd7 <|
  consChunk 288 0x8000000000000000568fe25d7ffffffffffffffaa5c4e62c7ffffffffffffffea0f2e55b <|
  consChunk 288 0x8000000000000002088614517ffffffffffffffd56dc8df28000000000000002e769bae5 <|
  consChunk 288 0x80000000000000016f072c268000000000000000c27690a68000000000000002b59396d9 <|
  consChunk 288 0x8000000009cf1b601d89f634800000000906a2a744add1a67fffffffffffffff906b7c78 <|
  consChunk 288 0x800000000567be88f838437c8000000006c4ce1dc837c27a80000000090c0897d7377cf2 <|
  consChunk 288 0x800000000065cc55d86ded8b80000000033419d0e43a7b9f80000000047630dc06f5539b <|
  consChunk 288 0x80000000012425785b8f3b338000000001da5eb64651299e80000000029562d72cf4a2e0 <|
  consChunk 288 0x80000000002eb4cb32a9f93e8000000000cf42757eb297c580000000006941a11c645f4d <|
  consChunk 288 0x8000000000548349e3c45252800000000013884dd075746e80000000009c9b2aa065e57f <|
  consChunk 288 0x800000000052707ad97a347c80000000000d7ebd2dd0812180000000004400610afe289b <|
  consChunk 288 0x800000000015036de1d0c17c80000000002fbbfda2a934f4800000000012ba6544109ca2 <|
  consChunk 288 0x800000000000000005cad48580000000000fbfce606935c2800000000018b3c730c26c46 <|
  0x80000000000107179e23156280000000000086d504527a1f80000000000000000149543b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7963` pass. -/
theorem node7963_first : firstCheck 7963 node7963 = true := by
  cega

/-- The fields `13` to `24` of the node `7963` pass. -/
theorem node7963_second : fieldsCheck 13 12 7963 node7963 = true := by
  cega

/-- The stored value of the node `7964`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7964 : ℕ :=
  consChunk 288 0x7fffffffffffffedaabc6ecd7fffffffffffffee0b8108c68000000000000011411fc9e5 <|
  consChunk 288 0x7ffffffffffffff212ac41d1800000000000000f0ef0f8a9800000000000001055ca60fe <|
  consChunk 288 0x800000000000000a58a3fb027ffffffffffffffbac33c913800000000000000bb2481b41 <|
  consChunk 288 0x7ffffffffffffffd27aa7fff800000000000000663362c317ffffffffffffff7ad3b60a3 <|
  consChunk 288 0x80000000000000043793840480000000000000075225ad8f7ffffffffffffffadf8ec540 <|
  consChunk 288 0x80000000000000002e495be97ffffffffffffffad7c64e607ffffffffffffffe8efb6c6e <|
  consChunk 288 0x800000000000000219068cf77ffffffffffffffd8811c6c08000000000000002dfbba8cb <|
  consChunk 288 0x8000000000000001571546848000000000000000dce60c1d800000000000000292f6278a <|
  consChunk 288 0x800000000920f2a893b15859800000000866a37b8a8e164d7fffffffffffffff759a8f6c <|
  consChunk 288 0x800000000507b4f059a6495b80000000064c6f4fd5cffb9d80000000086b4ac5b4c8e221 <|
  consChunk 288 0x80000000005ecf19157525c88000000002fb7590e58c6beb8000000004271a073fa85f00 <|
  consChunk 288 0x800000000110699f27f8b5f58000000001b9f9fe0e4c4b26800000000267f3fd5aa61ba0 <|
  consChunk 288 0x80000000002dcfd032f6406d8000000000c1868e1b8bc2c6800000000062286e5886fbf1 <|
  consChunk 288 0x80000000004fa603dcfd4e718000000000129bb006440bbf8000000000927a58701a7df7 <|
  consChunk 288 0x80000000004d8d4948c74e0c80000000000d0816ddddd60480000000003ffde776fec0dc <|
  consChunk 288 0x80000000001438f1395a6b7180000000002d1536375950688000000000123306116869c7 <|
  consChunk 288 0x800000000000000005a4d8c780000000000f38bb7ee0223d8000000000176be9c76219aa <|
  0x80000000000101de9eeffe1a8000000000008185bdb13944800000000000000001519028

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7964` pass. -/
theorem node7964_first : firstCheck 7964 node7964 = true := by
  cega

/-- The fields `13` to `24` of the node `7964` pass. -/
theorem node7964_second : fieldsCheck 13 12 7964 node7964 = true := by
  cega

/-- The stored value of the node `7965`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7965 : ℕ :=
  consChunk 288 0x7fffffffffffffeeaf4168ba7fffffffffffffef0cfc645c80000000000000104d3a64f0 <|
  consChunk 288 0x7ffffffffffffff2db12f168800000000000000e36ce8a78800000000000000f6bb092a2 <|
  consChunk 288 0x8000000000000009bfacb59f7ffffffffffffffbe95eeea7800000000000000b07726ba2 <|
  consChunk 288 0x7ffffffffffffffd5ed5454d800000000000000600942a5f7ffffffffffffff82c995824 <|
  consChunk 288 0x8000000000000003f4118f9c8000000000000007306827137ffffffffffffffb31132cda <|
  consChunk 288 0x8000000000000000069cdc947ffffffffffffffb098af04c7ffffffffffffffe7d7d54b4 <|
  consChunk 288 0x8000000000000002291f689c7ffffffffffffffdb8d4fca48000000000000002d7e52d27 <|
  consChunk 288 0x80000000000000013f794c868000000000000000f6f2f1798000000000000002709e05b3 <|
  consChunk 288 0x80000000087b3012588ac5ed8000000007ce58e045adeefb7fffffffffffffff5b246c3f <|
  consChunk 288 0x8000000004ac3e98b2eb60d38000000005d9d8323f5dbb878000000007d24adf582d44c0 <|
  consChunk 288 0x8000000000582356fa1830668000000002c570afb0cbb0ff8000000003dbbb8dc7ef0509 <|
  consChunk 288 0x8000000000fd82afc09295a580000000019b0161e1e474d280000000023c9262ac9f5cba <|
  consChunk 288 0x80000000002ced21c9d1e9818000000000b454b7ab41a9d180000000005b5c66f4262ccf <|
  consChunk 288 0x80000000004aed2b455fbee8800000000011bb37316d76cb800000000088b82e3d059f13 <|
  consChunk 288 0x800000000048cbecefdb6afd80000000000c968d1c3896a580000000003c20d8b544b72a <|
  consChunk 288 0x80000000001372d1991c2d7f80000000002a7d589bf2a613800000000011b15415457e0a <|
  consChunk 288 0x8000000000000000057f326180000000000eb32b68f98b3f80000000001629df45e7db7a <|
  0x800000000000fca32708f78a8000000000007c4f4f60eb468000000000000000015a3ce5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7965` pass. -/
theorem node7965_first : firstCheck 7965 node7965 = true := by
  cega

/-- The fields `13` to `24` of the node `7965` pass. -/
theorem node7965_second : fieldsCheck 13 12 7965 node7965 = true := by
  cega

/-- The stored value of the node `7966`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7966 : ℕ :=
  consChunk 288 0x7fffffffffffffefad0a88847ffffffffffffff007bfe53a800000000000000f5fa906e0 <|
  consChunk 288 0x7ffffffffffffff39eba087d800000000000000d6407ac45800000000000000e8790fe04 <|
  consChunk 288 0x800000000000000929db88bd7ffffffffffffffc253cd9fe800000000000000a6070a185 <|
  consChunk 288 0x7ffffffffffffffd950dd79880000000000000059f96f21d7ffffffffffffff8a993a569 <|
  consChunk 288 0x8000000000000003b15f873d80000000000000070e69a54e7ffffffffffffffb817294b4 <|
  consChunk 288 0x7fffffffffffffffdf98a3b17ffffffffffffffb3b0b46fe7ffffffffffffffe6c8225a2 <|
  consChunk 288 0x800000000000000238c426797ffffffffffffffde918c0a58000000000000002cfe0931a <|
  consChunk 288 0x80000000000000012835a7ea8000000000000001108df5d380000000000000024e908902 <|
  consChunk 288 0x8000000007ddd400936279e780000000073dc3acde7da3877fffffffffffffff41187469 <|
  consChunk 288 0x8000000004555bc823cb4c8180000000056d07f85602508880000000074107faa18c1882 <|
  consChunk 288 0x800000000051c9a3fe9ce3868000000002920eb424be99db8000000003941777f635705d <|
  consChunk 288 0x8000000000eb762c1781100a80000000017d7b2357da86f48000000002134379c01b9fc9 <|
  consChunk 288 0x80000000002c0cc53dd3b11d8000000000a7b2a9faa1fef8800000000054dfed068be5d0 <|
  consChunk 288 0x8000000000465b8826f7ab30800000000010e78e6a32869a80000000007f5a080011dce3 <|
  consChunk 288 0x80000000004430d0f9a3692580000000000c2a3af085ea4e8000000000386c86231fc4ea <|
  consChunk 288 0x800000000012b2a5140c9c24800000000027f6c4d9a3ec59800000000011364cb9ff43d5 <|
  consChunk 288 0x80000000000000000559e31680000000000e306d667884c2800000000014eeed01e369ec <|
  0x800000000000f7656de9fe97800000000000773215c7f9168000000000000000016362ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7966` pass. -/
theorem node7966_first : firstCheck 7966 node7966 = true := by
  cega

/-- The fields `13` to `24` of the node `7966` pass. -/
theorem node7966_second : fieldsCheck 13 12 7966 node7966 = true := by
  cega

/-- The stored value of the node `7967`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7967 : ℕ :=
  consChunk 288 0x7ffffffffffffff0a42cd0cc7ffffffffffffff0fbe410d7800000000000000e7852e6d9 <|
  consChunk 288 0x7ffffffffffffff45da279ed800000000000000c9694c095800000000000000da95d7442 <|
  consChunk 288 0x8000000000000008973b9c667ffffffffffffffc5fcaaaf98000000000000009bd47f17e <|
  consChunk 288 0x7ffffffffffffffdca497e798000000000000005404e27477ffffffffffffff9241b44d3 <|
  consChunk 288 0x80000000000000036f8d2fc78000000000000006ec2a0cf97ffffffffffffffbd09bca0c <|
  consChunk 288 0x7fffffffffffffffb94c06417ffffffffffffffb6c3eeab47ffffffffffffffe5c13f620 <|
  consChunk 288 0x800000000000000247e7b25b7ffffffffffffffe18ce812b8000000000000002c7a83690 <|
  consChunk 288 0x8000000000000001114d250b800000000000000129a72adf80000000000000022cd3c651 <|
  consChunk 288 0x800000000748debe5fc01c6c8000000006b4e4c2a79e4d347fffffffffffffff27868e0a <|
  consChunk 288 0x8000000004030c30e57dfb3f800000000505fd5d701279af8000000006b780debafe1994 <|
  consChunk 288 0x80000000004bc28147e831a2800000000261528d2b0250ba8000000003502f280776008a <|
  consChunk 288 0x8000000000da494dfd06637f8000000001616d0f5673253e8000000001ec0c244f7c8b42 <|
  consChunk 288 0x80000000002b2ec0c20ea6c680000000009ba5ee3755445580000000004eb5438e2efd53 <|
  consChunk 288 0x800000000041f3eb10209dfb8000000000102151d79b5849800000000076652945acd2ed <|
  consChunk 288 0x80000000003fc064adef2f3680000000000bc33cd0ebd7ff800000000034e42cb4ad52f0 <|
  consChunk 288 0x800000000011fa0001bdf80d80000000002583eb2c8f8ed2800000000010c2e4c5b30666 <|
  consChunk 288 0x80000000000000000534ecaa80000000000db1d3b7726ee8800000000013bc64be6d7e09 <|
  0x800000000000f225a39e7449800000000000722e61c833798000000000000000016d0b16

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7967` pass. -/
theorem node7967_first : firstCheck 7967 node7967 = true := by
  cega

/-- The fields `13` to `24` of the node `7967` pass. -/
theorem node7967_second : fieldsCheck 13 12 7967 node7967 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
