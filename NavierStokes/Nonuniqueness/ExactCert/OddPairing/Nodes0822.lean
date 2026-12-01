/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0810
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6576` to `6583` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6576` to `6583`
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

* `node6576` to `node6583`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6576_first`, `_second` to `node6583_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6576`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6576 : ℕ :=
  consChunk 288 0x7ffffffffffffff239ee65917fffffffffffffe6243aaf678000000000000004f5f254e7 <|
  consChunk 288 0x7ffffffffffffff87edb7e938000000000000007f282726e800000000000000bab862a0b <|
  consChunk 288 0x8000000000000004830d355b7ffffffffffffffd907b69368000000000000004aa220b33 <|
  consChunk 288 0x7ffffffffffffffedbbba0868000000000000002b7fc98d17ffffffffffffffd0896e37b <|
  consChunk 288 0x8000000000000001d7fc87af80000000000000014a4314d97ffffffffffffffe602dcb5d <|
  consChunk 288 0x800000000000000080a66d887ffffffffffffffeac1813727fffffffffffffffc95923d0 <|
  consChunk 288 0x8000000000000000443f43647ffffffffffffffeeb047c2f8000000000000000f1aa848a <|
  consChunk 288 0x8000000000000000cc96af4d80000000000000002278bc888000000000000000f0850ad4 <|
  consChunk 288 0x80000000002f7ccc087564728000000000032df7f5a1176d7ffffffffffffffffaf02bd7 <|
  consChunk 288 0x800000000004563f948762fe8000000000090df5bee04cee80000000000c48a80d3a2d7c <|
  consChunk 288 0x80000000000064cbdae87a0080000000000183208cb20662800000000003a9147fa92387 <|
  consChunk 288 0x80000000000078fda843e36c8000000000009ca77664d5848000000000015317974e3684 <|
  consChunk 288 0x8000000000001cb669392e0d80000000000030291e7725cb80000000000016c6ecd6664a <|
  consChunk 288 0x8000000000001f4fab851d3e80000000000000c6be3b0edc80000000000037191289abe4 <|
  consChunk 288 0x800000000000130026c281568000000000000f5b0310faef80000000000004d73233fe53 <|
  consChunk 288 0x8000000000000056d081ec828000000000000fc7f7ba64f4800000000000011bca60fb2a <|
  consChunk 288 0x80000000000000004af5d8e08000000000000004f00678338000000000000a8bec3b18de <|
  0x80000000000079e0e91a9e7f8000000000001a7f23355d35800000000000000029be091c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6576` pass. -/
theorem node6576_first : firstCheck 6576 node6576 = true := by
  cega

/-- The fields `13` to `24` of the node `6576` pass. -/
theorem node6576_second : fieldsCheck 13 12 6576 node6576 = true := by
  cega

/-- The stored value of the node `6577`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6577 : ℕ :=
  consChunk 288 0x7ffffffffffffff209272e4c7fffffffffffffe5c7dda89780000000000000050932956f <|
  consChunk 288 0x7ffffffffffffff863fe37c080000000000000080ea3feaf800000000000000bd5398625 <|
  consChunk 288 0x8000000000000004932caa737ffffffffffffffd87866f3c8000000000000004ba8b4c24 <|
  consChunk 288 0x7ffffffffffffffed792261e8000000000000002c1b7c6597ffffffffffffffcfe170e4c <|
  consChunk 288 0x8000000000000001dea6f6bf80000000000000014ed93a5d7ffffffffffffffe5a83b1d5 <|
  consChunk 288 0x8000000000000000825d4b237ffffffffffffffea763e36a7fffffffffffffffc89ff79f <|
  consChunk 288 0x800000000000000045394e4e7ffffffffffffffee7143c118000000000000000f4feaa4e <|
  consChunk 288 0x8000000000000000cf77629f800000000000000022f10a078000000000000000f3d1d457 <|
  consChunk 288 0x800000000030238379052c348000000000033a8ddcf118be7ffffffffffffffffae562d8 <|
  consChunk 288 0x800000000004657e3fbf88018000000000092dce4268f45a80000000000c73cf21d43fd3 <|
  consChunk 288 0x8000000000006637eddc2a15800000000001886fb469edb6800000000003b5fa50a3575e <|
  consChunk 288 0x8000000000007aa8bb2e46e98000000000009ecf59ca109680000000000157c26bb5471f <|
  consChunk 288 0x8000000000001d1b016aef4780000000000030d2cb10598f80000000000017188d5959ac <|
  consChunk 288 0x8000000000001fbdcb11a9f580000000000000c96f17d58080000000000037dcbbfea945 <|
  consChunk 288 0x8000000000001344060a948c8000000000000f90a17e695380000000000004e8864b40a4 <|
  consChunk 288 0x8000000000000057f6839b468000000000000fff61dd9080800000000000011fbc9c246c <|
  consChunk 288 0x80000000000000004c16cb638000000000000005080d2bb88000000000000ab12ca21bcc <|
  0x8000000000007a4dc87e29a88000000000001aae8e6bf2f7800000000000000029c3ee30

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6577` pass. -/
theorem node6577_first : firstCheck 6577 node6577 = true := by
  cega

/-- The fields `13` to `24` of the node `6577` pass. -/
theorem node6577_second : fieldsCheck 13 12 6577 node6577 = true := by
  cega

/-- The stored value of the node `6578`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6578 : ℕ :=
  consChunk 288 0x7ffffffffffffff1d80df9c57fffffffffffffe56a9ac0cb80000000000000051c6cc352 <|
  consChunk 288 0x7ffffffffffffff8490566ba80000000000000082ae00b3a800000000000000bff317479 <|
  consChunk 288 0x8000000000000004a34db4d77ffffffffffffffd7e8598ff8000000000000004caf24868 <|
  consChunk 288 0x7ffffffffffffffed37192808000000000000002cb6e2ba57ffffffffffffffcf3a2dda2 <|
  consChunk 288 0x8000000000000001e54cdb578000000000000001538001fe7ffffffffffffffe54e77246 <|
  consChunk 288 0x80000000000000008404b6b57ffffffffffffffea2af102c7fffffffffffffffc7d80dc9 <|
  consChunk 288 0x80000000000000004641df707ffffffffffffffee3290f018000000000000000f85edeb3 <|
  consChunk 288 0x8000000000000000d25d23a08000000000000000237610f48000000000000000f71f46a1 <|
  consChunk 288 0x800000000030cb4065d94548800000000003470f71cebf2d7ffffffffffffffffad16b9a <|
  consChunk 288 0x80000000000474a7e32e8e4f8000000000094da12261117680000000000c9ef42f85be5a <|
  consChunk 288 0x80000000000067a2b1649ed18000000000018dacf736eff3800000000003c2cd1ea214f1 <|
  consChunk 288 0x8000000000007c4c33be88d5800000000000a0ebcb1494bd8000000000015c5dcdd7e279 <|
  consChunk 288 0x8000000000001d8115ca47f68000000000003177848006de8000000000001767c1173def <|
  consChunk 288 0x800000000000202aa6fec3cf80000000000000cc821dacda800000000000389c877739fd <|
  consChunk 288 0x8000000000001386391480808000000000000fc70d1b12f880000000000004f89f4401a9 <|
  consChunk 288 0x8000000000000059545f7ff4800000000000103637b8c8bb8000000000000124175213c5 <|
  consChunk 288 0x80000000000000004d3c08868000000000000005283da82e8000000000000ad668921f45 <|
  0x8000000000007abb0bf0b3568000000000001ade512ff31b800000000000000029c9cde1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6578` pass. -/
theorem node6578_first : firstCheck 6578 node6578 = true := by
  cega

/-- The fields `13` to `24` of the node `6578` pass. -/
theorem node6578_second : fieldsCheck 13 12 6578 node6578 = true := by
  cega

/-- The stored value of the node `6579`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6579 : ℕ :=
  consChunk 288 0x7ffffffffffffff1a693ce0e7fffffffffffffe50c60d79c80000000000000052fae6357 <|
  consChunk 288 0x7ffffffffffffff82de5a4408000000000000008474284e8800000000000000c297b66e4 <|
  consChunk 288 0x8000000000000004b37988907ffffffffffffffd75754af48000000000000004db60ab55 <|
  consChunk 288 0x7ffffffffffffffecf55e6078000000000000002d5263d0c7ffffffffffffffce9326ee7 <|
  consChunk 288 0x8000000000000001ebf2eb848000000000000001583771457ffffffffffffffe4f53b2cf <|
  consChunk 288 0x800000000000000085a00e447ffffffffffffffe9df6fdb77fffffffffffffffc70361dc <|
  consChunk 288 0x8000000000000000475741387ffffffffffffffedf3fbfe28000000000000000fbcb2214 <|
  consChunk 288 0x8000000000000000d548e44e800000000000000024060d688000000000000000fa6f2376 <|
  consChunk 288 0x80000000003174335daacbb5800000000003538a93a68b287ffffffffffffffffab5b9f2 <|
  consChunk 288 0x80000000000483c7a6e171898000000000096d8004a51b3e80000000000cca2e3921730f <|
  consChunk 288 0x800000000000690d28bc72d480000000000192ddc3133653800000000003cf96a0509891 <|
  consChunk 288 0x8000000000007dea19f55485800000000000a2ffa4d485b380000000000160ee8ab7718d <|
  consChunk 288 0x8000000000001de8a221ef4180000000000032186044071c80000000000017b51548d685 <|
  consChunk 288 0x8000000000002096a9467b2180000000000000cfea8c70b1800000000000395975429f54 <|
  consChunk 288 0x80000000000013c726c679778000000000000ffe42daa5cc8000000000000507b527eb41 <|
  consChunk 288 0x800000000000005ae2912a48800000000000106caba9d0d98000000000000128cce1ac67 <|
  consChunk 288 0x80000000000000004e65a12180000000000000054fca394e8000000000000afbb4bd3168 <|
  0x8000000000007b289585ea628000000000001b0e5d2fc7db800000000000000029cfbf88

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6579` pass. -/
theorem node6579_first : firstCheck 6579 node6579 = true := by
  cega

/-- The fields `13` to `24` of the node `6579` pass. -/
theorem node6579_second : fieldsCheck 13 12 6579 node6579 = true := by
  cega

/-- The stored value of the node `6580`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6580 : ℕ :=
  consChunk 288 0x7ffffffffffffff1749afe3e7fffffffffffffe4ad0faf3280000000000000054312e560 <|
  consChunk 288 0x7ffffffffffffff81287d619800000000000000863e3aaf5800000000000000c54322094 <|
  consChunk 288 0x8000000000000004c3c31baf7ffffffffffffffd6c4e43d38000000000000004ebea7f5b <|
  consChunk 288 0x7ffffffffffffffecb36ccec8000000000000002deed67b97ffffffffffffffcdeb548e0 <|
  consChunk 288 0x8000000000000001f2a2f21d80000000000000015cff4e1d7ffffffffffffffe49bd2832 <|
  consChunk 288 0x8000000000000000873686947ffffffffffffffe99364b4f7fffffffffffffffc6264275 <|
  consChunk 288 0x80000000000000004875aeec7ffffffffffffffedb51a0aa8000000000000000ff433f34 <|
  consChunk 288 0x8000000000000000d83c771b8000000000000000249d28d48000000000000000fdc50bb5 <|
  consChunk 288 0x8000000000321ec25de944958000000000036019297978ec7ffffffffffffffffa9577c7 <|
  consChunk 288 0x80000000000492f6025a4b5a8000000000098d91339c175080000000000cf5af0abed7c7 <|
  consChunk 288 0x8000000000006a797d7fe17c800000000001980e270a483c800000000003dc6c10800c42 <|
  consChunk 288 0x8000000000007f86eb8a88d7800000000000a5113d3102d8800000000001657f36e419c6 <|
  consChunk 288 0x8000000000001e51986a3d6f80000000000032b7cba1adef8000000000001801bf5e853f <|
  consChunk 288 0x8000000000002102bca8b94680000000000000d38b0102288000000000003a15b998e2c8 <|
  consChunk 288 0x8000000000001407b12e5cec800000000000103639ed0d36800000000000051646bd3d22 <|
  consChunk 288 0x800000000000005c8fe3955f80000000000010a32e456c15800000000000012dbebbefa8 <|
  consChunk 288 0x80000000000000004f93a64e80000000000000057c8180f58000000000000b213dd996d8 <|
  0x8000000000007b96540c842d8000000000001b3eab6900d9800000000000000029d5ce98

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6580` pass. -/
theorem node6580_first : firstCheck 6580 node6580 = true := by
  cega

/-- The fields `13` to `24` of the node `6580` pass. -/
theorem node6580_second : fieldsCheck 13 12 6580 node6580 = true := by
  cega

/-- The stored value of the node `6581`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6581 : ℕ :=
  consChunk 288 0x7ffffffffffffff141fd06e37fffffffffffffe44c7de5da800000000000000556be060a <|
  consChunk 288 0x7ffffffffffffff7f6cdd44c800000000000000880e32ad2800000000000000c7f786d01 <|
  consChunk 288 0x8000000000000004d44347e17ffffffffffffffd63070e738000000000000004fcaa12ca <|
  consChunk 288 0x7ffffffffffffffec709584a8000000000000002e8d550a57ffffffffffffffcd415c1a9 <|
  consChunk 288 0x8000000000000001f969cc45800000000000000161d735a47ffffffffffffffe4414eeb3 <|
  consChunk 288 0x800000000000000088d1a7647ffffffffffffffe9465ec9b7fffffffffffffffc5466669 <|
  consChunk 288 0x8000000000000000499823807ffffffffffffffed755ea9d800000000000000102c6ddc7 <|
  consChunk 288 0x8000000000000000db3a32fd800000000000000025364b2f80000000000000010125c1a7 <|
  consChunk 288 0x800000000032cb749d444c088000000000036cdbb61bc6f07ffffffffffffffffa74d9ce <|
  consChunk 288 0x800000000004a253a4e976e9800000000009ae07bca6b3fa80000000000d21b8fd7afd0a <|
  consChunk 288 0x8000000000006bea8cd9408d8000000000019d4e49554cad800000000003e969c20085bc <|
  consChunk 288 0x8000000000008128a8896ad2800000000000a7290d97bfb28000000000016a1df43287e5 <|
  consChunk 288 0x8000000000001ebbe4988853800000000000335906e3e14c800000000000184f5abbf2ae <|
  consChunk 288 0x80000000000021701b5a0f7980000000000000d73b3f5b078000000000003ad444e5f96c <|
  consChunk 288 0x80000000000014490551e0e6800000000000106ee60e8d868000000000000524fdb173d3 <|
  consChunk 288 0x800000000000005e44bcdfe780000000000010da56bd2da58000000000000132c38ba890 <|
  consChunk 288 0x800000000000000050c629668000000000000005ab086aec8000000000000b473f70abd9 <|
  0x8000000000007c04464d92068000000000001b6f3af14f3d800000000000000029dbfd0a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6581` pass. -/
theorem node6581_first : firstCheck 6581 node6581 = true := by
  cega

/-- The fields `13` to `24` of the node `6581` pass. -/
theorem node6581_second : fieldsCheck 13 12 6581 node6581 = true := by
  cega

/-- The stored value of the node `6582`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6582 : ℕ :=
  consChunk 288 0x7ffffffffffffff10e926e277fffffffffffffe3ea81032880000000000000056ad44af9 <|
  consChunk 288 0x7ffffffffffffff7da98aa2080000000000000089e618a27800000000000000cab720259 <|
  consChunk 288 0x8000000000000004e51394117ffffffffffffffd5995f40c80000000000000050dba6ea0 <|
  consChunk 288 0x7ffffffffffffffec2c24f6a8000000000000002f2f01d367ffffffffffffffcc93d93e5 <|
  consChunk 288 0x80000000000000020054b386800000000000000166bebc5a7ffffffffffffffe3e4bb500 <|
  consChunk 288 0x80000000000000008a7b3fd57ffffffffffffffe8f7ea4467fffffffffffffffc469afb1 <|
  consChunk 288 0x80000000000000004ab971a77ffffffffffffffed34398fd800000000000000106559d0a <|
  consChunk 288 0x8000000000000000de447945800000000000000025cc3598800000000000000104962948 <|
  consChunk 288 0x8000000000337ad6c07ccfb980000000000379f25b5fe6117ffffffffffffffffa583773 <|
  consChunk 288 0x800000000004b2027c5a1207800000000009cf18a285447b80000000000d4e90ef1e7c15 <|
  consChunk 288 0x8000000000006d634bbd4085800000000001a2aeeea5b96c800000000003f6ad1491e441 <|
  consChunk 288 0x80000000000082d58867fb72800000000000a94fde445c7d8000000000016ed9688f0edc <|
  consChunk 288 0x8000000000001f2771c03a9680000000000033ff70fc21cb800000000000189f8f72453c <|
  consChunk 288 0x80000000000021e00b7843e380000000000000dad0a837218000000000003b9821776083 <|
  consChunk 288 0x800000000000148c5a05859b80000000000010a83a8c55c780000000000005348957e137 <|
  consChunk 288 0x800000000000005fe80862c58000000000001112c2526cc88000000000000137affccfc2 <|
  consChunk 288 0x800000000000000051fd3c078000000000000005d773ce098000000000000b6df727aabf <|
  0x8000000000007c7271e300028000000000001ba00efc16c5800000000000000029e246c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6582` pass. -/
theorem node6582_first : firstCheck 6582 node6582 = true := by
  cega

/-- The fields `13` to `24` of the node `6582` pass. -/
theorem node6582_second : fieldsCheck 13 12 6582 node6582 = true := by
  cega

/-- The stored value of the node `6583`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6583 : ℕ :=
  consChunk 288 0x7ffffffffffffff0da3af4907fffffffffffffe386f5dc1580000000000000057f733916 <|
  consChunk 288 0x7ffffffffffffff7bdcf196e8000000000000008bc794ace800000000000000cd83c1867 <|
  consChunk 288 0x8000000000000004f648c5f17ffffffffffffffd4ff3037780000000000000051f31912c <|
  consChunk 288 0x7ffffffffffffffebe58994f8000000000000002fd4c92b87ffffffffffffffcbe1aa605 <|
  consChunk 288 0x8000000000000002076e6a2a80000000000000016bb590cf7ffffffffffffffe38550a4e <|
  consChunk 288 0x80000000000000008c3b43e27ffffffffffffffe8a7a8e897fffffffffffffffc394e074 <|
  consChunk 288 0x80000000000000004bd5689e7ffffffffffffffecf1357d1800000000000000109ef30a9 <|
  consChunk 288 0x8000000000000000e15d379c8000000000000000265aa96b8000000000000001081a3db1 <|
  consChunk 288 0x8000000000342d5d8c4bd0458000000000038775e29ef1d77ffffffffffffffffa4317d2 <|
  consChunk 288 0x800000000004c21e668ca836800000000009f0ef8685c88380000000000d7c6f87998a15 <|
  consChunk 288 0x8000000000006ee624af1170800000000001a83dd95dd91f800000000004044e2239b500 <|
  consChunk 288 0x8000000000008492a1aaf6fe800000000000ab8cdefb1a0080000000000173bd936795b5 <|
  consChunk 288 0x8000000000001f942f77e07180000000000034adcc55773e80000000000018f3b644a424 <|
  consChunk 288 0x8000000000002253986d031f80000000000000de27bad37d8000000000003c63cafe2066 <|
  consChunk 288 0x80000000000014d2ac87a57580000000000010e22d68f2ac800000000000054578b26874 <|
  consChunk 288 0x800000000000006164d74810800000000000114cf2335d1c800000000000013c6064a115 <|
  consChunk 288 0x80000000000000005338f0108000000000000005fe3b47c88000000000000b95976a41d2 <|
  0x8000000000007ce0eee652d38000000000001bd13261be47800000000000000029e89bd4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6583` pass. -/
theorem node6583_first : firstCheck 6583 node6583 = true := by
  cega

/-- The fields `13` to `24` of the node `6583` pass. -/
theorem node6583_second : fieldsCheck 13 12 6583 node6583 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
