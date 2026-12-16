# DELIVERY — lane `la13-azimneg-w1`

基线: `/tmp/LA13_f0b_aff.lean`（2,077 行 / 34 sorry 位 = 主仓 HEAD LA13 + kit-f0b + kit-afftwins）。
草案终态: `$S/la13-azimneg-w1/drafts/LocalAuto13_base.lean`（2,449 行）。

## ① 完成度（6/6 全闭合，陈述冻结逐字）

| 件 | 基线行 | 终态行 | 证法 |
|---|---|---|---|
| `AZIM_EQ_PI_POINT_SYM_0_p13` | :1735 | :2014 | `azimSpecOppPiP13`（对径点角 π 的 AzimSpec 组装）+ `azim_eq_of_spec` |
| `SUM_AZIM_SYM_0_p13` | :1742 | :2027 | `azimSpecSumP13`（HOL `Fan.sum4_azim_fan` 以显式 AzimSpec 组装替代） |
| `AZIM_NEG_FIRST_PI_p13` | :1750 | :2048 | `azimSpecNegFirstPiP13`（镜像标架 `on3MirrorP13`，角 π−ψ / 2π 周期补） |
| `AZIM_COMPL_NEG_p13` | :1758 | :2065 | HOL 同款二分：θ=0 两侧归零（`azim_compl_eq_zero` + `affGt_pair_iff` 换轴传输），θ>0 走 `azim_compl` + `AZIM_NEG_FIRST_PI_p13` |
| `REMOVE_NEG_AZIM1_SYM_0_p13` | :1765 | :2106 | `azimSpecNegNegP13`（参考/目标同时取反角不变） |
| `AZIM_NEG_p13` | :1772 | :2129 | `azimSpecNegP13`（Assembly `azimMirror`/`azimSpecNeg` 同证移植） |

新增 helper 全 private、全 `_p13` 新名，共 15 件（单一私有块插入基线 :1734 之前）：
`dotPi_neg_{left,right,neg}P13`、`cross_neg_leftP13`、`on3MirrorP13`、`mirrorRepP13`、
`collinear3_zero_neP13`、`collinear3_zero_negP13`、`collinear3_zero_negRP13`、
`collinear3_zero_negLP13`、`azimSpecOppPiP13`、`azimSpecSumP13`、
`azimSpecNegFirstPiP13`、`azimSpecNegNegP13`、`azimSpecNegP13`。
同源：FanBaseKit-f0a 的 `azimSpecNegFb` 系（= Assembly §2c.6 private
`azimMirror`/`azimSpecNeg`/`on3Mirror`/`mirrorRep` 的移植；LA13 不 import
FanBaseKit，作 private `_p13` 副本搬入）。零新增 import；外部输入
`azimSpec_exists`/`azim_eq_of_spec`/`azim_compl`/`azim_compl_eq_zero`/
`azim_eq_zero_iff`/`azim_nonneg`（`Kepler.Geom.Azim/AzimLemmas`）与
`affGt_pair_iff`（`Kepler.Geom.Aff`）经 `Kepler.Text.Fan` 的传递闭包
（Fan.lean 直接 import AzimLemmas + Aff）在 LA13 内可直接具名使用。
六件陈述逐字比对（statement 行 diff = 空，仅 docstring「Proof pending」改注
PROVED 与 sorry→证体）：全部 IDENTICAL。草案零 sorry/admit/native_decide。
全文件直译编译 **EXIT=0**（`probes/compile_draft.log`），0 error，
剩余 sorry warning 恰 **28** 条（34→28），六件均不在其中；首个残留 sorry
移至 `EE_EXPAND_BB_VV_p13`（终态 :2166）。

## ② `#print axioms` 实测

前提核（`probes/p0_deps_axioms.lean|.log`，EXIT=0，无 open Classical，全名）：
`Kepler.Geom.{azimSpec_exists, azim_eq_of_spec, azim_nonneg, azim_compl,
azim_compl_eq_zero, azim_eq_zero_iff, collinear3_iff_smul, collinear3_of_eq,
affGt_pair_iff, Orthonormal3, Collinear3, AzimSpec}` 全部
`[propext, Classical.choice, Quot.sound]` —— **无一 sorryAx**。

六件 + 代表性 helper（`probes/p_axioms.lean|.log`，= 草案全文 + 文末
namespace 外全名 `#print axioms`，EXIT=0）：

```
'Kepler.Text.AZIM_EQ_PI_POINT_SYM_0_p13' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.SUM_AZIM_SYM_0_p13'         depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.AZIM_NEG_FIRST_PI_p13'      depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.AZIM_COMPL_NEG_p13'         depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.REMOVE_NEG_AZIM1_SYM_0_p13' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.AZIM_NEG_p13'               depends on axioms: [propext, choice, Quot.sound]
```

`choice` 为 LA13 :73 文件级 `open … Classical` 的 pp 缩写；对照件
`VEC0_SYM_0_p13`（afftwins p0 已知标准三）在同一形态下同样显示
`[propext, choice, Quot.sound]` → **六件均为标准三，无残留 sorryAx**。
helper 抽测（azimSpecNegP13/azimSpecNegFirstPiP13/azimSpecSumP13/
azimSpecOppPiP13/azimSpecNegNegP13/on3MirrorP13/mirrorRepP13/
collinear3_zero_negP13）同全标准三。

## ③ 可选扫描（只报告，不填）

剩余 28 件 = SCS/ hypermap(ff, hypFace)/graph-map 记账尾。最近邻输入：
- **graph/map 对合簇**（`NODE_MAP_SYM_0_p13` :2249、`EDGE_MAP_SYM_0_p13` :2278、
  `NODE_POWER_MAP_SYM_0_p13` :2306）：**可行、工作量中等** —— 三件均为
  pair-negation 对合 `(p,q) ↦ (-p,-q)` 下 `nnOfHypP13/ffOfHypP13` 的点式搬运，
  走 `Set.image` ext + funext + f0b 的 IMAGE_E/IMAGE_V 搬运样式即可；但需先
  具备 hypermap-of-HYP 侧 `nnOfHypP13` 的定义层展开（ff/nn 槽为 sorry 兄弟件
  时只能同簇捆收）。
- `OPP_IS_SCS_p13` / `TAUSTAR_EQ_SYM_0_p13` / `SCS_OPP_REFL_p13`：taustar/BB
  侧重指数，>10 行风险，未评。

## ④ Kit

- 路径: `$S/la13-azimneg-w1/kit-la13-azimneg.diff`
  （单一 hunk `@@ -1731,49 +1731,421 @@`，头规范化
  `a/lean/Kepler/Text/LocalAuto13.lean` / `+++ b/…`；仅触 LA13 一个文件）
- 对基线 `/tmp/LA13_f0b_aff.lean` 于净 git 仓 `/tmp/applycheck-la13azimneg`
  实测: `git apply --check` **PASS**；`git apply` 后与草案终态 `cmp` **一致**。
- 闸命令（**须在 kit-f0b、kit-afftwins 落库提交之后**运行；主仓 HEAD `c0b2814e`
  已含两 kit，即满足前置）：
  ```
  cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto13.lean AZIM_NEG_p13
  ```
- commit 草案:
  ```
  LA13: discharge the AZIM negative-element twin six (lane la13-azimneg-w1)

  Six azim-neg twins of LA13 Sec.5 closed via a new private mirror kit
  (on3MirrorP13/mirrorRepP13, collinear3 neg transports, five AzimSpec
  assemblers incl. azimSpecNegP13 - same-source re-port of Assembly 2c.6
  azimSpecNeg/azimMirror, private there; FanBaseKit-f0a carries the LA1-world
  twins). External inputs Kepler.Geom.Azim(AzimLemmas)/Aff sit in LA13's
  transitive closure via Kepler.Text.Fan (#print axioms = standard trio).
  Full-file compile exit 0, 34 -> 28 sorries; #print axioms = standard trio
  for all six.
  ```

## ⑤ 纪律

- 收工主仓 `git status --short` 原文：
  ```
  ?? lean/Kepler/A2QITNPEAGlue.lean
  ```
  （唯一 untracked，未删未动；tracked 零改动。）
- 全程无 `lake` 子命令；未触 `lean/.lake/`、构建锁 `/tmp/kepler_build_lock.dir`；
  未杀/未碰 driver pid 85775/85789、watch 85776；探针均按
  `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean <file>`
  单进程串行（命令原文 `probes/PROBE_COMMANDS.txt`）。
- 工具调用总数 30 / 上限 60；墙钟约 25 min / 上限 1.25h；token 写「见编排者计量」。
- 诚实口径：六件为 FanBaseKit-f0a `_fb` 同证件的 private `_p13` 同证移植
  （f0a DELIVERY 已实测七件标准三；本车道对六件 + 8 个 helper + 12 个外部
  依赖逐一重测 `#print axioms`，无新数学）；AZIM_COMPL_NEG 的 θ=0 分支
  affGt 换轴传输保留了 Assembly 的病理对策。无残留 sorry 于本车道范围。
