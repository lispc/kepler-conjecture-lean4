# DELIVERY — lane `la13-afftwins-w1`

基线: `/tmp/LA13_f0b.lean`（= 主仓 HEAD `0cf88114` 的 `lean/Kepler/Text/LocalAuto13.lean` + fanbase-f0b-w1 的 `kit-f0b-fansym.diff`，1,964 行 / 38 sorry 位）。
草案终态: `$S/la13-afftwins-w1/drafts/LocalAuto13_base.lean`（2,077 行）。

## ① 完成度（4/4 全闭合，陈述冻结逐字）

| 件 | 基线行 | 证法 |
|---|---|---|
| `AFF_GE_COMMUTATIVE_SYM_0_p13` | :1515 | 新 private `affGeNegSetP13 e1 e`（一般基集 ext + 双向 `affGeNegGenP13` 点式搬运） |
| `AFF_GE_VEC0_SYM_0_p13` | :1521 | 1 行 `affGeNegP13 e`（f0b 已有件，陈述同形） |
| `AFF_LT_COMMUTATIVE_SYM_0_p13` | :1527 | 新 private `affLtNegSetP13 e1 e`（严格系数 `x < 0` 同构改写） |
| `AFF_LT_VEC0_SYM_0_p13` | :1533 | `affLtNegSetP13 {0} e` + `rw [VEC0_SYM_0_p13] at h` 归位 `{0}` |

新 helper 全 private、全 `_p13` 新名，共 4 件：
`affGeNegGenP13`（点式、一般基集）、`affGeNegSetP13`（集式）、
`affLtNegGenP13`、`affLtNegSetP13`。核心改动是把 `affGeNegPtP13`（:988）的
`{0}` 基集推广为任意 `e1`：有限支撑经 `Set.image_union` + `Set.finite_image_iff
negInjP13.injOn` 搬运，`hfin.toFinset = hfinA.toFinset.image neg` 重指数，
权重 `f ∘ neg`、约束项逐点搬运；affLt 版逐字同构（仅符号谓词换 `fun x => x < 0`）。

全文件直译编译：**EXIT=0，0 error**，剩余 sorry warning 恰 34 条
（= 38 − 4；首个 sorry 从 :1521 移到 :1735，四件均不在其中）。
草案零 sorry/admit/native_decide。无任何 `open` 增删。

## ② `#print axioms` 实测（`probes/p_axioms.log`，EXIT=0）

```
'Kepler.Text.AFF_GE_COMMUTATIVE_SYM_0_p13' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.AFF_GE_VEC0_SYM_0_p13'        depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.AFF_LT_COMMUTATIVE_SYM_0_p13' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.AFF_LT_VEC0_SYM_0_p13'        depends on axioms: [propext, choice, Quot.sound]
```

`choice` 为 LA13 :73 文件级 `open … Classical` 导致的 pp 缩写；对照件
`VEC0_SYM_0_p13`（p0_deps_axioms.log 已知标准三）在同一探针下同样显示
`[propext, choice, Quot.sound]` → **四件均为标准三，无 sorryAx**。

前提核（同探针，全部无 sorryAx）：
`affGeNegPtP13` / `affGeNegP13` / `affGeNeg2P13` / `REFL_SYM_0_p13` /
`negInjP13` 及 4 个新 helper 均 `[propext, choice, Quot.sound]`；
affGe/affLt 定义件独立探针 `probes/p0_defs_axioms.lean`（EXIT=0）：
`Kepler.Geom.affGe` / `affLt` / `Affsign` / `linCombo` 均
`[propext, Classical.choice, Quot.sound]`（该探针文件无 open Classical，显示全名）。

## ③ 可选扫描（只报告，不填）

剩余 34 件 sorry 全部为 azim / hypermap(ff, hypFace) / SCS 对合记账件，
**无一能在 ≤10 行内由 f0b 私有块（`insertUnionP13`/`affGeNeg*P13`/`fanNegCoreP13`）
或本车道四件新证收口**。最近邻（下车道输入）：
- AZIM 负元孪生簇 6 件（`AZIM_NEG_p13` :1772、`AZIM_NEG_FIRST_PI_p13`、
  `AZIM_COMPL_NEG_p13`、`REMOVE_NEG_AZIM1_SYM_0_p13`、`AZIM_EQ_PI_POINT_SYM_0_p13`、
  `SUM_AZIM_SYM_0_p13`）：需仿本车道方法做 `azim` 侧负元搬运（独立 private 块）。
- graph/map 对合簇（`NODE_MAP_SYM_0_p13`…`NODE_POWER_MAP_SYM_0_p13`）：
  仿 f0b 的 IMAGE_E/IMAGE_V 搬运，工作量中等。
- `OPP_IS_SCS_p13` / `TAUSTAR_EQ_SYM_0_p13` / `SCS_OPP_REFL_p13`：需 taustar/BB
  侧重指数件，>10 行风险，未评。

## ④ Kit

- 路径: `$S/la13-afftwins-w1/kit-la13-afftwins.diff`
  （单一 hunk `@@ -1511,29 +1511,142 @@`，头规范化 `a/lean/Kepler/Text/LocalAuto13.lean`）
- 对基线 `/tmp/LA13_f0b.lean` 于净 git 仓 `/tmp/applycheck-la13afftwins` 实测:
  `git apply --check` **PASS**；`git apply` 后与草案终态 `cmp` **一致**；
  仅触 LA13 一个文件。
- 闸命令（**须在 kit-f0b 落库提交之后**运行，否则基线不含 f0b 私有块会报错）：
  ```
  cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto13.lean AFF_GE_COMMUTATIVE_SYM_0_p13
  ```
- commit 草案:
  ```
  LA13: discharge AFF_{GE,LT}_{COMMUTATIVE,VEC0}_SYM_0_p13 (lane la13-afftwins-w1)

  Four aff-negation twins of LA13 Sec.4 closed via new private transports
  affGeNegGenP13/affGeNegSetP13 and affLt twins (general-base-set mirrors of
  affGeNegPtP13); AFF_GE_VEC0_SYM_0_p13 = affGeNegP13. Full-file compile exit 0,
  34 sorries remain; #print axioms = standard trio for all four.
  ```

## ⑤ 纪律

- 收工主仓 `git status --short` 原文：
  ```
  ?? lean/Kepler/A2QITNPEAGlue.lean
  ```
  （唯一 untracked，未删未动；tracked 零改动。）
- 全程无 `lake` 子命令；未触 `lean/.lake/`；探针均按
  `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean <file>`
  单进程串行；未杀/未碰 driver pid 85775/85789、watch 85776。
- 工具调用总数 16 / 上限 50；墙钟约 12 min / 上限 1h；token 见编排者计量。
- 探针文件: `probes/p0_defs_axioms.lean|.log`、`probes/p_axioms.lean|.log`、
  `probes/compile_draft.log`。
