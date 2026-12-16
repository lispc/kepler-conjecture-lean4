# DELIVERY — t11-cayley-geom-gap-w1（零 Lean）

Date: 2026-12-07
Lane: `t11-cayley-geom-gap-w1`
Work: `/tmp/t11-cayley-geom-gap-w1/`
Snapshot: `~/c17_backup/lane_snapshots/t11-cayley-geom-gap-w1/`

## 0. 判词

**`CG-GO`**（钉「专用证明 vs 通用 20k 树」路线；不判数学）。

5/5 条都可走专用证明：

| 分类 | 条数 | 债务 |
|---|---:|---|
| `kit-ready` | 2 | `cayleytr`、`6762190381` |
| `kit+new-lemma` | 3 | `1x`、`6601228004`、`5202826650_a` |
| `new-math` | 0 | — |
| `generic-only` | 0 | — |

口径注：cayleytr 的 C2 严格说是一条小代数引理；若按最严口径可记 `kit+new-lemma`
（则 1 + 4），判词不变。

## 1. 逐条推荐与成本（ESTIMATE，非实测）

| 债务 | 分类 | Lean 叶 (EST) | 专用 CPU·h (class 锚) | 通用 flat (1.92 s/叶) | 判词 | 先做理由 |
|---|---|---:|---:|---:|---|---|
| `cayleytr` | kit-ready | 4（NLI6 保底） | 0.013 | 10.667 | GO-fast | HOL 4 叶、纯多项式、conic kit 已落库；直接喂 `quad_4680581274_delta_issue'` |
| `6762190381` | kit-ready | 310 | 3.19 | 10.667 | GO | F788 taum DAG + `taumAtn_sq_eq_taum` 逐字复用；喂 `ht4nn_ge200` ≥200 半支 |
| `1x` | kit+new-lemma | 1,132 | 6.92 | 10.667 | GO | 无 atan；直接下游 `quad_4680581274_a'` |
| `5202826650_a` | kit+new-lemma | 1,220 | 7.46 | 10.667 | GO-conditional | 根面 bank；AtanN wide + deltaX=0 边界两个风险 |
| `6601228004` | kit+new-lemma | 2,610 | 15.95 | 10.667 | CONDITIONAL-ROI | 最重；与 `9692636487` 共享 band 引理；放最后 |
| **5 条合计** | 2+3 | **5,276** | **33.53** | **53.33** | **CG-GO** | — |
| `cayleyR`（可选） | kit+new-lemma | 7,685 | 25.62 | 10.667 | DEFER (P3) | 491 子案 authored 树；不在本轮 |

**同锚比较**：专用 5,276 叶 vs 通用 100,000 叶 = **19× 更少**。
分类锚下专用 33.53 CPU·h vs 通用 638.9 CPU·h；flat 锚下 2.81 vs 53.33 CPU·h。
`6601` 是唯一在 flat 锚下专用贵 1.5× 的；分类锚（22 s/叶）下便宜 7.7×，故标
CONDITIONAL-ROI 而非 NO-GO。

## 2. 关键 S0 发现

1. **`cayleytr` 的 margin 被 census 低估**：census 写「no numeric margin (10-var
   polynomial)」；本车道采样（200k 点，非证书）显示目标的第一析取
   `2·upsX·9.0601 + cayleytr` **min +198.03**；最坏面 2D 角点 **176.04**。
   裸 `cayleytr` 可以是负的，但目标的线性组合**大正**。⇒ 4 叶 NLI6 / 纯代数均可行。
2. **`cayleytr` 实为 5 自由维**（x1,x2,x3,x4,x7；x5=x6=x8=4，x9=x10=9.0601），
   census/debt_arch 记 6——`UNRESOLVED（窄）`，不影响路线（5D 更便宜）。
3. **`6762` 的 taum DAG 可直接复用**：`T11Pilot/F7881254908.lean` 的 149 节点
   `taumAtn` 与 `StmtBridge.lean:320` 的 `taumAtn_sq_eq_taum` 是同一 taum；本盒
   `max |atan arg| = 0.636 ≤ 1`，`AtanN` 标准分支即可。
4. **`520` 的 atan 节点 arg 最大 2.62（p99 1.85，12.3% >1）**，必须用 `AtanN` wide
   （已落库 `68643172`）；`dih` 的 240.6 是倒数口径，不要混用。
5. **`520` 的 `deltaX=0` 边界是真缺口**：NLI6 cert 的 `atan(√u)/√u` 在 u=0 与
   `matan(0)=1` 失配；需要单独的面论证（~100–200 行）。这是本组最大技术风险。
6. **`6601` 的 band margin 极大**：`0≤deltaY≤20` 上 `taudD2numX` 采样 max **−183.76**
   （census ≤−9）；成本全在 2,610 叶与 DAG 发射。
7. **`6762` 只闭 ≥200 半支**；`ht4nn_ge200` 的 `<200` 半支仍被另一条缺失不等式
   阻塞（`LocalAuto22.lean:2828-2834`）——闭 6762 不等于闭 `ht4nn`。
8. **HOL CPU 两个口径**：census/debt_arch 46.3/150.9/172.8/1180.5/1418.4 s；
   `main109_hol.tsv` 61.4/317.1/264.5/2427.4/2695.8 s（约 2×）。不平均、不选边；
   成本判词以 pass 叶为主。

## 3. 校准（实测锚）

- Lean/HOL 叶数比：7 对已闭 T11Pilot 件 **0.75–1.03，均值 0.914**
  （110/116、83/106、42/43、124/136、1/1、471/626、75/73）。
- per-leaf CPU（Lean 4.32.2 + NLI6，`t11-bfarm-pilot-w1/CALIBRATION.md` §2.2/§5.2）：
  poly 12 s、taud/tau_residual 22 s、taum 37 s；packed 锚 1.92 s（c135 55 节点）。
- 生成叶格式：**212 行/叶**（CALIBRATION §2.1）⇒ 5,276 × 212 ≈ **1.12M 行**（机械）；
  authored 非生成 ≈ **3.2k 行**。

## 4. 推荐顺序

1. `cayleytr`（0.01–0.15 CPU·h；下游 `quad_4680581274_delta_issue'` hlin）。
2. `6762190381`（3.19；下游 `ht4nn_ge200` ≥200 半支）。
3. `1x`（6.92；下游 `quad_4680581274_a'`）。
4. `5202826650_a`（7.46；根面 bank；风险最高）。
5. `6601228004`（15.95；最重；与 `9692636487` 共享 band）。
6. `cayleyR`（可选，P3，DEFER）。

## 5. 边界与验收

- **零 Lean**：本车道未调用 `lean`/`lake`/`auto_gate.sh`/地图仪器；未实现、未生成
  Lean 证书、未重编译。
- **主仓 tracked 零改动**：收尾 `git status --porcelain` 0 行（生成时 HEAD
  `a790c99a`；车道期间外部 Docs 提交推进到 `0a01b14a`，未触碰 `Nli.lean`）。
- **无 patch.diff**：本车道只交计划，不改代码。
- 若派实现车道，验收语言仍是
  `#print axioms Kepler.Assembly.nliT11_<id>` = `[propext, Classical.choice, Quot.sound]`
  （零 `sorryAx`），外加 `error` 计数 0、零新增 `axiom`/`native_decide`、陈述冻结。

## 6. 快照内容

- `CAYLEY-GEOM-PLAN.md`（857 行主计划）
- `cayley_geom_inventory.tsv`（6 行 × 30 列）
- `DELIVERY.md`（本文件）
- `scripts/numeric_sanity.py`、`scripts/diag_args.py`、`scripts/build_inventory.py`、
  `scripts/verify_deliverables.py`
- `out/numeric_sanity.json`、`out/diag_args.json`、`out/build_inventory.log`
- `logs/*.err`、`logs/verify.log`
- `SHA256SUMS`

复跑：见 `CAYLEY-GEOM-PLAN.md` §8。校验：
`python3 scripts/verify_deliverables.py`（期望 `RESULT: PASS`）。
