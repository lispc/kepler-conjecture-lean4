# DELIVERY — 车道 `ox-v4-fleet-f1-w1`（Ox fleet 第 2 波 F1：22 债真证 + 接线）

> **判词：`OXV4-F1-PARTIAL`** —— 按编排者「垂直切片」裁决交付：**n2_i44、n1_i7 两债全链真证闭合**
> （22 债中的 2 债），其余 20 债按 S0 实测定价（n1_i29 pricing-only 延后）。
> 全波 21 个不同覆盖 S0 实测投影 ≈200 CPU·h ≫ 40 CPU·h GO-watch 线（§7.2 预算事实，非 NO-GO）。

## 已闭合债（2/22）

### `nliOx3q1h_n2_i44`（925 叶 = 665 cert + 260 mirror）—— **GO**

| 项 | 结果 |
|---|---|
| `BoxBounds` | rc=0；18/18 `#print axioms` 标准三 |
| Shapes | 30/30 rc=0 |
| Bridges | 30/30 rc=0（`bridge_*` 标准三） |
| Leaf 批 | 102/102 rc=0（`pCheckFuseTPS` kernel decide 全过） |
| NegCtl | 30/30 rc=0（每组 2 负控真拒） |
| Boxes / Tree | rc=0（924 节点/925 叶；`tree_coversB`+`covers_root` 标准三） |
| **Main** | **rc=0；`nliOx3q1h_n2_i44_proof` = `[propext, Classical.choice, Quot.sound]`（零 sorryAx）** |
| Audit | rc=0；5/5 探针标准三 |
| Nli 接线 | `patches/patch_n2_i44.diff`（anchor `d670bcd20`），`git apply --check` **PASS** |
| 落库 patch（模块+接线） | `patches/patch_n2_i44_full.diff`（197 新文件 + 接线，**APPLY_CHECK PASS**） |
| oleans | `oleans_n2_i44.tar.gz`（197 个 olean，795 MB 源目录） |

### `nliOx3q1h_n1_i7`（1150 叶 = 806 cert + 344 mirror）—— **GO**

| 项 | 结果 |
|---|---|
| `BoxBounds` | rc=0（per-perm C 全 28） |
| Shapes / Bridges | 13/13 + 13/13 rc=0（`bridge_*` 标准三） |
| Leaf 批 | **108/108 rc=0**（04:27 CST；含 1 次 FAIL 修复，见下） |
| NegCtl / Boxes / Tree | 13/13 + rc=0 + rc=0（`tree_coversB`+`covers_root` 标准三） |
| **Main** | **rc=0；`nliOx3q1h_n1_i7_proof` = `[propext, Classical.choice, Quot.sound]`（零 sorryAx）** |
| Audit | rc=0；5/5 探针标准三 |
| Nli 接线 | `patches/patch_n1_i7.diff`（anchor `e39eb8c6`，line 1928），`git apply --check` **PASS** |
| 落库 patch（模块+接线） | `patches/patch_n1_i7_full.diff`（152 新文件 + 接线，**APPLY_CHECK PASS**） |
| **Nli 定理公理** | **`Kepler.Assembly.nliOx3q1h_n1_i7` = `[propext, Classical.choice, Quot.sound]`**（`logs/Kepler_Text_ProbeNliN1i7.log` 原文） |
| oleans | `oleans_n1_i7.tar.gz`（227.9 MB） |

**关键修复（波次知识）**：L691/L694 曾因 **op-11 atan 门 |u|<1** 与 kit `shift_lo` 选择
条件（只看 `t_iv.hi<1`，而 `u=(t+1)/(1−t)` 在 t>0 时 >1）冲突而内核判假。两叶 all-plain
形状与 G01 完全一致（439 节点），迁入 G01 组后通过。**后续债 S0 搜索须修 `choose_repr`：
`shift_lo` 需 `t_iv.hi < 0`。** 详见 `REPORT.md` §3.2。

## 后半波（定价 + 已生成待编）

- **S0 实测定价（5 债完成）**：n2_i44 925 / n1_i7 1150 / **n1_i43 1376** / n2_i31 1151 /
  **n1_i29 3892（11.76× scout，≈15.2 CPU·h，pricing-only 延后）**；表在 `out/pricing.md`。
- **n1_i7 第 2 债**：152 个 .lean 全部生成（13 Shape / 13 Bridge / 108 Leaf / 13 NegCtl /
  Boxes / Tree / Main / Audit / BoxBounds），0 olean，待编（承接 n2_i44 的同一工具链）。
- 其余 19 债：S0 队列在 `s0_run.sh`（已有 JSON 自动 SKIP），继续累计定价表。

## 验收语言（AGENTS §1）

- `#print axioms Kepler.Text.Oxn2_i44.Main.nliOx3q1h_n2_i44_proof`
  = `[propext, Classical.choice, Quot.sound]`（`logs/Kepler_Text_Oxn2_i44_Audit.log` 原文）。
- 根面 589（585 native + 标准三 + 1 sorryAx）由编排者亲跑；本车道未增删任何 native 公理。
- 主仓 tracked 零改动；无新增 `axiom/sorry/admit/native_decide`；陈述字节冻结（只改 `:= sorry` 尾巴 + 1 import）。

## 共享工程结论（106 债共用）

见 `REPORT.md` §2：per-perm `Δ4` 整数 C + `t_lt_one_gen`（308/308 可行）、lmfun lin 参数修正、
bump 桥 hplus 展开、Main 陈述桥/hpt 写法、5 处生成器陈旧副本修复（mkBox FQN、Tree 括号、
Leaf 批 opens、mirror 括号、hpt simp）。
