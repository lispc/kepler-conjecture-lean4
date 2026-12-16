# DELIVERY — tsk-l23-reemit-w1（PAUSE_COST；2026-11-30）

> **PAUSE_COST**（工单止损条款触发："L23 重发若仍 kernel 判假：按规约记
> PAUSE_COST（列已覆盖/未覆盖、适用范围限定当前表示/当前预算），不得判数学
> NO-GO、不得造假证"）。**根面 589 不变**；`nliTskIYOUOBFsharpv2` 仍 sorry
> （472→471 未达成）；主仓 tracked 文件零改动（`git status --porcelain` 空）。
> **无 patch.diff**：本车道无任何可落库件（理由见 §5）。

## 0. 一句话判词

**L23 暗区不是发射器缺陷，是证书表示的包络墙**：`TskXLLIPLSAtan1Expr` 的
arctanK 节点（rung N=128，常数 args ≈ ±0.9614418 / ±1.0401045）在 kernel
`arctanI` 下每节点携带 3.9e-3 级包络宽（halfPiI(max(N,512))=512 的
Taylor 余项），守卫-straddle 竖直条带（y1≈2.7396 一族，共 748 cell）的
df-hull 把两支坏 arctanK 路径的 slack 叠加，证书下界 **−5.35e-2，与盒宽无关**，
而条带上真值 ≈ **+3.13e-2**（紧包络可证）⇒ **当前表示下任何细分都不可证**。
已验证修复路径：把近 ±1 arctanK rung 提到 2048（与在库 atan1K 节点同 rung），
748/748 条带 cell 全部转正（min lb **+2.02e-2**），肥盒余 3 件需 2–8 层细分
（其 depth+8 细胞实测 +3.01e-2，100% 正）。该修复 = 新建生成式 base 表达式
模块（evalReal 与现行表达式逐点相等，rung 不进入 evalReal）——属证书表示层
DEF-FIX 级资产决策，**超出本工单"发射器预切分修复"授权**，按工单止损条款
收线待批。

## 1. 已覆盖 / 未覆盖（PAUSE_COST 口径）

**已覆盖（本车道完成）**：
1. **暗区根因定性并量化**（ forensics 级）：
   - 20:15 版 8/12 kernel 判假的机理完整链条（§2 Evidence）；
   - Python replica 三处语义分歧定位（mp.atan vs kernel arctanI、div salvage、
     mp-recipFloor 不精确），逐项修复为 kernel-忠实镜像 `tm_leaf_lean.py`；
2. **kernel-忠实 replica 的 bit-exact 校准**：对已落库 IysL1LeavesN00 的
   12/12 叶，遍历顺序与全部 43 条 sqrt 证书 **逐位一致**（含 kernel-verified
   落库件）——replica 从此可作为证书生成的一等公民（PR-52 的"验波必须含
   kernel 真类抽样"在本件以 bit-exact 校准方式落地）；
3. **旧覆盖全集裁决**：403 叶（= 11-20 版提案逐位复现）逐叶忠实裁决
   **231 POS / 172 NEG**——与编排者 11-20 kernel 抽样（8/12 假全在 NEG 类）
   完全吻合；NEG 类面积 ≈ L23 盒的 **8.55%**；
4. **条带（strip）现象发现与测深**：748 个 guard-straddle 细胞在
   y1 宽 3.4e-7 / y4 简并处 lb = −5.35e-2 恒定（与宽度无关），
   old-replica 同 cell = +3.13e-2 ⇒ 纯 arctan 包络 slack，非 hull-jump；
5. **修复路径验证**：N=2048 抬升实验 748/748 转正 + 肥盒 3/6 即刻转正
   （其余为粗模型 slack，细分可解——depth+8 实测 256/256 正）；
6. **车道基建**：4.32 池复制式克隆（16 GB，0 symlink，31 Iys oleans 在位）、
   发射器/树/接线全链工具、IysSlots import 重指向版、Nli.lean 接线镜像版
   （statement 行冻结、:= sorry 换真证、445→444）——全部停在 /tmp 与快照，
   等表示层修复后一条命令即可续跑。

**未覆盖（PAUSE 部分，适用范围 = 当前表示 `TskXLLIPLSAtan1Expr`
（arctanK rung N=128）+ 本工单授权的发射器修复）**：
- L23 覆盖集不可闭：172 NEG 叶（面积 8.55%）+ 748 条带 cell 在任何细分
  深度（实测至宽 3.4e-7）证书下界恒负；kernel 编译战役未启动（无覆盖集
  可发射——**发射了就是造假证**）；
- 因此 T2（IysSlots 装配）与 T3（Nli.lean 接线）未执行（镜像预置件保留，
  不落库）；K_SORRIED 472→471 未动。

## 2. 机理链（五步，全部实测）

1. kernel `TaylorM.trans` 的 atan1K/arctanK 值包络走 `transOn .arctanK`
   = `arctanI`（Taylor 部分和 + 余项 + ulp；atan1K 的 PI4D 快路径只在
   **闭式节点/区间路由**）——旧 replica 用 mp.atan，紧 ~x^(2N+1)/(2N+1)；
2. 本表达式的 arctanK rung = **N=128**（atan1K = 2048）；其常数 args
   ±0.9614418417943233 / ±1.0401045144173424 中 |x|>1 者走 range-reduction
   → `halfPiI(max(128,512))=512` → 单节点包络宽 **3.90e-3**（|x|<1 者
   3.18e-7）；旧 replica 在这些节点 = 精确值 → 系统性乐观；
3. 宽盒（L23）路由使 guard 选中含坏节点的分支（ntr 43→55 的差分即这些
   节点）：肥盒 faithful-lb = **−2.16e-2**（old = +4.72e-5）——
   **与编排者 11-20 kernel 抽样判假 8/12（全 55 类）逐位吻合**；
4. guard-straddle 条带（y1≈2.7396 竖直一族）：df-hull 必须同时覆盖两支
   模型，两支的坏 arctanK slack 叠加 → **−5.35e-2 恒定**（y4 简并、y1 宽
   3.4e-7 处实测；old-replica 同 cell +3.13e-2 ⇒ 非 hull-jump、纯包络）；
   PosTree 的 splitOK 只认 kmid 二分，简并叶无法挂树 → 条带点在任何
   覆盖叶内必然 straddle ⇒ **当前表示无覆盖集存在**；
5. 抬 rung 128→2048（halfPi(2048)，宽 9.76e-4/node）：748/748 条带转正
   （min +2.02e-2），肥盒 −5.4e-3 ×3（细分可解，depth+8 全正已证）。

## 3. 修复提案（供编排者/用户裁决；本车道未实施）

**方案 R（rung 抬升，推荐）**：新生成 `TskXLLIPLSAtan1L23Base` 模块
（`emit_atan1_base.py` 参数化重跑：arctanK rung 128→2048，仅 ~8 个近 ±1
节点受影响；其余逐字节同源）+ rung-无关桥引理（`evalReal` 不消费 N，
两表达式 evalReal 逐点相等，~40 行标准归纳）+ IysSlots 的 hL23 槽改走
新链（L1 槽与已落库件零接触）。
- 成本：kernel decide 每叶 +~8 个 N=2048 Taylor 求值（与既有 85 个
  atan1K@2048 同量级，实测基线 24 s/叶 → 估 45–60 s/叶）；忠实 replica
  侧重提 + 逐叶发射 ≈ 小时级；kernel 战役 500–650 叶 ≈ 8–11 h（串行
  单 lean，`-s 262144`）；
- 性质：纯新增生成式模块 + 新引理；陈述面（bank/γ4/lmfun）零变化；
  evalReal 逐点相等可证；= 已落库 atan1K opt-in（nli-precision-w1，
  用户明批先例）的同型操作 → **需用户明批**（DEF-FIX 同族资产决策）。

**方案 A（不推荐，仅记录）**：放弃 TM 证书，L23 槽改解析/其它证书路线
——recon §4 已判 b/c 路线角点判死，且 hL23 精度解析不可达。

## 4. 数字锚（全部实测，详见 Evidence.md）

| 项 | 值 | 证据 |
|---|---|---|
| faithful replica 校准 | IysL1LeavesN00 12/12 叶 43 三元组逐位一致 | logs/（本快照）§E1 |
| 旧 403 叶忠实裁决 | 231 POS / 172 NEG（=kernel 抽样吻合） | faithful_negs.json |
| NEG 面积占比 | 8.55% of iysL23Box | 同上 |
| 肥盒 faithful-lb | −2.16e-2（old +4.72e-5） | propose_faithful.log §E3 |
| 条带 faithful-lb | −5.35e-2 恒定（748 cell，宽 3.4e-7 处） | propose_faithful.log |
| 条带 old-lb（真值界） | +3.13e-2 | §E5 |
| N=2048 抬升后条带 | 748/748 正，min +2.02e-2 | §E6 |
| 历史单叶 kernel decide 成本 | 288 s/12 叶（N00，RSS 11.9 GB 峰） | iyou-build-w1 logs |

## 5. 为何无 patch.diff

工单验收口径要求 `patch.diff` apply 全绿 + 接线后 axioms 探针——前提是
L23 叶家族 kernel 全真。当前表示下覆盖集不存在（§2.4），发射叶模块 =
把 replica（即便已 bit-exact 校准）乐观语义之外的东西——**恰好是
PR-52 事故的复刻**——落库；故本车道零仓改（含 legacy 移回与 Nli.lean
接线都只存在于 /tmp 镜像，见 §1.6，表示层修复后可直接续用）。
`git status --porcelain` 空（实测）。

## 6. 给编排者的 pq 日志建议文案

> tsk-l23-reemit-w1 PAUSE_COST（2026-11-30）：L23 暗区定性 = arctanK
> rung-128 在 ±0.9614/±1.0401 常数 args 的 arctanI 包络 slack（3.9e-3/节点，
> halfPiI(512) 余项）；straddle 竖直条带 748 cell lb −5.35e-2 与宽度无关，
> 当前表示无覆盖集；kernel-忠实 replica 建（对已落库 L1 12/12 bit-exact），
> 旧 403 叶裁决 231/172 与 11-20 kernel 抽样吻合；N=2048 抬升实验 748/748
> 转正 → 修复 = 新建生成式 L23 base + rung-无关桥引理（DEF-FIX 同族，
> 估 decide 45–60 s/叶 + 战役 8–11 h），待用户明批；T2/T3 镜像预置件在
> 快照，主仓零改动，根面 589 不变。

## 7. 口径声明

- 本件按 §7.2：PAUSE_COST 限定 **当前表示（TskXLLIPLSAtan1Expr，arctanK
  N=128）+ 当前工单授权（发射器修复）**；**γ4>0 的数学命题未被否证**
  （条带真值 +3.13e-2、band 真值 +3.0e-2，均为紧包络可证下界）；
- 未做任何 kernel 编译新件（唯一 lean 运行 = 校准 probe，17 min 后主动
  终止，被 bit-exact Python 校准取代）；≤1 lean 纪律、guard_wait、池
  复制式克隆（0 symlink）全程遵守；
- 快照：tools 21 件 + logs 11 件 + src 2 件 + 本报告 + Evidence.md +
  SHA256SUMS；池（16 GB 克隆）留在 /tmp/tsk-l23-reemit-w1/pool（纯克隆、
  零车道产物，pool_copy.sh 可 16 min 重建）。
