# DELIVERY — iyou-sharpv2-slots-w1（2026-11-19）

## 一句话判词

**未达 −1；结构性交付：全案 Lean 源已完成并经复刻层全验证，编译/内核波被槽位拥塞阻塞在队**
（另一车道 `CertPilot204880136538` 单 lean 已跑 71+ CPU·min、pressure=2 常态、三槽全被
等护栏的排队进程占据；本车道 Phase-1 编译两度排队 ~1.5h 未获得槽）。SORRIED 不变（**−0**），
`Assembly.lean:946` 未动；主仓 tracked 零改动。

## 交付物（全部在本快照）

| 件 | 路径 | 说明 |
|---|---|---|
| 主 patch | `patch.diff` | **纯新增 60 个 .lean 文件**（5.1 MB / 35,150 行；双侧 `a/lean/... b/lean/...`） |
| 接线 patch | `patch_assembly_wiring.diff` | Assembly +1 import +1 body（**波通过后才应用**，先例 `tskasm-land-w1`） |
| 证据 | `Evidence.md` | 全部数值/复刻验证记录 |
| 数据 | `iys_*_data.json`（8 个） | 叶分解原始记录（boxes/triples/树），重发射输入 |
| 工具 | `tools/` + `scripts/` | 发射器全链（复刻层 fork + AST 构造 + 分解 + 模块发射） |
| 源树 | `work/lean/` | 与 patch 相同的 60 文件源树 |
| 日志 | `logs/` | 预扫描、勘误调试全程 |

## 数学路线（与工单计划的差异及原因）

工单原计划「hmono 全盒解析界（Gamma4VolY 模板）+ 底边线性下桥 + 上方 2D 小证书」。
实测推翻两个子路线，第三子路线按计划完成并**扩大**为全证书路线：

1. **全盒解析界不可行（实测）**：宽盒上多项式 IA 完全失效（Δ 的单项式 IA 给
   [−333, +567]，真值 [93.76, 141.11]）；H-route（√Δ 因子提出）后逐项粗界合计仍
   **−0.27 < 0**（真值 +0.131）——六维盒上 volY/vol4f 两片在相反角取极值，逐项最坏
   配对必死。工单的「margin 0.131 很肥」是对**真值**而言，对**可证粗界**不成立。
2. **底边线性下桥不可行（实测）**：桥常数 1.358e−5 恰在左端点触底
   （`γ4(2hplus,2) = 2.41278387295e−6 = 1.358e−5·(√8−2hplus)`，余量 ~1.8e−11），
   Lean 端无可证余量（工单已预警「最紧、主风险」，实测确认）。
3. **替代路线（本交付）**：hmono 四轴 + 角区 y1 + 边 y4 共 **6 个导数符号断言**
   全部改走 TM-hull 证书（表达式 atan-free、~8.1k AST 节点/轴）；值断言 L1/L23 复用
   已落库的 `TskXLLIPLSAtan1Expr`（identity/桥全在库）。角点 (√8,2) 由**已证**
   `gamma4_at_sqrt8` + 单调塌缩覆盖，不进证书（值恰为 0，证书要求严格正）。

## 叶清单（复刻层 `tm.py` 全 PASS；复刻已对落库叶 bit-exact 校准）

| 族 | 表达式 | 盒 | 叶数 | min lb |
|---|---|---|---|---|
| D1 | `(.neg IysD1Expr)` | zone `[2.80⁻,√8⁺]×{2}²×[2,2.05⁺]` | 3 | +0.001288 |
| D2 | `IysD2Expr` | full `[2.6508⁻,√8⁺]×[2,2.001⁺]²×[2,2.464⁺]` | 17 | +0.014948 |
| D3 | `IysD3Expr` | full | 17 | +0.014326 |
| D4 | `IysD4Expr` | edge `[2.8284⁻,2.8285⁺]×{2}²×[2,2.05⁺]` | 1 | +0.157374 |
| D5 | `IysD5Expr` | full | 17 | +0.014948 |
| D6 | `IysD6Expr` | full | 17 | +0.014283 |
| L1 | `TskXLLIPLSAtan1Expr` | `[2.6508⁻,2.80⁺]×{2}²×[2,2.05⁺]` | 61 | +6.4e−7 |
| L23 | 同上 | `[2.6508⁻,√8⁺]×{2}²×[2.05⁻,2.464⁺]` | 403 | +4.7e−5 |
| **合计** | | | **536** | |

（工单估 30–80 叶是「h2d 上方区域」单项；全案口径下 536 叶在 XLLIPLS 先例
6,612 叶的 8%。）

## 剩余工作（精确的波次清单，供编排者/继任车道驱动）

编译队列（`orch_compile.sh`，3 槽信号量）按依赖序：

1. `Kepler/Text/IyouSharpV2.lean`（711 行，解析半场）——**已在队**
   （`exec_eb4337f3`）；预期首轮有小修（§7.1 常规迭代）。
2. `Kepler/Interval/Cases/IysBase.lean`（416 KB 六表达式）。
3. `IysClose.lean`（六 identity，tsk_eval 配方；风险最高的一件——
   预计需要若干轮 simp 集合微调；h0/tsk_* 桥全在库）。
4. 58 个叶/树模块（每叶一个 `decide +kernel`；**每叶 ~5–30 s**，
   L 族按 XLLIPLS 定标 ~27 s/叶；总内核 ≈ **3.5–4.5 h**，单 lean 串行）。
   - 预扫已 PASS ⇒ 叶 check 预期通过；若个别叶 FAIL（证书尾数），重发射该叶即可
     （`tools/emit_modules.py <fam>` 幂等）。
5. `IysSlots.lean`（桥 + 槽消费 + `bank_TSKAJXYIYOUOBFsharpv2_full`）。
6. 编排者亲跑：`#print axioms Kepler.Text.bank_TSKAJXYIYOUOBFsharpv2_full`
   = `[propext, Classical.choice, Quot.sound]`；然后 `patch_assembly_wiring.diff`
   接线 `Assembly.lean:946`，SORRIED −1 收口。

## 验收口径

- 本交付**不含**任何「完成」声明：`nliTskIYOUOBFsharpv2` 仍 sorry，−0。
- patch 为纯新增（零既有文件改动）⇒ 对主仓构建零影响（无人 import 新模块）。
- 复刻层校准：对落库 `TskXLLIPLSAtan1Leaf0` 的 43 条 sqrt 证书**逐条 bit-exact**
  （43/43，含树内 25 + guard 18 的内核消费顺序）；六个导数表达式对真导数
  FD 交叉验证 8 点全对、解析镜像 30 随机点 × 33 项 990 检查零失败。
- 数值出处全部本车道实测（脚本进快照），与 `nli-rest-math-audit` 的工单值一致
  （hmono +0.1310985、strip +0.1537、edge 端点值 2.4128e−6）。
