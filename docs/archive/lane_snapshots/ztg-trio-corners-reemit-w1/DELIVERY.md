# DELIVERY — `ztg-trio-corners-reemit-w1`

2026-11-28。工作区 `/tmp/ztg-trio-corners-reemit-w1/`；快照
`~/c17_backup/lane_snapshots/ztg-trio-corners-reemit-w1/`。
**零手写 Lean**：交付物是既有 tracked 源 + 证明策略修复的独立编译验证（生成器/后处理审计脚本随附）。
**主仓 tracked 零改动**（本车道只读主仓；全部写操作在 `/tmp` 与 `~/c17_backup` 下），未 commit/push，
未跑 `lake build`/全树构建/证书农场，未新增 axiom/sorry/admit/native_decide，未改任何既有陈述/定义。

## 0. 判词 — DONE（可落库候选 = 1 个纯新增文件）

| 验收项 | 旧（199 代，快照） | 重发版（本车道） |
|---|---|---|
| 单文件 `lean -o` 编译（4.32.2） | RC=1，errors=101 | **RC=0，errors=0** |
| `#print axioms` | （未审，模块未过） | **509/509 = `[propext, Classical.choice, Quot.sound]`，`sorryAx` 0** |
| 覆盖（36 角 × 4 项式） | 旧 `check_cover.py` 不可执行（ERRATA-2） | **144/144**（解析发射文件本身） |
| 36 角陈述 | — | 与旧版**逐字节相同**（36/36）；144 term 中 127 条相同，17 条（term 4）修正为正确界 |
| 数值真值（3 个 `hminus` 样本） | term 陈述 **17/144 为假** | **0/144 为假**；角 `gamma4fgcy>0` 0/36 反例 |

→ 101 errors 不是数学问题，是 199 代发射器的**陈述级缺陷**（下节）；按 §7.2 不判任何 NO-GO。

## 1. 根因（与派单假设不同：不是 `linarith` 原子配对）

**主因 = `trio_gen_corners.py::tuples_of_corner` 的 S 列表末两位错排列。**
正确的 12 个 S 位置 = vol4f 的 4 个 `solY` 参数 × `{b, σ(b), τ(b)}`，其中 σ、τ 是
`SphereKit.solY` 的两条置换（1-index：`y2 y3 y1 y5 y6 y4` / `y3 y1 y2 y6 y4 y5`）。
生成器第 4 个参数的第二个/第三个三元项写成了
`(V1,V5,V3,V2,V0,V4)`、`(V5,V3,V1,V4,V0,V2)`（正确：`(V1,V5,V3,V4,V2,V0)`、`(V5,V3,V1,V2,V0,V4)`）。

后果（`out/rootcause_report.txt`，全部断言 PASS）：

- **34 个 term-4 三元组次序错，31 个原子集合错**（144 条 term 中仅 term 4 受影响）；
- **17 条 term 陈述在 3 个 `hminus` 样本为假**（恰为奇数角 `*_4`，与旧编译 17 条
  `linarith failed` 一一对应）；其余 14 条只是原子集合被换但仍偶然为真；
- 所以旧证明的失败是**正确行为**：目标原子与 bracket 假设不是同一批原子，
  linarith 的“原子配对失败”只是症状，换任何 tactic 都关不上；
- 最小 repro（E-6）：角 1 term 4 真值 `0.61598946…`，旧界 `[0.47137959, 0.47148205]`（假），
  新界 `[0.61594183, 0.61603652]`（真）。

**次因（3 个机械缺陷，旧版同时存在，重发版已修）**

1. `have hf1 : lmfun (2 / 2) = 1 := by rw [lmfun]; norm_num` 留 `(if 1 ≤ h0 then … ) = 1`
   → `by norm_num [lmfun, h0]`（与已落 `ZTGG4Corners.lean:4645` 同款）；
2. 末行 hnum `norm_num [ztgW, ztgM, bankGenMid]` 留 `aSpine5 + bSpine5 * D < …`
   → 补 `aSpine5, bSpine5`（与已落 `ZTGJoint0000Corners.lean:749` 同款）；
3. S8 角 `have hv : volY … = Real.sqrt (deltaX … 8 …) / 12 := rfl` 不成立（`√8*√8` 不是 defeq 8）
   → `unfold volY volXf; rw [Real.mul_self_sqrt (by norm_num)]`。

**修法（即派单建议的 per-term 策略，已在交付源中）**：每条 `ztgcTrio_s{ci}_{k}`
`unfold solY` → `simp only [eq…]` 把 solY 展开的 3 个 dihY 原子**各自**归一到其 orbit
代表（`ztgcTrio_eq*` 由 `ztg_dihY_sym26/23/sym_psi` 链给出）→ `linarith [T_a.1, T_b.1, T_c.1]`
直接消费具名 bracket；**不再依赖自动原子配对**。`check_cover_v2.py` 对每条 term
重放该归约并核对“目标原子集合 ≡ 假设 bracket 集合”，**144/144，0 问题**。

## 2. ERRATA

1. **ERRATA-1（标的，影响 `ztg-joint6-prep-w1` 的 E-3/E-5 与 GO 判词的前提）**：
   “正确代 = 199 atoms、36 角需求 199 orbit、176 代只枚举了 3 个 solY 位置所以是错的” **不成立**。
   正确的 12 位置枚举 = **440 原子 / 176 orbit**（closure 652）；把这 176 orbit 与已落
   176 代 rep 并进同一 GENS 并查集：orbit 数 176，**每个 orbit 恰含 1 个已落 rep**（E-3/E-4）。
   199 代多出的 **23 个 rep 全部落在正确 closure 之外且全含 HM** —— 它们正是上述
   S[10]/S[11] 错排列的产物（也解释了 199 代 THM = 59×3 vs 已落 52+52+50 的 +23）。
   PREP 的“23 NEW atoms”= 这 23 个虚 orbit。**已落 176 代模块无需替换。**
2. **ERRATA-2（工具）**：快照 `check_cover.py` 不可执行（`NameError: EQNAME`；它 `exec` 的
   生成器头部不跑 `emit()`，EQNAME 恒空，任何 path 非空的 slot 都会被判 problem）。
   其记录的 “terms checked: 144 problems: 0” **不能作为证据**。本车道交付
   `src/scripts/check_cover_v2.py`（只解析已发射文件 + 已落 T 模块）。
3. **ERRATA-3（状态归因）**：`ztg-joint6-trio-w1/STATUS` 的 “Corners RC=1(101)” 属实，但
   “hoisted term 引理 linarith 原子配对失败（solver 行为/上下文相关）”是**症状归因**；
   `lean/legacy/Kepler/Text/ZTGTrioCorners.lean`（tracked，HEAD `e475ca69` 未改）其实已经是
   修正版（176 rep + 上述 4 修复，sha256 `7ca135e6…`）。`.lake-432/.../Kepler/Text/ZTGTrioCorners.olean`
   （48,859,632 B，2026-11-24 12:55）显示当时曾有一次成功编译，但无日志留存；本车道对该 tracked 源
   做了**独立**编译 + 全量审计（48,860,128 B，RC=0）。旧 olean 的 sha256 存 `out/stale_corners_olean.sha256`
   （其本体只存在于主仓 `.lake-432`，未改动）。
4. 17 条假陈述只否定 **199 代发射器的 S 排列**，不外推为数学 NO-GO，也不否定 per-term 路线。

## 3. 交付物

| 文件 | 内容 |
|---|---|
| `src/ZTGTrioCorners.lean` | 重发源（sha256 `7ca135e6…`，4871 行，509 声明：36 c + 144 s + 329 eq） |
| `src/scripts/verify_corners.py` | 静态验证器 V1–V9（结构/覆盖/数值/模型一致性；零 Lean） |
| `src/scripts/check_cover_v2.py` | 覆盖自检（取代失效的 `check_cover.py`）：144/144 |
| `src/scripts/atom_table_audit.py` | 生成器缺陷复算 A1–A6（176 orbit、23 虚 orbit、17 假陈述、最小 repro） |
| `src/scripts/compile_one.sh` | 车道单文件编译脚本（护栏 + PPID 自检 + 无 exec） |
| `out/diff_vs_199gen.txt` | 与快照 199 代 `ZTGTrioCorners.lean` 的完整 unified diff（4800 行） |
| `out/statement_delta.txt` | 陈述级差异：36 角 36/36 相同；144 term 127 相同 / 17 变更（含新旧界） |
| `out/verify_report.txt` | `verify_corners.py` 输出（PROBLEMS: 0） |
| `out/check_cover_v2.txt` | `check_cover_v2.py` 输出（coverage 144/144） |
| `out/rootcause_report.txt` | `atom_table_audit.py` 输出（A1–A6 全 PASS） |
| `out/compile_summary.txt` | 两次编译摘要（RC/errors/RSS/olean/公理） |
| `out/stale_corners_olean.sha256` | 主仓旧 olean 的指纹（取证用） |
| `logs/` | 两次编译全日志（含 509 条 `#print axioms`）、探针日志与探针源、`leanpath.txt` |
| `SHA256SUMS` | 全部交付文件指纹 |

## 4. 复算命令

```sh
# 1) 池（复制式；本车道池内 0 symlink）
cp -Rc <repo>/lean/.lake-432/build/lib/lean/. /tmp/ztg-trio-corners-reemit-w1/pool/
rm -rf /tmp/ztg-trio-corners-reemit-w1/pool/shadow        # 源内 4 条 shadow 软链，勿带入池
test "$(find /tmp/ztg-trio-corners-reemit-w1/pool -type l | wc -l)" = 0

# 2) 编译（模块按源文件所在路径解析；两次都 RC=0）
bash src/scripts/compile_one.sh src/ZTGTrioCorners.lean \
  /tmp/ztg-trio-corners-reemit-w1/pool/Kepler/Nli/Kernels/Ztg/Trio/ZTGTrioCorners.olean

# 3) 静态复核（需 mpmath：用系统 python3，勿加 -I，-I 会屏蔽 user site）
python3 src/scripts/verify_corners.py src/ZTGTrioCorners.lean <repo>/lean/Kepler/Nli/Kernels/Ztg/Trio
python3 src/scripts/check_cover_v2.py src/ZTGTrioCorners.lean <repo>/lean/Kepler/Nli/Kernels/Ztg/Trio
python3 src/scripts/atom_table_audit.py <repo>/lean/Kepler/Nli/Kernels/Ztg/Trio \
  ~/c17_backup/lane_snapshots/ztg-joint6-trio-w1 src/ZTGTrioCorners.lean
```

## 5. 可落库候选

- **新增 1 文件**：`lean/Kepler/Nli/Kernels/Ztg/Trio/ZTGTrioCorners.lean`
  （内容 = `src/ZTGTrioCorners.lean`，sha256 `7ca135e6…`；模块名随路径 =
  `Kepler.Nli.Kernels.Ztg.Trio.ZTGTrioCorners`，内部 namespace `Kepler.Text`，与同目录兄弟模块一致）。
  已在**该模块名下**独立编译 RC=0（olean 48,860,136 B）并回导审计标准三。
- **建议的 6 模块替换清单：空**（0 替换）。trio 的 6 模块中除 Corners 外的 5 个
  （`ZTGTrioCornerF`/`TR`/`THMa`/`THMb`/`THMc`）已落的 176 代即正确表，Corners 已 144/144
  覆盖它们；**不替换、不重编**（`ZTGTrioWide`/`Sym` 已落且不在 6 模块内，同样不动）。
  199 代那套 6 模块（快照）**作废**，不落库。
- 无消费者：不 import 进 `Final`/`Assembly`/任何债务装配（trio 三债仍 `:= sorry`，本车道不碰）。
- 0 新增公理；不进 585 信任基座；`#print axioms` 509/509 标准三。
- 编排者落库验收：模块级 `lake build Kepler.Nli.Kernels.Ztg.Trio.ZTGTrioCorners`（或 §4 岛协议）
  + 亲跑 `#print axioms ztgcTrio_c0 … ztgcTrio_c35`（标准三）。

## 6. 边界与诚实账

- **未改主仓任何 tracked 文件**：开工 HEAD `b9cee5e4`（`git status --porcelain` = 0）；
  本车道在飞期间他车道连落 3 笔（`a74707fb` 加 `Gamma4ConcavePieces`、`e475ca69` 文档、
  `c313c309` LP 章程），期间曾见 1 行 `M docs/priority-queue.md` + 未跟踪
  `docs/def-fix-charters/lp-id-binding/`（**非本车道**产物，后被他车道自行落库）；
  **收线复查 `git status --porcelain` = 0 行**，HEAD `c313c309`。
  `lean/legacy/Kepler/Text/ZTGTrioCorners.lean`、`lean/Kepler/Nli/Kernels/Ztg/Trio/*.lean`、
  `lean/.lake-432` 在 `b9cee5e4..c313c309` 间**零 commit 触碰**（已核）；旧 Corners olean
  sha256 仍为 `283c24b3…`（未改写）。
- 未编译 199 代那 6 个快照模块本身（其历史 `audit_out.txt` 记 199/199 标准三；本次证明其
  **atom 表含 23 个虚 orbit、17 条假陈述**，故不再作为基线；省一次 ~1 分钟/8 GB 的无效编译）。
- 8 条 warning = `simp` 参数 `zero_add` 未用（`out` 里 8 处，cosmetic；AGENTS §7.1-5：不影响 RC）；
  另有生成器重复列举同一 `eq` 的 cosmetic 冗余（如 c0 hD 的 `eq189` 两次）。
- 数值验证是 `[sampled]`（3 个 `hminus` 点）而非 Lean 证据；真正的验收是 RC=0 + 509/509 标准三。
- 未触碰 certtm / 585 信任基座 / Mono* / D 证书层 / 用户保留项；未改 docs（含 `priority-queue.md`）。
