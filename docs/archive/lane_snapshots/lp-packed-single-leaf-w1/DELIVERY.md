# DELIVERY — lp-packed-single-leaf-w1（单叶 packed 表示 A/B）— 阶段完成

- 日期：2026-11-18；主仓 HEAD `4f9e12cd`（工作树仅他人 docs 改动，本车道零接触零新增文件）。
- 范围：只对 `T114084514923t0000` 单叶做 packed 表示 A/B。未派下级 agent；
  未改 `Kepler.LP.ColMajor`/`LPCert`/`bound`/`dual_check` 的陈述与语义；
  未动 LP/D 证书层；无车队化；所有实验在 /tmp（工作区 `/tmp/lp-packed-single-leaf-w1/`）。
- 硬约束：零新增 sorry/axiom/admit/native_decide（含全部 /tmp 探针；P0 用 `trivial` 闭合地板）。

## 0. 结论（预注册门槛逐条判定）

| 门槛 | 预注册 | A2 实测 | 判定 |
|---|---|---|---|
| olean | ≤ 50% × A0 | **1.87% × A0（53.4× 缩小）** | ✅ |
| wall | ≤ 1.3× A0 | **0.89× A0（更快）** | ✅ |
| 公理 | bound 恰标准三、dual_check 恰 [propext] | 逐字节相同 | ✅ |
| 陈述 | 定理类型与 A0 逐字一致 | `#check`×6 + `#print axioms`×6 全输出逐字节 diff 为空 | ✅ |
| RC / error | RC=0、0 error | Data/Assembly 两次编译均 RC=0、0 error | ✅ |

**⇒ 单 Nat packed 表示（A2）按预注册标准合格，建议进入用户讨论：是否立项
「socert.py 生成器 packed 发射通道」车道（车队级重构，非本车道权限）。**
外推须注明 nnz/D 分布差异（audit §4.4）：本叶 664v×2767r×3202nnz、D 233 bit、
Y 最大 231 bit；915v 级叶 Y 均值更小、D 更宽，packed 收益只增不减（信息论
payload 与 olean 现形同比例）。

## 1. A/B 表（同机、全局锁、nice -n 19、lean 4.32.2、同一 mainpath 环境）

叶模块 wall（两次编译均值；单次见 Evidence E2/E3）：

| 臂 | Data wall s | Data maxrss GB | Asm wall s | Asm maxrss GB | 叶 wall 合计 | 叶 olean B |
|---|---|---|---|---|---|---|
| **A0 控制**（现状字面量） | 23.80 | 6.54 | 14.80 | 7.38 | **38.60** | **19,404,032**（Data 19,333,584 + Asm 70,448） |
| **A1 ByteArray 字面量** | —（基础探针失败弃臂） | — | — | — | — | 40,000 字节载荷 → 37,049,720 B olean（P2c） |
| **A2 单 Nat 容器** | 21.82 | 6.61 | 12.41 | 7.25 | **34.23** | **363,216**（Data 292,768 + Asm 70,448） |

- olean：Data 292,768 vs 19,333,584 = **66.0×**；整叶 363,216 vs 19,404,032 = **53.4×（1.87%）**。
- wall：叶合计 34.23 vs 38.60 = **0.89×**；两臂均低于各自基线（解码成本 < 省下的字面量 elaboration）。
- RSS：同一量级（6.5–7.4 GB），无回归。
- olean 尺寸两次编译逐字节一致（cmp 四对全过）；A0 Bench.olean 19,380,280 B 复刻
  历史 CALIB 19,380,352 B（差 72 B，同口径）。

A2 编码细节：cs 7072 个 base-2^64 sign-magnitude 位（56.6 KB）、b 2767 位（22.1 KB）、
certY 2767 个 base-2^256 槽（86.9 KB，值 ≤231 bit）；certD/certG/d 保持字面量。
私有无债解码器（`u64/u256/dz/takeColL/skipCol/regroupCs`，全结构性递归）内嵌叶
Data.lean；Assembly.lean 与 A0 **逐字节相同**（cmp 过）。生成器：`scripts/gen_a2.py`。

## 2. 验收证据（本车道亲跑）

- **类型/公理**：`probes/ProbeAxioms.lean` 两臂各跑一次，剥除 time 尾部后全输出
  **逐字节 diff 为空**（a0_probe_full.txt vs ProbeAxioms_a2.out）。bound=
  [propext, Classical.choice, Quot.sound]、dual_check=[propext]、base/cols=[propext]、
  gamma_lt 无公理、bound_lt=标准三。
- **数据等价（机器对账，非信任面）**：python 独立解析 A0 五元组 ↔ A2 容器解码
  逐值比较：cs/b/certY/certD/certG **全部相等**（DELIVERY 附录命令见 Evidence E5）。
  信任面变化 = 新增「生成器编码 ↔ 解码器」对账点；决定论闭合（decide 在解码数据上
  重放成功 + 陈述逐字节同 + 公理面同），任何编码漂移 = 编译期 decide 失败。
- **0 error 双检**：四份叶编译日志 RC=0、无 error 行；`#print axioms` 探针 0 error。

## 3. A1 弃臂记录（预注册基础探针失败 ⇒ 不硬做）

- P2：`ByteArray.get/get!/size` 内核可归约 ✓（小例 decide 全过）。
- **P2c：40,000 字节 `⟨#[...]⟩` 字面量 → olean 37,049,720 B（≈926 B/字节）**——
  Array UInt8 字面量在 olean 走完整对象图序列化，比现状列表形（≈4800 B/nnz 折算、
  小整数 ~300–600 B/项）**更差 2×**。A1 的存在前提（packed 字节容器省 olean）被证伪。
- P2d（String 字面量变体）：两轮探针未出干净数（转义/归约问题），主动终止，
  记 UNRESOLVED；即使可行其信息密度与 Nat 相同（1 B/8 bit），无追加价值。

## 4. Phase 0 附属发现

- P0：trivial 地板 ~504 B/定理（250→128,576 B；1000→506,576 B）。骨架叶
  ~19 KB/sorry **不是**每声明地板 ⇒ audit C4 方向修正：sorry 专属开销
  （环境扩展条目/goal 态），对闭合叶账本无杠杆（与 audit 结论一致）。
- P3：Nat `%`/`/` 解码链内核成本数量级 = 秒级（2767 字段 × 256-bit 槽边际 +2.3 s；
  字面量基线 11.09 s/708k-bit 以十进制求值为主）。hex 字面量仅省 10%，不采用。
- A3（分片 decide）**跳过**：A2 wall 已低于 A0，CPU 侧无追加决策价值；
  磁盘墙（olean）已由 A2 回答，不为可选臂牺牲主臂预算（工单允许）。

## 5. 交付物索引（快照 `~/c17_backup/lane_snapshots/lp-packed-single-leaf-w1/`）

- `DELIVERY.md`（本文件）/ `Evidence.md`（E1–E5 数据表与出处）。
- `b/START.md`；`scripts/`（with_lock/compile_one/build_a0/build_a2/gen_a2/repeat_runs/sync_snapshot）。
- `lean/`（A0 源：Data/Assembly/Bench + Cert/ColMajor 拷贝）、`a2/`（A2 源）。
- `probes/`（P0/P2/P2c/P2d/P3 全部 .lean/.out；ProbeAxioms 两臂输出；a0_probe_full.txt）。
- `logs/`（a0_*、a2_*、*_r1 复测、lock.log；rerun/ 下 4 份复测 olean）。
- `patches/patch-draft-a2-data.diff`（A0→A2 Data.lean 全量改写草案，a/lean b/lean
  双侧头；Assembly 零改动。**草案，不落库、不代表已批准改造**）。

## 6. 边界与未决

- 单叶 A/B，外推为生成器级决策的输入而非结论；车队级改造需用户明批车道。
- A2 表示的信任故事：解码器属叶内私有 def（非 `Kepler.LP.ColMajor`），若车队化
  其归属/对账纪律需随生成器车道一并设计。
- A2 进一步优化空间（不阻塞结论）：certY 改 varint 可再省 ~40 KB；
  叶 wall 已占优，进一步优化 olean 只剩 <15% 余量。
- P2d String UNRESOLVED（非关键）。其余探针全绿。
