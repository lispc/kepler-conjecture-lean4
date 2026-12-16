# DELIVERY — `ox-leaf-share-pilot-w1`

> 车道 2026-12-05（编排者派发，用户明批「发」）。唯一目标：钉死 Ox 叶量产的 per-leaf
> 口径 —— **9.77 s（marginal，共享 data+facts）还是 15.7 s（每叶重编 data+facts）**。
> 做法：把当前 monolithic bench 逐字拆成「共享 data/facts 模块 + 薄叶模块」实编实测。
> 工作目录 `/tmp/ox-leaf-share-pilot-w1/`；主仓 tracked **零改动**（patch 不落、不 commit）；
> 池未写入任何新 olean（共享模块 olean 只在 `/tmp/.../out/`，sha 见 §7）。
> 基线 HEAD `689c460a4`（上一落库 `338601de0`）；Lean 4.32.2；单 lean、`nice -n 19`、
> `/usr/bin/time -l`；无 `lake build` / `auto_gate.sh` / 地图仪器；未动 certtm / TM3 /
> Mono\* / D 层 / 585。M-05 车队实测占 2 lean，本车道严格 1 lean，guard 全程无等待
> （`logs/guard.log` 不存在 = 从未触发等待）。

## §0 判词

**SHARE-NO-GO（限「每债一个共享 data/facts 模块 + 每叶一个独立薄模块」布局）。**
每叶独立模块 real = **13.83–14.37 s**（c00 **14.37**、c01 **14.24**、slack 面 13.83、
生产形 full leaf **14.08**），按闸的 14.0 线判 NO-GO；离 11.0 的 OK 线更远。

但 **NO-GO 机制与工单预设相反**（关键勘误）：

- **不是**「data 在 import 时被重检」：import 共享 data olean 的增量 ≈ **0 s**
  （`OxShareNull` 4.20 vs 同 import 集无 data 的 `OxNullBase` 4.23；kernel 重展开 data 脊
  仅 **+0.14 s**：`OxDataProbe` 4.34）。
- 真实构成 = **固定 Mathlib import 地板 4.07–4.17 s/进程**（`import Mathlib` 单独实测）
  + Kepler checker 链 +0.06–0.16 + **每叶 decide 9.63–10.17 s**。
- **9.77 口径只作为「同进程/同模块内追加一叶」的边际成立**：两叶同模块实测
  **25.84 s = 15.69（单叶 mono）+ 10.15（第二叶边际）**。
- **15.7 口径**（mono，每叶重编 data）同条件复现 **15.69 s**（对基线 15.68 偏 +0.06%，
  RSS 7.79 GB 对 7.80 GB）。
- 共享 data 架构的真实收益 = 只省掉 data/facts 的 **1.68 s** 重展开（15.69→14.1，
  **−10%**），**不是** 15.7→9.8 的 −38%。

## §1 逐文件实测（同一批、单进程串行、`/usr/bin/time -l` 原始值）

| tag | 文件 | real s | user s | sys s | maxRSS | 内核 |
|---|---|---:|---:|---:|---:|---|
| `oxsharedata` | `OxShareData`（共享 data+facts，编译一次，`-o`） | **6.22** | 5.85 | 2.66 | 6.01 GB | 仅 2 条 linter warning |
| `oxnullmathlib` | `import Mathlib` 空模块 | 4.07 | 2.05 | 2.05 | 5.46 GB | — |
| `oxnullmathlib_rep` | 同上复跑 | 4.17 | 2.06 | 2.11 | 5.47 GB | — |
| `oxnullbase` | 同 3 个 landed import，无 data | 4.23 | 2.08 | 2.16 | 5.57 GB | — |
| `oxsharenull` | `import OxShareData`，无 decide | 4.20 | 2.09 | 2.13 | 5.57 GB | — |
| `oxdataprobe` | shared cert 脊 kernel 重展开（`.length = 449`） | 4.34 | 2.07 | 2.30 | 5.58 GB | `[propext]` |
| `oxshare_leaf_c00` | 叶 c00（`pCheckFuseTPS = true`） | **14.37** | 11.84 | 2.67 | 7.55 GB | `[propext]` |
| `oxshare_leaf_c00_rep` | 叶 c00 复跑 | 14.19 | 11.90 | 2.41 | 7.56 GB | `[propext]` |
| `oxshare_leaf_c01` | 叶 c01（真实第二叶） | **14.24** | 11.99 | 2.39 | 7.58 GB | `[propext]` |
| `oxshare_leaf_slack_c00` | 第三消费面 `pSlackXNTS = some true`（同 c00 数据，**非独立叶**） | 13.83 | 11.66 | 2.31 | 7.53 GB | `[propext]` |
| `oxshare_leaf_c00_full` | 生产形 c00：decide + `pCheckFuseTPS_validA` 标准三终端 | 14.08 | 11.94 | 2.30 | 7.56 GB | `t: [propext]` / `validFuse: std3` |
| `oxmono_control` | **原 monolithic bench 逐字节副本** | **15.69** | 15.41 | 2.63 | 7.79 GB | `[propext]` |
| `ox_two_leaf` | data + c00 + c01 同模块（边际控制） | **25.84** | 25.15 | 3.01 | 7.94 GB | 两叶均 `[propext]` |

`std3` = `[propext, Classical.choice, Quot.sound]`。全部 RC=0、`error` 计数 0、**零 `sorryAx`**
（原始 stdout 见 `logs/<tag>.out`，完整 time 输出见 `logs/<tag>.err`）。

## §2 分解（所有三项闭合校验通过）

| 组件 | s | 证据 |
|---|---:|---|
| Mathlib import 地板（每进程固定） | **4.07–4.17** | `import Mathlib` 空模块两次 |
| Kepler checker import 链（PackedFuseTight + Kit + AtanHalf） | **+0.06–0.16** | `oxnullbase` 4.23 − Mathlib 4.07/4.17 |
| 共享 data olean import（6.9 MB） | **≈ 0**（−0.03，噪声内） | `oxsharenull` 4.20 − `oxnullbase` 4.23 |
| shared cert 脊 kernel 重展开 | **+0.14** | `oxdataprobe` 4.34 − `oxsharenull` 4.20 |
| data+facts 精化（**只有 mono 付**） | **1.68** | 上车道 `t_base` 5.91 − `oxnullbase` 4.23 |
| decide（mono 边际） | **9.78** | 15.69 − 5.91 |
| decide（共享布局每叶） | **9.63–10.17** | leaf − 4.20：c00 10.17 / rep 9.99 / c01 10.04 / slack 9.63 / full 9.88 |
| 同模块第二叶边际 | **10.15** | 25.84 − 15.69 |

校验：`4.23 + 1.68 + 9.78 = 15.69` ✓；`4.20 + 10.17 = 14.37` ✓；
`15.69 + 10.15 = 25.84` ✓。共享布局的 decide 不比 mono 边际慢（差值在 ±0.4 s 噪声内）。

## §3 为什么 9.77 不能当独立叶模块的 real

- 上车道 9.77 = `15.68 − 5.91`，而 5.91 本身 = **4.23 import + 1.68 data/facts**。
  也就是说 9.77 从来不含 import 地板；把 9.77 当 standalone per-leaf wall time，
  对每叶**少算 4.2 s**。
- 共享 data 只消掉 1.68 s 中的精化部分（import 时 data 重检 ≈0、kernel 重展开 +0.14），
  所以 15.69 → **14.1**，不是 9.8。
- 要 standalone 叶 ≤11.0 s，必须同时消掉 4.07 s Mathlib 地板（占固定开销 96%）
  或把 decide 从 ~10 s 砍到 ≤6.8 s。前者需要 **Mathlib-free 的 checker/data 岛**
  （结构性重构，会改 import 布局与定义所在模块，超出本 pilot 授权）；后者是 checker
  算法/数学问题，本车道不判。

### 变体尝试（工单 §4 要求）的处置

- `opaque`：**不可行** —— kernel 不能展开 opaque 常量，`decide +kernel` 无法归约
  checker（只剩加 `axiom`/`native_decide` 的路，禁造边）。
- `abbrev`：把 449 节点项内联进叶的定理**类型**，每次使用重新精化，严格更慢。
- 预求值常量：Lean `def` 没有编译期值缓存，olean 存的是项；不存在「已求值」表示可加载。
- 因此改用更干净的 A/B 定位：`oxsharenull` vs `oxnullbase`（import 增量 ≈0）+
  `oxdataprobe`（data 脊重展开 +0.14）—— 直接证明「real 高」不是 data 重展开。

## §4 发射器定价 recommendation

**三档口径（实测）**：

| 布局 | 每叶 real | 每债一次性 | 说明 |
|---|---:|---:|---|
| A. mono（每叶模块内联 data+facts） | **15.69** | 0 | 上车道 15.68 同条件复现 |
| B. 共享 data 模块 + **每叶独立薄模块** | **14.08–14.37**（用 14.1） | **6.22** | 只省 1.5 s/叶（−10%） |
| C. **每债一个模块：data+facts+该债全部叶定理** | **9.78–10.15 边际**（用 10.0） | 6.22 | 唯一能接近 9.8 的布局 |

- **按 9.8 定价只在布局 C 成立**（同进程边际；两叶实测 10.15，不是 9.77）。
- **布局 B 必须按 14.1 定价**；单看 14.1/15.7 = 0.90，**不是** 9.77/15.7 = 0.62。
- **盈亏平衡**：布局 B 相对 mono 每叶只省 ~1.5 s，共享模块每债 6.22 s ⇒ 需
  **≥4–5 叶/债**才不亏；2–3 叶/债的布局 B 比 mono **更慢**。
- **107 投影重定价**（未知叶数，按比例换算）：
  - 旧「9.77 口径」3,500–6,100 CPU·h 若指布局 B ⇒ 实际 **≈5,050–8,800 CPU·h**
    （×14.1/9.77 = 1.44；≈ mono 投影 5,650–9,800 的 0.90×）。
  - 布局 C ⇒ **≈3,580–6,240 CPU·h**（×10.0/9.77 ≈ 1.02–1.04），旧 9.8 投影基本可用。
- **共享模块最小形态**：该债实际用到的 cert/`wOf`/`litTab`/`L` 辅助定义 + 叶终端消费的
  全部 facts（`wOf_le`、`wq_nonneg_*`、`lit7P_guardL`、`lit7P_wfQ`、`vocab_*`），
  全部 `def`/`theorem`，**不含 checker 证明、不得 `opaque`**。import 增量 ≈0，
  所以共享模块可以「胖」（本 bench 连 3 个未用 cert 变体一起塞进去，加载仍 ≈0）；
  唯一成本是每债 6.22 s 的一次编译（含 6.9 MB olean 写盘）。裁剪未用 cert 只省
  每债一次性成本，不改 per-leaf 判词。

## §5 闸与纪律

- 单 lean 串行：`pgrep -x lean` 起跑前 ≤2（M-05 占 2），本车道同时只 1 个；
  `kern.memorystatus_vm_pressure_level` 全程 1；`guard.log` 无等待记录；
  实测 maxRSS 峰值 7.94 GB < 24 GB。
- 全部 `cd lean && nice -n 19 /usr/bin/time -l lake env lean [-R <lane>/root] [-o <out>] <单文件>`；
  编译 olean 时 Lean 要求源在 `-R` root 内（否则报 "input file … must be contained in
  root directory"），故共享模块用 `-R /tmp/ox-leaf-share-pilot-w1/root -o /tmp/.../out/...`；
  叶/null 不写 olean，与上车道 bench 条件一致。
- 主仓 tracked 零改动（`git status --short` 空）；池零写入；无 `lake build` /
  `auto_gate.sh` / 地图仪器；车道收线时本车道 lean 进程 **0**。
- 源文件逐字复用：`OxShareData` = `s_fuse_c00.lean` 第 1–553 行（diff 为空）；
  `OxMonoControl` = 原 bench 逐字节副本（diff 为空）。

## §6 结论一句话

**per-leaf 口径既不是 9.77 也不是 15.7：独立薄叶模块 = 14.1 s（Mathlib import 4.1 +
decide 10.0），9.77 只是同模块追加叶的边际（实测 10.15），15.7 是 mono。共享 data/facts
确实不被重检/重精化（省 1.5 s），但拿不到 9.8；要 9.8 必须把同一债的叶放进同一模块。**
