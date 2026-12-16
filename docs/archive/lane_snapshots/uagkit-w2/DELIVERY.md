# DELIVERY — uagkit-w2 接管 uagkit-w1 的 K14 收尾

- 车道：uagkit-w2（接管 uagkit-w1，其会话失联；w1 工件已全量复制至本快照目录）
- 工单：K14 = `UAGHHBM_p30`（LA30，本体 1,585 HOL 冻结）缺的 2 条 inline
  `is_scs_v39` restriction 事实（`restrictionCs1V39` / `restrictionCs2V39` 版）真证
- 基线：HEAD `3cb72c17`，单文件 `lean/Kepler/Text/LocalAuto30.lean`
- 产物：`patch.diff`（终版，19,305 B，替代 w1 初版；初版存 `patch.w1-initial.diff`）
- 主仓 tracked 零改动（会话初 `git -C <repo> apply` 误将初版 patch 打进主仓工作树，
  当轮即 `git checkout` 还原并复核，见 Evidence.md §6）

## 交付内容

LA30 新增 11 个 private 件（HOL 中均为 `REWRITE_TAC[is_scs_v39;scs_v39_explicit;
override]` + `RESA_TAC` 的 inline 子目标，非命名引理）：

| 件 | 角色 |
|---|---|
| `psort_symm_p30` | HOL `Terminal.psort_sym`（UAGHHBM.hl:2575 内联） |
| `override_symm_p30` | override 单 cell 保对称（内联子目标） |
| `periodic2_override_p30` | HOL `PERIODIC_PSORT` 闭包（hl:2550/2566 内联） |
| `am_psort_p30` / `bm_psort_p30` | psort 等格点对 `am`/`bm` 不可辨（`a/b_psort_p30` 的伴随件） |
| `J_eq_of_psort_p30` | psort 等格点传输 `s.J` |
| `psort_diag_succ_p30` | 对角后继格点 ⇒ 边对（ncard 合取支的内联分析） |
| **`isScs_restrictionCs1V39_p30`** | **目标件 1/2**：cs1 restriction 全部 21 合取（`ham : s.am i j ≤ c` 覆盖 `am ≤ bm'` 链，`h2`/`hJ` 处理被覆写的唯一 psort 格点） |
| **`isScs_restrictionCs2V39_p30`** | **目标件 2/2**：cs2 restriction 全部 21 合取（`hbm : c ≤ s.bm i j` 覆盖 `am' ≤ bm`，`hij`/`h1` 给离主对角界，`hJ` 杀 J 值支，`hedge` 清算 ncard 比较） |

另按 w1 原 patch 更新 Section H `UAGHHBM_p30` 的 NEEDS 注记（陈述一字未改，
`UAGHHBM_p30` 仍 `sorry`，本体未解冻）。

## 相对 w1 初版的改动（12 处编辑，4 类）

w1 初版为编译前快照；其末轮编译 23 error（本车道首轮复现逐条一致，logs/build3.log）。
修复：

1. `rw [if_pos/if_neg h, if_pos/if_neg h]` 双写 ×4（cs1 对称支 2、cs2 对称支 2）——
   `rw` 重写全部同实例匹配，第二个 rw 无模式可匹配（AGENTS.md 雷区 6 同类）。减为单次。
2. `obtain ⟨…21…⟩ := hs` 的 `cases` 语义消费掉 `hs`，下游 14 处引用报
   unknownIdentifier——在 cs1/cs2 两处 obtain 后各重组一行
   `have hs : isScsV39 s := ⟨hd, …, hcard⟩`（21 项 And 原序，`isScsV39` 定义在
   LocalAuto1.lean:360）。
3. calc 方向 ×3：1334/1359 的 `am/bm_psort_p30` 缺 `.symm`（calc 首步是
   `s.a? x y = s.a? i j` 方向）；1500 的 `bm_psort_p30` 多 `.symm`。这三处被第 2 类
   错误遮蔽，本轮预判修复。
4. `(hch x y).2.2.1` 多取一层投影 ×2（应为 `.2.2`，即 `bm ≤ b`）；
   `override_symm_p30` 的 psort 对称内联 `rw [psort_symm_p30 k x y]` 方向反 ×1
   （改用 `←`，目标内是 `psort k (y, x)`）。

修复后 w1 证明路线全绿，**无路线级错误**——数学结构（psort/override 重写 + 21 合取
逐支 bash）与 HOL 原版一致，仅上述 Lean 战术层修错。

## 验收证据（详见 Evidence.md）

- 直编 `lean -R /tmp/uagkit-w2/src -o … LocalAuto30.lean`（**禁 lake build** 遵守）：
  RC=0、**error 0**（pit 14 双检之一）；唯一 warning = 本体 `UAGHHBM_p30` 的
  `declaration uses sorry`（基线即存在，未触碰）。
- 探针（同文件 namespace 内 `#print axioms`，logs/probe2.log）：
  - `isScs_restrictionCs1V39_p30` = `[propext, choice, Quot.sound]`（标准三）
  - `isScs_restrictionCs2V39_p30` = `[propext, choice, Quot.sound]`（标准三）
  - `UAGHHBM_p30` = `[propext, sorryAx, choice, Quot.sound]`（本体未解冻，预期）
- SORRY 计数：HEAD 4 → patched 4（3 处注释 + 本体 1），**零净增**；
  9 个 helper 全 private 全真证。
- 终版 patch 对 pristine HEAD `git apply --check` 通过、应用后与修复文件逐字节一致。
- 编译峰值 RSS 5.8 GB / 5.0 s；编译前 pressure=1、lean 并发 ≤2，全程错峰。

## 「本体仍未解冻、这 2 件解锁了什么」备注

- `UAGHHBM_p30`（LA30:1204 区域）仍是 `sorry`，本体 1,585 行 HOL fork 分析
  （UAGHHBM.hl:2501-4095）未动。
- 本次 2 件清掉了 Section H NEEDS 中「`isScsV39 (restrictionCs1V39 s i j c)` /
  `isScsV39 (restrictionCs2V39 s i j c)` not present in any importable lane」这一
  **输入缺口**：`subdivV39` 四分支（`c ≤ s.a` / `c ≤ s.am` / `c < s.bm` / `c < s.b`）
  各自 transfer 论证所需的两个 restriction 的 `is_scs_v39` 现已可引
  （cs1 用 `ham`，cs2 用 `hbm`，均落在对应分支可用的假设集内）。
- 剩余阻塞：`subdivV39` 四分支 fork 分析 + Sections D–G 边 bookkeeping
  （NEEDS 注记已同步更新口径）。
