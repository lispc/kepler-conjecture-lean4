# DELIVERY — sf77draft-w1

- 车道：sf77draft-w1 ｜ 基线：主仓 `aacaf3e5` ｜ 状态：**完工，只起草未立案**
- 主仓 tracked 零改动（全程 `git status` 仅既有场外件
  `?? lean/Kepler/A2QITNPEAGlue.lean`）；scratch worktree `/tmp/sf77wt`
  已 `remove --force` 清净。

## 交付物

| 文件 | 内容 |
|---|---|
| `PROPOSAL.md` | §77 全文草案（编号已核实：现最大号 §76 @docs:4186） |
| `patches/77-funlist-dual-table.patch` | 规范化 diff（+13/−9 单 hunk，LA22 单文件；worktree `git diff` 产出，反向 `git apply --check` 实测过，无时间戳） |
| `drafts/SF77-da-db-fill-probe.lean` | kit4 证明体 da/db 机械改名仿真探针（验净原文） |
| `VALIDATION.md` | patch 规范化记录 + 探针 A/B 全程 + **.lake symlink 事故披露** + 局限声明 |
| `PROGRESS.md` | 步骤台账 |

## 核心结论

1. **差槽（判 A：移植误植）**：LA22:1333 现形把 HOL 双表（terminal.hl:1002 /
   OCBICBY.hl:2101，a/b 两 funlist 默认 = 两个独立 real）塌缩为单 d 一值三用
   （打包 d + 两表默认），外加 `(a b : ℕ × ℕ → ℝ)` 幻影尾参；注册表 23 件
   funlist 系默认全 ≥ 2 > 0.9，与单 d 形**零统一**（w1asm-w2 route_a_dead
   探针 + 本车道普查双证）。空 J 特化形与其余七前提逐槽忠实。
2. **消费面普查修正**：全量 = **23 件**（trio 3T1/3T5/3M1 + 兄弟 20）；
   w1asm-w2/la2027「trio+16」系「等 16 条」非全量口径，漏 5I3/5M1/5M2/4M2。
   kit1/kit3 已核实零引用现名（绕开成立，波 1 无冲突）。
3. **修后预期（/tmp 双探针全绿）**：探针 A = patch 后 LA22 单模块 typecheck
   exit 0 零 error；探针 B = kit4 体 da/db 机械改名即插，`#print axioms`
   标准三。修后语义为旧形严格泛化（da=db=d 还原旧形），零翻案风险。
4. **立案建议**：判 A（移植误植）· 分级 B（语句修正，低风险）。闸形态给
   编排者二选一：合并单闸（拆分+kit4 灌证，即日文件级 sorry 89→88）或双闸
   串行（先陈述 patch）。落位：patch →
   `docs/statement-fix-proposals-patches/77-funlist-dual-table.patch`，正文 →
   `docs/statement-fix-proposals.md` 追加 §77。

## 给编排者的复核要点

- 复核 patch 三处语义点：① `(da db : ℝ)` 取代幻影 `(a b : ℕ × ℕ → ℝ)`
  （位次不变）；② 五条假设表项 d→da/db；③ 结论槽两处 funlistV39 默认换
  da/db、打包槽 d 不动。docstring 同步翻新。
- 本车道发生过 `.lake` symlink 事故（untracked 依赖区，非 tracked；并行过程
  已重建完好，本车道补修 checkout 残留一处）——规程增补「worktree 内禁
  lake」已写入 VALIDATION.md §3，建议纳入车道手册。
