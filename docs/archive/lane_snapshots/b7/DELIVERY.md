# B7 DDZUPHJ — 交付报告

日期: 2026-10-22
车道: AJRIPQN B7（后台 sub-agent；工作目录 `/tmp/p4b7`，HEAD 67a6556b）
范围: **只改** `lean/Kepler/Text/PackingAuto13.lean`（无 import 改动、无第二个文件）
纪律: 不 git add/commit/push，不跑 auto_gate.sh；单 build 串行，无 `-j`/`-K`；
零新增 `sorry` / `axiom` / `native_decide` / `admit`。

## 0. 结论

**DDZUPHJ 已归零**：`:= by sorry` → 完整证明体，陈述逐字未动（diff 中
`theorem DDZUPHJ ...` 各行均为 context，无 `+/-`）。

- PA13 行数：**2495 → 2721**（+226 行净增；`git diff --numstat` = +243 / −17，
  −17 主要是旧 docstring 的过期 NEEDS 叙述替换）。
- PA13 sorry 数：**3 → 2**（仅余 `URRPHBZ2` :364、`SLTSTLO2` :824；
  DDZUPHJ :2493 消失）。无可执行的 `sorry` 残件，无具名骨架。
- 探针标准三：`Kepler.Text.DDZUPHJ` 的 axioms =
  `[propext, Classical.choice, Quot.sound]`，**零 sorryAx**。
- dd 本体不消费任何上游 sorry 件（不依赖 `ROGERS_INTER_V_LEMMA`、
  `MXI_EXPLICIT_OLD`、`SLTSTLO2` 等）；`HD ul = HD vl` 直接由 `NJIUTIU` 的
  `i = 0` 实例给出。
- 构建：PA13 8697 jobs 绿（5:46），PA17 8699 jobs 绿（0:12），
  PackingConcl 8715 jobs 绿（20:48，exit 0）。
- md5 三方一致：`0bab2dd444891ed6f16f7bdb9d7a2677`。

## 1. 陈述（逐字冻结，未改）

PA13:2579（原 :2487；与 HEAD 的 `theorem DDZUPHJ` 签名逐字 diff 为空）：

```
theorem DDZUPHJ (V : Set V3) (ul vl : List V3) (k : ℕ)
    (hs : saturated V) (hp : Packing V) (hk : k ≤ 4)
    (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (hrogers : rogers V ul = rogers V vl) (hdim : affDim (rogers V ul) = 3)
    (hne : mcell k V ul ≠ ∅) :
    mcell k V ul = mcell k V vl
```

## 2. 各 k 支状态（全绿）

| 支 | 状态 | 路线 |
|---|---|---|
| k = 0 | ✅ | `mcell0 = rogers \ ball (HD,√2)`；`hrogers` + `hHD`（NJIUTIU i=0）直接收口 |
| k = 1 | ✅ | 非空给 `√2 ≤ hl ul`；`hHv` 经 `p13_dd_hl_ge_of_omega_eq`；分 `hl (trunc 1 ul) < √2` 两子支：① `TEZFFSK` 给 `trunc 1` 相等 → BARV_3_EXPLICIT 取 `u0=v0, u1=v1`，重写两侧；② 两 `rconeGt` 由 `RCONE_GT_EQ_EMPTY_LEMMA` 归空（`hl(trunc1·)/√2 ≥ 1`），只剩共享 `rogers ∩ closedBall` |
| k = 2 | ✅ | 非空给 `hl (trunc 1 ul) < √2 ∧ √2 ≤ hl ul`；`TEZFFSK` k=1 + `p13_dd_hl_ge_of_omega_eq` + `p13_dd_mxi_eq_of_omega`；`trunc 1` 相等经 `TRUNCATE_SIMPLEX_EXPLICIT_1` 取 `u0=v0,u1=v1`，`rconeGe`/`affGe`/`a` 全部对齐 |
| k = 3 | ✅ | 非空给 `hl (trunc 2 ul) < √2 ∧ √2 ≤ hl ul`；`TEZFFSK` k=2 + `p13_dd_hl_ge_of_omega_eq` + `p13_dd_mxi_eq_of_omega`；`mcell3` 两支 if_pos 后 `trunc2`/`mxi` 对齐 |
| k = 4 | ✅ | 非空给 `hl ul < √2`；`TEZFFSK` k=3（`truncateSimplex 3 ul = ul`）得 `ul = vl`，`rw [heq]` |

## 3. 证明路线（实现层）

公共件：
```
homega : ∀ i, i ≤ 3 → omegaListN V ul i = omegaListN V vl i   -- NJIUTIU
hHD    : hdV ul = hdV vl                                        -- homega 0
hk5    : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4                  -- omega
```
三个新 private helper（全部在 `DDZUPHJ` 之前，仅本文件可见；`:2470` / `:2495` / `:2531`）：

1. `p13_dd_hl_ge_of_omega_eq`：`√2 ≤ hl ul → √2 ≤ hl vl`。
   反证 `hl vl < √2`：`WAUFCHE2` 给 `hl vl = dist (omegaList vl) (HD vl)`；
   `WAUFCHE1` 给 `hl ul ≤ dist (omegaList ul) (HD ul)`；两条 `omegaList`
   经 `OMEGA_LIST_LEMMA` 降为 `omega 3`，`HD` 用 `homega 0`，桥接后
   `√2 ≤ hl ul ≤ dist = hl vl < √2`。
2. `p13_dd_hl_trunc2_ge_of_omega_eq`：`√2 ≤ hl (trunc 2 ul)` 转移到 `vl`。
   对 `truncateSimplex 2 vl` 用 `WAUFCHE2`，对 `truncateSimplex 2 ul` 用
   `WAUFCHE1`，用 `OMEGA_LIST_LEMMA`（k=2）+ `HD_TRUNCATE_SIMPLEX`（j=2）
   把两条距离都化为 `dist (omega 2) (HD)`，`linarith`。
3. `p13_dd_mxi_eq_of_omega`：`mxi V ul = mxi V vl`。
   分 `√2 ≤ hl (trunc 2 ul)`：
   - 真：`conv_lhs/conv_rhs` 分别 `rw [mxi, if_pos …]`，再用 `homega 2`；
   - 假：转移两方向的否定（helper 2 的对称版），两侧都落到
     `Classical.epsilon`；`funext` 后 `homega 2/3` + `hdV` 重写谓词，
     `congrArg Classical.epsilon` 收口。

各支装配统一用 `MCELL_EXPLICIT` 展开（`mcell k = mcellk`），
`conv_lhs => rw [MCELL_EXPLICIT…, mcellK, if_pos hcond]` /
`conv_rhs => …` 分离左右两侧，避免 `rw` 一次展开两侧后 `if_pos` 歧义。
`mcell2` 的 `let a` 用 `dsimp only` zeta 化后重写。

未使用（有意）：`ROGERS_INTER_V_LEMMA`（HD 相等由 omega 链 i=0 免费得到）、
`MXI_EXPLICIT_OLD`、`SLTSTLO2`、`BARV_IMP_LENGTH_EQ_CARD`（`u0=v0,u1=v1`
由显式 truncation 相等 + list injection 直接取）。

## 4. Build 日志（串行，单 build）

| 步骤 | 命令 | jobs | 结果 | 日志 |
|---|---|---|---|---|
| 基线 | `lake build Kepler.Text.PackingAuto13` | 8697 | 绿，6 s（无改动） | — |
| 第 1 次 | 同上 | 8697 | 红（5:42） | `build1.log` |
| 第 2 次 | 同上 | 8697 | 红（5:42） | `build2.log`（含首轮修复后重试） |
| 第 3 次 | 同上 | 8697 | **绿，5:46** | `build2.log` 末段 |
| 下游 | `lake build Kepler.Text.PackingAuto17` | 8699 | **绿，0:12** | `build_pa17.log` |
| 下游 | `lake build Kepler.Text.PackingConcl` | 8715 | **绿，20:48，exit 0** | `build_concl.log` |

（两轮红→绿的具体错误与修法见 §7 雷区 #420–#425。）
内存：全程 `memory_pressure` 空闲 60–69%，未触发 >50% 压力停编译阈值；
未用 `-j`/`-K`；PA13/PA17/PackingConcl 严格串行。
`PackingConcl` 日志中 `GRHIDFA_concl_discharged depends on [propext, sorryAx, choice, Quot.sound]`
是**既有**信息行，与本车道改动无关（PA13 探针为零 sorryAx）。

## 5. 探针

```
'Kepler.Text.DDZUPHJ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.NJIUTIU' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TEZFFSK' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.MCELL_EXPLICIT' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.ROGERS_INTER_V_LEMMA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.WAUFCHE1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.WAUFCHE2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

命令：`cd /tmp/p4b7/lean && lake env lean /tmp/b7probe/probe.lean`
（探针源码在快照 `probe_final.txt`；同内容另存 `probe.txt`）。

## 6. md5 三方一致

```
0bab2dd444891ed6f16f7bdb9d7a2677  /tmp/p4b7/lean/Kepler/Text/PackingAuto13.lean
0bab2dd444891ed6f16f7bdb9d7a2677  ~/repos/kepler-conjecture-lean4/lean/Kepler/Text/PackingAuto13.lean  (只复制，未 commit)
0bab2dd444891ed6f16f7bdb9d7a2677  ~/c17_backup/lane_snapshots/b7/PackingAuto13.lean
```

主仓当前 HEAD = `abf636dd`（Phase 4 prep 批），但其 PA13 在复制前仍是基线
`fcc443d25020d961c44a03006d6639b7`，与本车道 base 完全一致；复制无冲突。
快照目录内容：`DELIVERY.md`、`PROGRESS.md`、`PackingAuto13.lean`、
`probe.txt`/`probe_final.txt`、`build1.log`、`build2.log`、
`build_pa17.log`、`build_concl.log`。

## 7. 雷区编号（自 #420 起）

- **#420** `omegaListN V ul 0` 与 `hdV ul` 是定义相等，但 `simpa using homega 0 …`
  不会 delta-展开递归定义（报 type mismatch）。修法：直接
  `have hHD : hdV ul = hdV vl := homega 0 (by norm_num)`，让 elaborator
  用 defeq 检查；不要 `simpa`。
- **#421** 对 list 等式 `[u0,u1] = [v0,v1]` 用 `injection h with …` 会直接把
  当前 goal 收掉（后续 `exact h01` 报 “No goals to be solved”）。修法：
  `have hpair' : u0 = v0 ∧ u1 = v1 := by simpa [List.cons.injEq] using hpair`，
  再取 `.1`/`.2`。
- **#422** `rw [mcellK]` 会同时展开 goal 两侧，随后 `if_pos hcond` 只命中一侧、
  再次 `rw [mcellK]` 找不到 pattern。修法：`conv_lhs => rw […, mcellK, if_pos hcond]`
  / `conv_rhs => …` 分离两侧。
- **#423** 元件相等 `hu0 : u0 = v0`、`hu1 : u1 = v1` 会重写进
  `omegaListN V [u0,u1,u2,u3] 3` 的 list 字面量，产生
  `omegaListN V [v0,v1,u2,u3] 3`，使 `homega 3` 失配。修法：先把
  `homega 3 (by norm_num)` 入 rw 链，再放 `hu0/hu1`。
- **#424** `rw [Set.diff_empty]` 在 `(X \ ∅) = (Y \ ∅)` 上只重写一侧
  （且该名已 deprecated）。修法：`rw [hempty_u, hempty_v]` 后用
  `simp only [Set.sdiff_empty]`。
- **#425** `omega` 看不见结构投影 `hb1.1 : ul.length = 4`（不在局部假设里），
  对 `k + 1 ≤ ul.length` 的目标会失败。修法：先
  `have hlen1 : ul.length = 4 := hb1.1`，再 `by omega`。
- **#426** `mcell1` 定义里没有 `let`；沿用 `mcell2` 的 `dsimp only` 会报
  “`dsimp` made no progress”。修法：`mcell1` 两支不写 `dsimp`，只有
  `mcell2`（含 `let a`）需要 zeta。

## 8. 上游 sorry 继承

**无。** DDZUPHJ 的 `#print axioms` 只有标准三；证明树只消费
`NJIUTIU` / `TEZFFSK` / `WAUFCHE1` / `WAUFCHE2` / `MCELL_EXPLICIT` /
`HD_TRUNCATE_SIMPLEX` / `OMEGA_LIST_LEMMA` / `TRUNCATE_SIMPLEX_BARV` /
`BARV_3_EXPLICIT` / `TRUNCATE_SIMPLEX_EXPLICIT_1/2/3` /
`RCONE_GT_EQ_EMPTY_LEMMA`（本文件已证），探针均为标准三。
本车道**未消费** `SLTSTLO2`（仍 sorry，B8f 车道）与 `ROGERS_INTER_V_LEMMA`
之外的其他 PA11 private 件。

## 9. 下一步建议

1. 编排者走闸（`auto_gate.sh`）并提交 PA13。建议 commit message 记录：
   `DDZUPHJ 归零 (PA13 +243/−17, 纯证明增量 @saturated NJIUTIU i=0 路线);
   PA13 sorry 3→2; PA13/PA17/PackingConcl 全绿; md5 0bab2dd4…`.
2. PA17 `p17_ajripqn_of_tailfix`（:830）已实打实消费 DDZUPHJ（:851）；
   AJRIPQN 剩余承重根 = **SLTSTLO2**（B8f，处方在 `slt2/DELIVERY.md`：
   (1,3) 交 + `p13_cell_unique_off_Z` + ∃! 装配）。
3. SLTSTLO2 落地后，`p17_ajripqn_of_tailfix` 的 sorryAx 传递应只剩
   `SLTSTLO2`；`DDZUPHJ`/`QZKSYKG1/2`/`RVFXZBU_p14` 支均已成真。
4. 若后续要复核：`grep -n "^\s*sorry\s*$" lean/Kepler/Text/PackingAuto13.lean`
   应只剩 2 行（URRPHBZ2、SLTSTLO2）；`#print axioms Kepler.Text.DDZUPHJ`
   应为标准三。
