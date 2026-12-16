# DELIVERY — lane `pweiwbz-w19`（VASYYAU 闸族 V19）

工作区 `/tmp/pweiwbz-w19-wt`（detached `git worktree` @ `1b0cd4fc`，起点段见 `b/`）；
干净对照 `/tmp/pweiwbz-w19-clean`（同 HEAD + `git apply`）。
主仓 tracked 零改动（`git -C ~/repos/kepler-conjecture-lean4 status --short` = 空）。
本车道未 commit / 未 push。HOL 行号基于
`reference/flyspeck/text_formalization/local/VASYYAU.hl`。

---

## 0. 判词

**DONE（`str p` 支 `a30 ≠ 2` 组两叶一次覆盖）**：PWEIWBZ 的
`str p ∧ ¬str(p+1)` 支 × `s.a (p+3) p ≠ 2` 组（HOL `:1611-1699`
"a30≠2" 叶 + `:1703-1780` "a12/a23 标签" 叶）已在
`lean/Kepler/Text/VasMasterKit.lean` 用**一个私有引理**真证：

```
private theorem pweiwbz_B_a30ne2 (… same PWEIWBZ premise face …)
    (ha30 : s.a (p + 3) p ≠ 2) : dist (v p) (v (p + 1)) = 2
```

`#print axioms`（in-file 探针）= **`[propext, Classical.choice, Quot.sound]`**（标准三）。
岛编 **RC=0 / error 0 / `uses sorry` 0**；patch **+215 / −0** 单文件（224 行 diff 文本）；
clean-HEAD `git apply --check -p1` **RC=0**，apply 后源文件与开发副本逐字节同
（md5 `abf670df…`），clean 独立重编 olean 与开发产物**逐字节同**（md5 `63f4ac60…`）。
**无新增 import**（`+import`/`-import` 行数 0）。

至此 `str p ∧ ¬str(p+1)` 支（HOL `:1161-1783`）**全部闭合**：
`a30 = 2` 组 = V18 的 `pweiwbz_B_a30eq2`（三叶合一），
`a30 ≠ 2` 组 = 本件（两叶合一）。

---

## 1. 交付物

| 件 | 内容 |
|---|---|
| `patch.diff` | 相对 `1b0cd4fc`，单文件 `lean/Kepler/Text/VasMasterKit.lean`，**+215/−0**（224 行 diff，md5 `7515341c…`） |
| `b/START_HEAD.txt` | `1b0cd4fc2a8923a324b79cc2e8bae33a68e3e04c` |
| `b/VasMasterKit.lean.start` | 起点原文（HEAD `1b0cd4fc`），707 行，md5 `8a4817d09c0bd30c9d3bfb0fa2a43c67`（= V18 交付件） |
| `b/VasMasterKit.lean.w19` | 交付原文，922 行，md5 `abf670dff8a6f71fa3949a8a60016edf` |
| `Evidence.md` | 机器证据（命令 / RC / 日志 / 探针 / md5 / 装债闸） |
| `STATUS.md` | 一页状态 |
| `logs/` | `island_v1` / `island_v2` / `island_clean` / `probe_infile` / `probe_consumers` + 探针源 + `snippet.lean` |

文件行数 707 → **922**（+215，工单软线 450 之内）。

---

## 2. 陈述（交付原文，`:730-739`）

```lean
private theorem pweiwbz_B_a30ne2 (h : main_nonlinear_terminal_v11) (s : ScsV39)
    (v : ℕ → V3) (p : ℕ) (his : isScsV39 s) (hb : scsBasicV39 s) (hk : s.k = 4)
    (hv : v ∈ MMsV39 s)
    (hdiag : ∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j)
    (hval : ∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab))
    (hns1 : ¬scsIsStr s v (p + 1)) (hns3 : ¬scsIsStr s v (p + 3)) (hs1 : scsIsStr s v p)
    (hn : norm (v p) = 2) (ha : s.a p (p + 1) = 2) (ha30 : s.a (p + 3) p ≠ 2) :
    dist (v p) (v (p + 1)) = 2
```

前提面与 V18 的 `pweiwbz_B_a30eq2` **只差最后一个前提**：
`ha30 : … = 2` 换成 `… ≠ 2`。其余（七 premise + `hns1`/`hns3`/`hs1`/`hn`/`ha`）逐字同。

证明结构（全在引理内部穷举，陈述不带任何值标签）：

1. `by_cases hA : s.a (p+1) (p+2) = 2`
   - `= 2`：`YEBWJNG @ p+1` + `CQAOQLR @ p`（与 V18 首分支同路线，HOL `:1281-1292`）；
   - `≠ 2`：`A_NOT_EQ2_IMP_B @ p+1` 得 `a12 = 2*h0`、`b12 = cstab`（HOL `:1297`）。
2. 在 `≠ 2` 内：`A_NOT_EQ2_IMP_B @ p+3`（经 `Periodic2` 把 `(p+3,p)` 搬到
   `(p+3,p+4)`）得 `a(p+3)(p+4) = 2*h0`、`b(p+3)(p+4) = cstab`；
   `PRO_ADD_NOT_IN_SCS_M @ {p+1,p+3}` ⇒ 两 residue ∈ `scsM`；
   `B_LE_2h0_2_SCS_M_4_1 @ p` ⇒ `b(p+2)(p+3) ≤ 2*h0`；
   `B_LE_2h0_IMP_B @ p+2` ⇒ `a(p+2)(p+3) = 2`、`b(p+2)(p+3) = 2*h0`；
   `YEBWJNG @ p+2` ⇒ `dist(v(p+2),v(p+3)) = 2`。
3. `TUAPYYU @ p+1` 把 `dist(v(p+1),v(p+2))` 定位到 `{2*h0, cstab}`（两值标签都被
   `rcases` 吸收，对应 HOL 的 `:1631-1699` 与 `:1703-1780` 两叶）；
   `LEMMA_PWE3 @ p` 给出 `dihV 0 (v(p+1)) (v p) (v(p+2)) > π/2`，
   经 `DIHV_SYM_2` + `AZIM_DIHV_SAME_STRONG` 桥成 CJBDXXN 的 `hcase` 第一支；
   `CJBDXXN @ p+1` 收口到 `dist(v(p+1),v p) = 2`，`dist_comm` 得目标。

---

## 3. 与 HOL 行号对照

| HOL `VASYYAU.hl` | HOL 内容 | Lean 对应 |
|---|---|---|
| `:1611-1616` | `CHANGE_A/B_SCS_MOD @ (p+3,p+4)`、`A_NOT_EQ2_IMP_B @ p+3` | `hne34`（`Periodic2` 搬运）+ `A_NOT_EQ2_IMP_B_p25 s (p+3)`；`ha34`/`hb34`/`ha30'`/`hbp3p` |
| `:1617` | `PRO_ADD_NOT_IN_SCS_M @ p+3` | `hmem3`（`(p+3) % 4 ∈ scsM`） |
| `:1618` | `B_LE_2h0_2_SCS_M_4_1 @ p`（`{(p+1),(p+3)} ⊆ scs_M`） | `hmem1` + `hsub` + `hb23le` |
| `:1619` | `B_LE_2h0_IMP_B @ p+2` | `ha23`/`hb23` |
| `:1620-1622` | `YEBWJNG @ p+2` | `hY2` |
| `:1626-1628` | `TUAPYYU @ p+1`（两 disjunct） | `hTU` |
| `:1631-1633` | `LEMMA_PWE3 @ p` | `hPWE` + `hPWE'`（`DIHV_SYM_2` 对齐） |
| `:1634-1657` | `BB_VV_FUN_EQ` + `AZIM_DIHV_SAME_STRONG` + azim→`interiorAngle1` | `haz1` + `hcase1` |
| `:1665-1668` | `SCS_DIAG_4_ADD0`（`3 ≤ dist(v p,v(p+2))`） | `hd1` ← `hdiag3 (p+2) p hdiagP2P` |
| `:1636-1647`、`:1670-1699` | `CJBDXXN @ p+1` + `A_EQ2_IMP_B`/`CHANGE_*_SCS_MOD` 数值面 | `hCJ` → `hgoal` |
| `:1703-1780` | 第二叶（`a12/a23` 另一值标签，同一 `PWE3`+`CJBDXXN` 路线） | 同一 `hCJ`（`rcases hTU` 吸收两标签） |
| `:1784+` | `scs_is_str s v (p+1)` 支（不属于本件） | UNRESOLVED |

## 4. 前提 ↔ 生产者表

| 前提 | 生产者 / 说明 |
|---|---|
| `h : main_nonlinear_terminal_v11` | 调用方（PWEIWBZ 装配件）传入 |
| `his : isScsV39 s` / `hb : scsBasicV39 s` / `hk : s.k = 4` / `hv : v ∈ MMsV39 s` | PWEIWBZ_concl 七 premise（LA1:5291） |
| `hdiag` / `hval` | 同上（diagonal 界、value table） |
| `hs1 : scsIsStr s v p` | 分支假设（`str p`）；由装配件从 case split 取得 |
| `hns1 : ¬scsIsStr s v (p+1)` | `str p` 的推论：装配件用 `pweiwbz_str_uniq` / `NOT_STR_IN_CASES_4` 面（V17 资产，标准三） |
| `hns3 : ¬scsIsStr s v (p+3)` | 同上 |
| `hn : norm (v p) = 2` | PWEIWBZ 前段（`IMJXPHRv2` 面）由装配件传入 |
| `ha : s.a p (p+1) = 2` | PWEIWBZ_concl 结论前提（`:1486`） |
| `ha30 : s.a (p+3) p ≠ 2` | 本组分支假设（HOL `:1305-1306` 的 `¬` 支） |

## 5. 依赖 axioms（装债闸）

全部直接/间接消费件 `#print axioms` = **`[propext, Classical.choice, Quot.sound]`**（标准三），
零 `sorryAx`（`logs/probe_consumers.log`，29 条）：

`GSXRFWM_p33`、`MMS_IMP_BBS_p28`、`BBS_IMP_CONVEX_LOCAL_FAN_p34`、`w15_clf2`、
`BB_RHO_NODE_IVS_p26`、`IN_V_IMP_AZIM_LESS_PI`、`INTERIOR_ANGLE1_AZIM_p22`、
`A_EQ2_IMP_B_p25`、`A_NOT_EQ2_IMP_B_p25`、`B_LE_2h0_IMP_B_p25`、
`PRO_ADD_NOT_IN_SCS_M_p25`、`B_LE_2h0_2_SCS_M_4_1_p25`、`CONDTION_A_LT_B_p25`、
`TUAPYYU_kit`、`YEBWJNG_kit`、`CQAOQLR_p16`、`LEMMA_PWE3_p23`、`CJBDXXN_p21`、
`DIHV_SYM_2`、`AZIM_DIHV_SAME_STRONG`、`PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`、
`BB_VV_FUN_EQ_p26`、`AURSIPD_p18`、`FINITE_SET_STR_p25`、`STR_MOD_EQ_p25`、
`BBsV39`、`scsIsStr`、`scsM`、`scsDiag`（`scsDiag` 无公理）。
**未消费**：`WGDHPPI_concl`/`WGDHPPI_p25`/`NOT_STR_IN_CASES_4(_1)_p25`/
`TUAPYYU_IMP_CASES_p25`（V17/V18 实测带 `sorryAx`）。

## 6. 验证摘要

| 项 | 结果 |
|---|---|
| 岛编 v1（首稿） | RC=1，1 error（`No goals to be solved`，hdc1 第二支 `rw` 已闭目标） |
| 岛编 v2（交付稿） | **RC=0 / error 0 / `uses sorry` 0**，4.68 s，峰值 RSS 5.95 GB |
| clean-HEAD 独立重编 | **RC=0 / error 0 / sorry 0**，4.70 s；olean 与 v2 **逐字节同**（`63f4ac60…`） |
| in-file 探针（新件） | `pweiwbz_B_a30ne2` = 标准三 |
| 重探不变 | `pweiwbz_prep` / `pweiwbz_B_a30eq2` / `pweiwbz_C1` / `pweiwbz_str_uniq` = 标准三；`WKZZEEH_kit` / `TUAPYYU_kit` = 标准三 |
| `git apply --check -p1` | RC=0；apply 后 md5 `abf670df…`（= 开发副本） |
| 禁项 | 无新 `axiom`/`sorry`/`admit`/`native_decide`（文件内 `sorry` 字样仅既有注释的 `sorryAx` 提及，2 处） |
| 主仓 / 池 | 主仓 tracked 零改动；池内 `VasMasterKit.olean` md5 `e781b249…`（V18 产物）未变 |

## 7. 禁项与流程

- 单 lean 串行：每次编译前 `source ~/c17_backup/orch_guard.sh && export GUARD_LEAN_MAX=2
  GUARD_MEM_MAX_GB=20 && guard_wait`（峰值 RSS 5.95 GB < 20 GB 闸，pressure 全程 = 1）。
- 未跑 `lake build` / `scripts/auto_gate.sh` / 地图仪器；shell 检索只用 `~/.kimi-code/bin/rg`。
- 未 commit / 未 push；patch 单文件、零删除。

## 8. UNRESOLVED

PWEIWBZ 其余部分（本件范围外）：`str(p+1)` 支剩 **5 叶**（HOL `:1784-2348` 段）
+ **两散叶**。`str p ∧ ¬str(p+1)` 支本轮后**无剩余**。
