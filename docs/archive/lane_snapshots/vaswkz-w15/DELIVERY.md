# DELIVERY — vaswkz-w15（VASYYAU V15：`VasMasterKit.WKZZEEH_kit`）

**判词：PASS**（真证，零 `sorry`，`#print axioms = [propext, Classical.choice, Quot.sound]`）。

## 0. 交付物

| 项 | 值 |
|---|---|
| 新文件 | `lean/Kepler/Text/VasMasterKit.lean`（new file，**+183 / −0**） |
| 定理 | `Kepler.Text.WKZZEEH_kit` |
| 起点 HEAD | `8a9e801a`（worktree `/tmp/vaswkz-w15-wt`） |
| 落库状态 | 未 commit / 未 push（按车道纪律） |
| patch | `patch.diff`（new-file 形，189 行含头）；worktree 干净 HEAD `git apply --check -p1` RC=0；主仓当前 HEAD `2c26545d` 上 `--check` RC=0 |
| 行数 | 183 行（≤450 软线） |
| 编译 | RC=0，**error 0 / warning 0**（日志 0 行，`logs/compile.log`） |
| 禁项 | 全文 grep `sorry|axiom|admit|native_decide` **零命中**；主仓 tracked 零改动（`git status --porcelain` 空） |

## 1. 判词依据（验收原话）

```
'Kepler.Text.WKZZEEH_kit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

（完整探针输出见 `Evidence.md` §2 / `logs/probe_axioms.log`。）

## 2. 陈述同形性证据

`WKZZEEH_kit` 陈述逐字复制自 `LocalAuto1.WKZZEEH_concl`
（`lean/Kepler/Text/LocalAuto1.lean:5278`），仅改定理名：

- `logs/stmt_la1.txt` = LA1 侧 `theorem WKZZEEH_concl ... := by` 段（9 行）；
- `logs/stmt_kit.txt` = 本件同名段，`WKZZEEH_kit → WKZZEEH_concl` 归一后；
- **`diff -u` RC=0（零差异）**。

含 `h : main_nonlinear_terminal_v11` 前提、`∀ (s) (v) (p)` 量词顺序、全部 5 组
premises、结论 `¬(dist (v p) (v (p + 3)) = cstab ∧ dist (v p) (v (p + 1)) = cstab)`
全部一致。

## 3. HOL ↔ Lean 对照（VASYYAU.hl:720-911）

| HOL 步 | Lean 实现 |
|---|---|
| `MRESAL_TAC GSXRFWM`（`scs_generic v`） | `GSXRFWM_p33 s v his hk hv`（LA33，证明干净；不用 LA1 的 `sorry` twin） |
| `MMS_IMP_BBS` / `BBS_IMP_CONVEX_LOCAL_FAN` / `CVLF_LF_F` | `MMS_IMP_BBS_p28` / `BBS_IMP_CONVEX_LOCAL_FAN_p34` / `w15_clf2` |
| `BB_RHO_NODE_IVS` + `IN_V_IMP_AZIM_LESS_PI` 三个分支 → `interior_angle1 < pi` | `BB_RHO_NODE_IVS_p26` 给 `rho/ivs = v(j+1)/v(j+3)`；`IN_V_IMP_AZIM_LESS_PI` 给 `azim ≤ pi`；`¬scsIsStr` 给 `≠ pi`；合并 `lt_of_le_of_ne`（`hangAt`），再按 `NOT_MOD_4_CASES`（`hmod` 传输）组装 `hang` |
| `scs_a_v39 s p (p+1) < cstab`（cstab/h0 算术） | `hsa`：`hval p` 两支 + `norm_num [h0, cstab]` |
| 两条 `dist = cstab` 假设 | `intro hcon; obtain ⟨hcon3, hcon1⟩` |
| `p MOD 4 IN scs_M s` / `(p+3) MOD 4 IN scs_M s`（BBs b-界 + 钉住的 dist） | `hmem1`/`hmem3`：`periodic2_suc_mod_eq_p25` 把 `b` 折回 mod 槽，`calc cstab = dist = dist_comm ≤ b`，`2*h0 < cstab` |
| `B_LE_2h0_2_SCS_M_4`（pair 版） | `B_LE_2h0_2_SCS_M_4_pair_p25 s his hk hsub`（LA25，已证） |
| `ASSWPOW` at `p+1` + `xrr_sym` + `DIST_SYM` | `ASSWPOW_p25 s v (p+1) his hv hk hbasic hb12.1 hb12.2` + `rw [xrr_sym_p22, dist_comm]` |
| `MP_TAC JOTSWIX` | `JOTSWIX_p23 h s FF v p hFF his hk hv hbasic hgen hsa hdiag hang hxrr`（LA23Vas，标准三） |
| 最后 `REAL_ARITH_TAC` | `linarith`（两支分别对 `hcon1` / `hcon3`） |

**证明面差异（非陈述差异）**：HOL 先证 `!i. dist(v i,v(SUC i)) <= cstab` 并用
`REAL_ARITH` 把目标拆成「both = cstab ∨ 某边 < cstab」三支。Lean 直接对
`¬(both = cstab)` 做 `intro hcon`：只有 both-equal 支需要实质矛盾（JOTSWIX 给严格
`< cstab`），另两支本就是 `¬(A∧B)` 的空支，无需 `NORM_V_IN_BB_LE_CSTAB` 边界。
结论/前提一字未动，属证明路线简化。

## 4. 消费件 axioms（全部标准三，探针见 Evidence.md §2）

`GSXRFWM_p33`、`MMS_IMP_BBS_p28`、`BBS_IMP_CONVEX_LOCAL_FAN_p34`、`w15_clf2`、
`BB_RHO_NODE_IVS_p26`、`IN_V_IMP_AZIM_LESS_PI`、`JOTSWIX_p23`、`ASSWPOW_p25`、
`B_LE_2h0_2_SCS_M_4_pair_p25`、`xrr_sym_p22`、`NOT_MOD_4_CASES_p25` =
`[propext, Classical.choice, Quot.sound]`；
`periodic_mod_eq_p23`、`periodic2_suc_mod_eq_p25` = `[propext]`。

## 5. 装债闸

逐消费件 `#print axioms` 全绿（§4）；本文件编译零 warning ⇒ 无 `sorry` 占位；
`WKZZEEH_kit` 探针无 `sorryAx`。

## 6. UNRESOLVED

无。

备注：起点 `8a9e801a` 之后主仓前进了一笔 **docs-only** commit `2c26545d`
（续1091 账本，未动 `lean/`）；patch 在该 HEAD 上 `git apply --check -p1` RC=0，
落库按编排者流程执行即可。
