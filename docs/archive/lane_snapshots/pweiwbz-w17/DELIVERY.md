# DELIVERY — lane `pweiwbz-w17`（VASYYAU 闸族 V17）

工作区 `/tmp/pweiwbz-w17-wt`（detached `git worktree` @ `3d09cc4c`，起点段见 `b/`）。
主仓 tracked 零改动；本车道未 commit / 未 push。

---

## 0. 判词

**DONE（1 叶）**：PWEIWBZ 的 C 支 `scsIsStr s v (p+1)` × `s.a (p+3) p = 2`
（HOL `VASYYAU.hl:1784-2348` 支内的 `a(p+3)p = 2` 叶，即 **:1897-1924**）已在
`lean/Kepler/Text/VasMasterKit.lean` 追加**两个私有引理**真证：

- `pweiwbz_str_uniq`（可复用辅助件）：k=4 时任一两条 str 索引必同余 mod 4；
- `pweiwbz_C1`（主件）：`dist (v p) (v (p+1)) = 2`。

`pweiwbz_C1` 与 `pweiwbz_str_uniq` 的 `#print axioms` 均为
**`[propext, Classical.choice, Quot.sound]`**（标准三）。岛编 RC=0 / error 0 /
零 `sorry`；patch **+122 / −0** 单文件；clean-HEAD `git apply --check -p1` RC=0。
**未加** `PWEIWBZ_kit` 本体（按工单）。

### 0.1 ERRATA —— 工单行号与分支标签不一致（必读）

工单写「C 支（`scsIsStr s v (p+1)`）+ a30=2 组三片叶子，HOL `:1267-1607`
（C-prep `:1173-1306` + a30=2 三片 `:1308-1391` / `:1394-1499` / `:1501-1607`）」。
按 HOL 原文实测，**行号段与前提标签不属于同一支**：

1. `:1173-1783` 是 **`str p ∧ ¬str(p+1)`** 支，不是 `str(p+1)` 支：
   - 该支入口的 `MRESAL_TAC NOT_STR_IN_CASES_4[p;s;v]`（:1161）要求 `scs_is_str s v p`；
   - 三个"叶片"调用的 `LEMMA_PWE1/2`（JOTSWIX.hl:2706-2713 / :2994）前提里有
     `scs_is_str s v p`（Lean 侧 `LEMMA_PWE1_p23` 的 `hs1` 同名槽）；
   - `LEMMA_PWE3/4`（:3370 / :3648）同样带 `scs_is_str s v p`。
   所以 `:1308-1391` / `:1394-1499` / `:1501-1607` 是该支 a30=2 的三片，**需要 `hs1 : str p`**。
2. `str(p+1)` 支是 **`:1784-2348`**（标题 `(*********scs_is_str p+1***********)`）：
   第一招就是 `NOT_STR_IN_CASES_4_1[p;s;v]`（VASYYAU.hl:1032-1045，前提 `scs_is_str s v (p+1)`，
   给 `¬str p ∧ ¬str(p+2) ∧ ¬str(p+3)`）。
3. 该支的 a30 二分在 **:1897**；`a(p+3)p = 2` 叶 **独占 :1897-1924（28 HOL 行）**，由
   `YEBWJNG@p+3` + `CQAOQLR@p+3` 收口 —— **只一片，不是三片**，也不经过 C-prep
   （:1800-1896 的 BBprime/JKQEWGV2/CIZMRRH/lunar/coplanar 链在本叶用不上）。
4. 工单指定的前提面（PWEIWBZ_concl 全部 premises + `scsIsStr s v (p+1)` + `s.a (p+3) p = 2`）
   与结论（`dist (v p) (v (p+1)) = 2`）**恰好就是这 28 行**，已 1:1 落 Lean。
5. 反向不成立：若把 `hs1 : str p` 的三片硬塞进 `str(p+1)` 前提面，则前提集
   经 at-most-one-str 为空真（`str p` 与 `str(p+1)` 互斥），属假件——**不做**。
   "三片"的正确前提是 `hs1 : scsIsStr s v p`（+ `¬str(p+1)`、`¬str(p+3)`），列 §8 UNRESOLVED。

---

## 1. 交付物

| 件 | 内容 |
|---|---|
| `patch.diff` | 相对 `3d09cc4c`，单文件 `lean/Kepler/Text/VasMasterKit.lean`，**+122/−0**（145 行 diff 文本） |
| `b/VasMasterKit.lean.start` | 起点（HEAD `3d09cc4c`）原文 |
| `b/VasMasterKit.lean.V17` / `.delivered` | 交付原文（md5 `f0584e3fd2527d987b8bd820cac79614`） |
| `Evidence.md` | 机器证据（命令/RC/日志/探针/md5/装债闸） |
| `STATUS.md` | 一页状态 |
| `logs/` | island_base / island_v4 / island_clean / probe_infile / probe_consumers |

新增 imports（均纯追加，无环；`rg "import Kepler.Text.VasMasterKit"` 全树 0 命中）：
`Kepler.Text.LocalAuto16`（`CQAOQLR_p16`）、`Kepler.Text.LocalAuto18`（`AURSIPD_p18`）、
`Kepler.Text.YebwjngKit`（`YEBWJNG_kit`）。

---

## 2. 陈述（交付原文，`VasMasterKit.lean:203-235` / `:237-320`）

```lean
/-- At most one straight index at `k = 4`: any two straight indices are
congruent mod `4`. ... -/
private theorem pweiwbz_str_uniq (h : main_nonlinear_terminal_v11) (s : ScsV39)
    (v : ℕ → V3) (his : isScsV39 s) (hk : s.k = 4) (hv : v ∈ MMsV39 s) :
    ∀ i j : ℕ, scsIsStr s v i → scsIsStr s v j → i % 4 = j % 4
```
```lean
private theorem pweiwbz_C1 (h : main_nonlinear_terminal_v11) (s : ScsV39)
    (v : ℕ → V3) (p : ℕ) (his : isScsV39 s) (hb : scsBasicV39 s) (hk : s.k = 4)
    (hv : v ∈ MMsV39 s)
    (hdiag : ∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧
      4 * h0 < s.b i j)
    (hval : ∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
      (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab))
    (ha : s.a p (p + 1) = 2)
    (hstr1 : scsIsStr s v (p + 1)) (ha30 : s.a (p + 3) p = 2) :
    dist (v p) (v (p + 1)) = 2
```
前 7 个 premise 与 `LocalAuto1.PWEIWBZ_concl`（LA1:5291-5299）**逐字同序**，
其后追加 C 支两条件（`hstr1`、`ha30`）。`pweiwbz_str_uniq` 不属 PWEIWBZ 前提面，
是文件内可复用的干净替代件（见 §5 装债闸）。

---

## 3. HOL ↔ Lean 对照（`reference/flyspeck/text_formalization/local/VASYYAU.hl`）

| HOL | 内容 | Lean |
|---|---|---|
| `:1784` 标题 + `:1789` `NOT_STR_IN_CASES_4_1[p]` | C 支入口：`str(p+1)` ⇒ `¬str p ∧ ¬str(p+2) ∧ ¬str(p+3)` | `pweiwbz_str_uniq`（从 `AURSIPD_p18` 重推，因 `WGDHPPI_concl` 带 `sorryAx`）+ `hns3`/`hns4` |
| `:1800-1896` | BBprime / JKQEWGV2 / CIZMRRH / lunar / `coplanar_aff_gt_simple@p` / CONDTION_A_LT_B / NUXCOEAv2@p+1 / IMJXPHRv2@p+1 | **本叶不需要**（该链服务于 a30≠2 的 5 个分支） |
| `:1897-1898` `MP_TAC (a(p+3)p = 2 ∨ ¬…)` | a30 二分 | 前提 `ha30`（调用方分支传入） |
| `:1902-1910` `CHANGE_A/B_SCS_MOD` ×7 + `STR_MOD_EQ` ×2 | 索引 mod-shift | `hpa4`/`hpb4 : Periodic2 s.{a,b} 4` + `ha34`/`hb34`/`ha45`/`hb45`/`ea56`/`eb56`/`ea63`/`eb63` |
| `:1911-1915` `MP_TAC YEBWJNG` + `THAYTHEL_TAC 0[s;v;p+3]` | `YEBWJNG@p+3`：`dist(v(p+3),v(p+4)) = 2` | `hY := YEBWJNG_kit h s v (p+3) his' hb hk hv hdiag hval hns3 hns4 ha34` |
| `:1916` `A_EQ2_IMP_B[s;p+3]` | `a=2 ⇒ b=2h0` | `hb34 := A_EQ2_IMP_B_p25 s (p+3) hval ha34`（`hb01` 同 at p） |
| `:1917-1918` `CHANGE_A_SCS_MOD` + `THAYTHES_TAC` | `(p+1,p+2)` 侧 a<b / 值搬运 | `hlt : ∀ i, s.a i (i+1) < s.b i (i+1)`（值表两分）+ `ea56/eb56`/`ea63/eb63` + `hsix`（`(p+3)+s.k-1 = p+6`） |
| `:1919-1921` `MP_TAC CQAOQLR` + `THAYTHES_TAC 0[s;v;p+3]` | `CQAOQLR@p+3`：`dist(v(p+3),v(p+4))=2 ↔ dist(v(p+4),v(p+5))=2` | `hCQ := CQAOQLR_p16 h s v (p+3) (3<s.k) his' hv hgen hb diag (2<…)×2 (a<b)×2 ha34 hb34.le ha45 hb45.le` |
| `:1922-1924` `MATCH_DICH_TAC 0` + `REWRITE_TAC[h0]` + `REAL_ARITH_TAC` | iff 向右搬运 + 周期回到目标 | `hstep := hCQ.mp hY`；`hv4 : v(p+4)=v p`、`hv5 : v(p+5)=v(p+1)`（`Periodic v 4`）；`simpa only [hv4,hv5] using hstep` |

数学路线（一句话）：`str(p+1)` 使 `¬str(p+3)`、`¬str(p+4)`（at-most-one-str）⇒
`YEBWJNG` 在 `p+3` 得对角 `(p+3,p+4)` 端点距 `2` ⇒ `CQAOQLR` 在 `i=p+3` 把它搬到
对边 `(p+4,p+5)` ⇒ 周期 4 把 `(p+4,p+5)` 识别为 `(p,p+1)`。

---

## 4. 前提 ↔ 生产者表（供最终 `PWEIWBZ_kit` 组装直接调用）

| `pweiwbz_C1` 前提 | 生产者（组装车道） |
|---|---|
| `h : main_nonlinear_terminal_v11` | `PWEIWBZ_kit` 的 binder |
| `his : isScsV39 s` | PWEIWBZ premise 1（LA1:5292） |
| `hb : scsBasicV39 s` | premise 2 |
| `hk : s.k = 4` | premise 3 |
| `hv : v ∈ MMsV39 s` | premise 4 |
| `hdiag`（`scsDiag 4` 三分） | premise 5 |
| `hval`（值表两分） | premise 6 |
| `ha : s.a p (p+1) = 2` | premise 7 |
| `hstr1 : scsIsStr s v (p+1)` | 外层三分 `(¬str p ∧ ¬str(p+1)) ∨ str p ∨ str(p+1)`（HOL :1150-1151）的**第三支** |
| `ha30 : s.a (p+3) p = 2` | HOL :1897 的 `a(p+3)p = 2 ∨ ¬…` **第一支** |

副产物（免调用方负担）：`¬str(p+3)` / `¬str(p+4)` 在引理内由 `pweiwbz_str_uniq` 导出；
`a/b` 的 `(p+1,p+2)`、`(p+2,p+3)`、`(p+3,p)`、`(p+4,p+5)` 全部 mod-shift 也在引理内完成。

对后续 PWEIWBZ 车道的复用建议：`pweiwbz_str_uniq` 可直接替代
`NOT_STR_IN_CASES_4(_1)_p25`（后者带 `sorryAx`）——给任意两条 `str` 事实即得同余，
配 `omega` 出任意 `¬str q`。

---

## 5. 依赖 axioms（装债闸，逐件 `#print axioms`，见 `Evidence.md` §4）

被消费件（全部标准三 `[propext, choice, Quot.sound]`）：
`GSXRFWM_p33`、`MMS_IMP_BBS_p28`、`AURSIPD_p18`、`STR_MOD_EQ_p25`、
`FINITE_SET_STR_p25`、`A_EQ2_IMP_B_p25`、`YEBWJNG_kit`、`CQAOQLR_p16`。

**因带债而未消费**（并在交付里显式替代）：
`WGDHPPI_concl` / `WGDHPPI_p25` / `NOT_STR_IN_CASES_4_p25` /
`NOT_STR_IN_CASES_4_1_p25` —— 四件 HEAD 实测均 `[propext, **sorryAx**, choice, Quot.sound]`。
故本件用 `AURSIPD_p18`（标准三）+ `STR_MOD_EQ_p25` + `Set.ncard` 论证**就地重推**
at-most-one-str（`pweiwbz_str_uniq`）。

交付件 axioms（文件内探针，私有名解锁）：
`pweiwbz_C1` = `[propext, choice, Quot.sound]`；
`pweiwbz_str_uniq` = `[propext, choice, Quot.sound]`；
既有 `WKZZEEH_kit` / `TUAPYYU_kit` 重探**不变**（标准三）。

---

## 6. 验证（编排者可复跑）

| 项 | 结果 |
|---|---|
| 岛编（交付文件，`LEAN_PATH`=主仓 olean 树） | **RC=0**，`error` 计数 **0**，`declaration uses sorry` **0**，wall 3.66 s，峰值 RSS **5.88 GB** |
| clean-HEAD worktree `git apply --check -p1` | **RC=0**；`git apply` 后源文件 md5 = 交付 md5（`f0584e3f…`） |
| 交付 olean（clean worktree 独立重编） | md5 `914b4830…`，与开发 worktree 产物**逐字节同** |
| 文件行数 | 209（HEAD）→ **331**（+122） |
| 禁项扫描 | `axiom` / `sorry` / `admit` / `native_decide` **各 0**；无 `error` |
| 既有声明改动 | **0**（纯追加：3 行 import + 2 个 `private theorem`） |
| 根面 | 未触碰（本车道只写 /tmp；主仓 `git status --short` 空；池内 VasMasterKit.olean 未改，md5 `437bc13e…`） |

---

## 7. 行数 / 禁项 / 约束

- **+122 行**（软线 450）；单文件、纯追加。
- 新增 `axiom`/`sorry`/`admit`/`native_decide`：0；文件零 `sorry`。
- 未改任何既有陈述/定义；未走 SF / DEF-FIX 通道（不需要）。
- 编译纪律：`guard_wait`（`GUARD_LEAN_MAX=2`、`GUARD_MEM_MAX_GB=20`）后单 lean 串行；
  未跑 `lake build` / `auto_gate.sh` / 地图仪器。

---

## 8. UNRESOLVED

1. **`str p ∧ ¬str(p+1)` 支的 a30=2 三片（HOL :1308-1391 / :1394-1499 / :1501-1607）**
   未做（前提需 `hs1 : scsIsStr s v p`，与工单给的 `str(p+1)` 前提面互斥，见 §0.1）。
   下一车道工单应把前提改成
   `(p : ℕ) … (hns1 : ¬scsIsStr s v (p+1)) (hns3 : ¬scsIsStr s v (p+3)) (hs1 : scsIsStr s v p) (hn : norm (v p) = 2) (ha : s.a p (p+1) = 2) (ha30 : s.a (p+3) p = 2)`，
   证明按 HOL :1173-1607（C-prep :1173-1306 + 三叶）；
   所需 Lean 件全部现成且标准三：`LEMMA_PWE1_p23`、`LEMMA_PWE2_p23`、`CJBDXXN_p21`、
   `CQAOQLR_p16`、`WKZZEEH_kit`、`TUAPYYU_kit`、`YEBWJNG_kit`、`coplanar_aff_gt_simple_p18`、
   `NUXCOEAv2_p28`、`IMJXPHRv2_p28`、`MMS_IMP_BBPRIME_p28`、`JKQEWGV2_p23`、`CIZMRRH`(LA3)、
   `AZIM_COND_FOR_COPLANAR`(LA6)、`CONDTION_A_LT_B_p25`、`SCS_DIAG_A_LE_DIST_p27`、
   `BB_VV_FUN_EQ_p26`、`PROPERTIES_GENERIC_p29`、`TUAPYYU_IMP_CASES_p25`；
   `¬str` 事实用本件 `pweiwbz_str_uniq` 免债。
   EST：C-prep 120-220 行 + 三叶 250-400 行，建议再拆两笔。
2. **`str(p+1)` 支剩余 5 叶（HOL :1955-2345：a30≠2 × {a12=2, 23=2, 23=2h0, a12≠2, 03=cstab}）**
   —— 未做；该支 a30=2 叶已由本件覆盖。这 5 叶吃 `WKZZEEH_kit` + `LEMMA_PWE1/2/4` +
   `CUXVZOZ_p21`/`CJBDXXN_p21`，另需 :1800-1896 的 C-prep（lunar / coplanar 链）。
3. **PWEIWBZ 其余两叶**（HOL :1154-1158 both-non-str → `YEBWJNG@p`；:1161-1170
   `str p ∧ str(p+1)` 矛盾支）未在本件范围；前者现成（`YEBWJNG_kit`），后者 10 HOL 行待落。
4. 工单「三片」与本件前提面的错配已按 AGENTS §7「侦察结论与工单冲突时以机器证据为准」
   处理：本件按**前提面**（机器可执行的那一半）交付，行号段部分作 ERRATA 交回编排者。
