# DELIVERY — `pweiwbz-w22` (VASYYAU 闸族战役第 22 笔：PWEIWBZ `norm ≠ 2` 两叶)

- 起点 HEAD：`911ff03772776b1a672fba389ccb9fa3223ba0a3`（`b/START_HEAD.txt`）
- 车道工作区：`/tmp/pweiwbz-w22-wt`（detached worktree，**未 commit / 未 push**）
- 交付文件（唯一）：`lean/Kepler/Text/VasMasterKit.lean`，**+171 / −0**（`patch.diff` 落盘）
- 报告口径：**DONE**（两叶 + 共享 producer 三件全绿；机证见 §3）

## ① 交付的定理（名 / 行号 / 前提面）

交付后文件 1632 行（起点 1461 行）。新增三段（均在 `namespace Kepler.Text` 内、`end Kepler.Text` 前）：

| 件 | 行号 | 形状 |
|---|---|---|
| `pweiwbz_str_arc` | 1480 | 泛型 producer 三件组（任意直点 `l`） |
| `pweiwbz_B_norm_ne` | 1564 | str p 支，`norm (v p) ≠ 2` 叶 |
| `pweiwbz_C_norm_ne` | 1591 | str(p+1) 支，`norm (v (p+1)) ≠ 2` 叶 |

### A. `pweiwbz_B_norm_ne`（HOL `VASYYAU.hl:1255`→`:1259`）

```
(h : main_nonlinear_terminal_v11) (s : ScsV39) (v : ℕ → V3) (p : ℕ)
(his : isScsV39 s) (hb : scsBasicV39 s) (hk : s.k = 4) (hv : v ∈ MMsV39 s)
(hdiag : ∀ i j, scsDiag 4 i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧ 4 * h0 < s.b i j)
(hval : ∀ i, (s.a i (i + 1) = 2 ∧ s.b i (i + 1) = 2 * h0) ∨
           (s.a i (i + 1) = 2 * h0 ∧ s.b i (i + 1) = cstab))
(hs1 : scsIsStr s v p) (hnne : ‖v p‖ ≠ 2) (ha : s.a p (p + 1) = 2) :
  dist (v p) (v (p + 1)) = 2
```

### B. `pweiwbz_C_norm_ne`（HOL `VASYYAU.hl:1881`→`:1885`）

```
… 上述前 8 项逐字相同 …
(ha : s.a p (p + 1) = 2) (hstr1 : scsIsStr s v (p + 1)) (hnne : ‖v (p + 1)‖ ≠ 2) :
  dist (v p) (v (p + 1)) = 2
```

前提面与同支既有叶的 diff：
- 与 `pweiwbz_C_a12`/`pweiwbz_C_a12ne2`（str(p+1) 支）比：**去掉** `hn1 : norm (v (p+1)) = 2`、
  `ha30 : s.a (p + 3) p ≠ 2`（那两件是 norm=2 侧与 a30 侧的标签前提），**加上**
  `hnne : ‖v (p+1)‖ ≠ 2`；其余（`his hb hk hv hdiag hval ha01 hstr1`）逐字同形同序。
- 与 `pweiwbz_B_a30ne2`（str p 支）比：`hs1` 位次与 `hdiag/hval` 位置同形，`hnne` 替 `hn`。
- **`hval` 在本笔两件里未被使用**（仅签名镜像：`sed -n '1461,1632p' | rg hval` 只命中两处签名，
  零处证体）。保留是为 V23 组装时与同支其它叶同参；若编排者偏好零冗余前提，删掉它不破证
  （删前提 = 收窄签名，属下游更易消费的方向，但**需要重编译一次**，本车道未做）。

## ② producer 实际路线（引理 / HOL 行号 / 与 V2 docstring 的偏差）

共享件 `pweiwbz_str_arc`：对任意 `l`，`scsIsStr s v l ⇒ (hnc, haff, hlunar)` 三件组，
`l = p` / `l = p + 1` 两处实例化（避免重复）。三件的实际路线：

1. `hnc : ¬ Collinear3 0 (v (l+1)) (v (l+3))`
   `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`（LA14:4277，standard-three）
   + `hcl.1 : LocalFan`（`BBS_IMP_CONVEX_LOCAL_FAN_p34`）+ `hgen := scsGeneric v`
   （`GSXRFWM_p33`）+ 相异来自 `BB_VV_FUN_EQ_p26`（`v i = v j ⇒ i % 4 = j % 4`）。
   与 V2 docstring 一致（"`PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14` + `scsGeneric`"）。
2. `haff : v l ∈ affGt {0} {v (l+1), v (l+3)}`
   `coplanar_aff_gt_simple_p18 s 4 v (l+3)`（LA18:1372）——**正是 docstring 说的 `i = l+3`**。
   得到的 `v (l+4) ∈ affGt {0} {v (l+3), v (l+5)}` 经 4-周期（`hper`）改写为
   `v l ∈ affGt {0} {v (l+3), v (l+1)}`，再 `Set.pair_comm` 换序到目标。
   其 `hcp : Coplanar {0, v (l+3), v (l+4), v (l+5)}` 由 `AZIM_COND_FOR_COPLANAR`
   （LA6:6480）取 `(v0,v1,w1,w2) = (0, v (l+4), v (l+5), v (l+3))` 的 `.mp (Or.inr ·)`，
   喂的 `azim = π` **就是 `hstr` 平移到 `l+4`**（`v (l+4) = v l`、`v (l+5) = v (l+1)`）；
   四个点的集合换序用 `ext x; simp only [...]; tauto`（本树 `tauto` 可用，LA6:6489 同款）。
   **偏差**：docstring 只说"共面性由 AZIM_COND_FOR_COPLANAR"，未点名它必须取 `l+4` 平移后的
   三元组；此处记实（若直接取 `(0, v(l+3), v(l+4), v(l+5))` 会要 `azim 0 (v(l+3)) …`，
   而那不是 `scsIsStr` 的内容）。
3. `hlunar : ∀ V E v1, V = range v → E = … → ¬ Lunar v1 (v l) V E`
   `localFan_p3.of_LocalFan_noIso`（AzimBridge:1250，把 `hcl.1 : LocalFan` 升成 `localFan_p3`，
   `hedge` 由 `v (i+1)` 直接给）→ `CIZMRRH`（LA3:2734）三分法 → 因 `hgen : Generic`
   （`generic_p3` 与 `Generic` 定义同一体）只剩 generic 支的 `¬(circular ∨ ∃ lunar)`，
   于是 `¬lunar_p3 (v1, v l) V E`；`lunar_p3 ↔ Lunar` 用
   `simpa only [lunar_p3, Lunar, circular_p3, Circular, Collinear3]`（仓库既有同款写法）。
   **偏差**：docstring 提到 `JKQEWGV2_p23`，本笔**未消费**——generic 支下 CIZMRRH 直接给出
   `¬(circular_p3 ∨ ∃ lunar_p3)`，不需要再用 JKQEWGV2 排 circular；JKQEWGV2 的 standard-three
   状态经探针确认，但本笔零依赖。

两叶本身：
- A：`IMJXPHRv2_p28 s 4 v p`（LocalAuto28:8057）取**第一合取**
  `s.a p (p+1) = dist (v p) (v (p+1))`，`ha` 收口。
- B：`IMJXPHRv2_p28 s 4 v (p+1)` 取**第二合取**
  `s.a (p+1) (p+4) = dist (v (p+1)) (v (p+4))`；
  `s.a (p+1) (p+4) = s.a (p+1) p = s.a p (p+1) = 2` 由 `Periodic2 s.a 4`
  （`(hpa4 (p+1) p).2`）+ `isScsV39` 的 `a`-对称分量给出；
  `dist_comm` + 周期 `v (p+4) = v p` 落到 `(p,p+1)` 边。
  与 HOL `:1886-1889` 的 `SCS_A_SYM` + `CHANGE_A_SCS_MOD` + `DIST_SYM` 三步**逐招对应**。

**关于 `vasArcKit_2b_norm_ne` 的路线改写（重要偏差，需入案）**：本笔**没有** import
`VasArcKit`，也没有调用 `vasArcKit_2b_norm_ne`。原因是考古对表发现该 kit 对应的是
HOL `:2594-2844` 那次 `norm` 分裂（VASYYAU 另一处，V2 车道已定位为内层 `2 < a(p+3) p`
分支的 2b 尾巴），其签名带 `h2a : 2 < s.a p (p+1)`、`h2b : 2 < s.a (p+3) p`、`h12/h23`
等本支不存在的前提；本笔两处是 HOL `:1255` / `:1881`，直接 `IMJXPHRv2` 即可
（kit 的证体也只是对 `IMJXPHRv2_p28` 做了 `s.k = 4` 的索引改写，共 5 行）。
⇒ **无 import 变化（§④），DAG 汇点未被新增边**。

## ③ 编译 / 探针原始输出摘要（全绿）

1. **全文件岛编**（严格 1 lean，`nice -n 19`，`/usr/bin/time -l`）：
   ```
   lean -R /tmp/pweiwbz-w22-wt/lean -o /tmp/w22_out/Kepler/Text/VasMasterKit.olean \
        /tmp/pweiwbz-w22-wt/lean/Kepler/Text/VasMasterKit.lean
   RC=0   5.68 real  7.75 user  2.06 sys   maximum resident set size 6027509760 (5.6 GB)
   ```
   `logs/compile_full.log` 原文。**error 计数 0**、**`declaration uses 'sorry'` 计数 0**
   （AGENTS §7.1-14 双检：log 全文无 `error`/`sorry` 行）。
   注：起编时 `guard_wait` 报 `lean=1 rss=5.7GB`（另有车道在编），本笔按 `GUARD_LEAN_MAX=2`
   放行，峰值并存 2 个 lean。
2. **in-file axioms 探针**（副本 `Kepler/Text/VasMasterKit_probe.lean` = 交付原文 + 文末 9 条
   `#print axioms`；`--root=<wt>/lean`，RC=0）：`logs/probe_infile.log`
   ```
   pweiwbz_str_arc     [propext, Classical.choice, Quot.sound]
   pweiwbz_B_norm_ne   [propext, Classical.choice, Quot.sound]
   pweiwbz_C_norm_ne   [propext, Classical.choice, Quot.sound]
   pweiwbz_C_a12       [propext, Classical.choice, Quot.sound]
   pweiwbz_C_a12ne2    [propext, Classical.choice, Quot.sound]
   pweiwbz_Cprep2      [propext, Classical.choice, Quot.sound]
   pweiwbz_B_a30ne2    [propext, Classical.choice, Quot.sound]
   WKZZEEH_kit         [propext, Classical.choice, Quot.sound]
   TUAPYYU_kit         [propext, Classical.choice, Quot.sound]
   ```
   9/9 标准三、零 `sorryAx`。（探针副本已删除，不进 patch。）
3. **依赖面 axioms 探针**（17 件，`logs/probe_deps_axioms.log`）：`PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`、
   `coplanar_aff_gt_simple_p18`、`AZIM_COND_FOR_COPLANAR`、`CIZMRRH`、
   `localFan_p3.of_LocalFan_noIso`、`IMJXPHRv2_p28`、`BB_VV_FUN_EQ_p26`、`GSXRFWM_p33`、
   `MMS_IMP_BBS_p28`、`BBS_IMP_CONVEX_LOCAL_FAN_p34`、`LUNAR_COMM`、`w15_clf2`、`AURSIPD_p18`、
   `BASIC_IMP_NOT_J_p25`、`A_NOT_EQ2_IMP_B_p25`、`YEBWJNG_kit`、`CONDTION_A_LT_B_p25`
   —— **17/17 标准三**（无一装债）。
4. **根面探针**（本车道亲跑，主仓池 olean，未装池）：`logs/root_probe.log`，RC=0，
   589 条 = **585 `native_decide` + 标准三 + `sorryAx`**（脚本统计：total 589 / std
   `[propext, sorryAx, Classical.choice, Quot.sound]` / native_decide 585 / others 0）。
   与账本 §1 同构成。**未逐字节复刻**账本 `root.txt` 的 md5 `246e952c…`（该文件格式不在 repo 内；
   本笔改动亦不在 `Kepler.Final` 的 import 锥内，结构上不可能改变根面）。
5. **import 面自核**：`rg "^import .*VasMasterKit" lean/Kepler` = **0 命中**（本文件仍是 DAG 汇点，
   无反向依赖）。

## ④ import 变化

**无**。交付文件 import 块与起点逐字相同（36-51 行未动）；三件新声明只消费既有闭包里的
`LocalAuto14`（PROPERTIES…、CIZMRRH 经 LA9/LA14 传递可达）、`LocalAuto18`（coplanar_aff_gt_simple）、
`LocalAuto28`（IMJXPHRv2/CHANGE_*）、`AzimBridge`（经 LA14 传递）、`LocalAuto3`（CIZMRRH）、
`LocalAuto6`（AZIM_COND_FOR_COPLANAR）。已用 `#check` 探针逐个实证可达（`logs/import_surface_check.log`）。

## ⑤ 未消费禁项清单（逐条确认零消费）

`WGDHPPI_*` / `NOT_STR_IN_CASES_4_p25` / `NOT_STR_IN_CASES_4_1_p25` / `TUAPYYU_IMP_CASES_p25` /
`delta4_y_imp_obtuse_p22` —— **全部零消费**。新块的完整被调面（`rg -n` 逐条核过，无一是禁项）：
`GSXRFWM_p33`、`MMS_IMP_BBS_p28`、`BBS_IMP_CONVEX_LOCAL_FAN_p34`、`BB_VV_FUN_EQ_p26`、
`PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14`、`AZIM_COND_FOR_COPLANAR`、`coplanar_aff_gt_simple_p18`、
`localFan_p3.of_LocalFan_noIso`、`CIZMRRH`、`IMJXPHRv2_p28`、`BASIC_IMP_NOT_J_p25`。
非 str 事实：本笔两叶**不需要**额外非-str 生成器（`hlunar` 走 generic 支，不走 `NOT_STR`）。

## ⑥ UNRESOLVED / skip

- **无 UNRESOLVED**。
- skip（有意，留 V23）：`hval` 冗余前提未删（§①末）；`pweiwbz_str_arc` 未公开化
  （V23 若需跨文件用，需另立 public 名或复制；本车道按"私有件不外泄"处理）。
- 未做 `lake build` / `scripts/auto_gate.sh` / 任何地图仪器（AGENTS §3/§4 禁止）。
- 未装池（新 olean 只在 `/tmp/w22_out/`，主仓 `.lake` 零改动）。

## ⑦ `git apply --check`

```
$ cd ~/repos/kepler-conjecture-lean4   # clean tree, git status --short 空
$ git apply --check -p1 /tmp/w22_patch.diff
RC=0
$ git status --short        # 仍为空（主仓 tracked 文件零改动）
```
禁项复核（added 行）：
```
$ git diff -- <file> | rg "^\+" | rg -n "\baxiom\b|\badmit\b|\bnative_decide\b|\bsorry\b|sorryAx" | wc -l
0
$ git diff -- <file> | rg "^-" | rg -v "^---" | wc -l
0
$ git diff --numstat -- <file>
171	0	lean/Kepler/Text/VasMasterKit.lean
```
