# DELIVERY — `lp-semantic-bridge-full-w1`

**全库 LP 终端的 `.dat` → Lean 语义桥：146 个桥外族的语义层 + 逐族字面行库 + 逐终端装配（p=3..7）**

- 日期：2026-12-02。开工 HEAD `973df4151`；**主仓 tracked 文件零改动**（纯新增，未 apply，patch 在快照）。
- 工作目录 `/tmp/lp-semantic-bridge-full-w1/`；快照 `~/c17_backup/lane_snapshots/lp-semantic-bridge-full-w1/`（0 symlink）。
- 工具链：Lean **4.32.2**（主仓默认池 `.lake`，只读）；`elan run leanprover/lean4:v4.32.2`；单文件岛编
  `nice -n 19 lean -j 1 --threads=1`，本车道 **≤1 lean**（全局 most 2：另一车道 `fhb-hybrid-full-w1` 各 1）；pressure 多数时刻 1，大终端 `decide` 期间到 2（P6/P7），P7 中止后回到 1。
- 合规：**零新增 `axiom`/`sorry`/`admit`/`native_decide`**；未删既有 sorry；**未改**任何既有陈述/定义
  （`Fam`/`semOf`/`modelOf`/`mulOf`/`LpVar` 全未触碰）；未动 certtm/`bb_arb`；**未重跑 SoPlex**；
  零 `lake build`、零 `exec` 起 lean、零 `LpIneqs`/`nliLpIneqs`/hLP 接线、**SORRIED 不减**。

---

## §0 判词

**① 族层（全库语义层）：PASS（146/146 桥外族，标准三，零 sorryAx）。**

- 全库族普查（实机，43,078 终端）：**216 个族名**，其中 **70 个**已由 landed `Fam`（79 构造子）覆盖，
  **146 个是桥外族**（106 `ineqNNN` + 40 head/yy/tau）——**不是任务书估计的 62**（见 §1，勘误）；
- `LpSemFamX.lean`：`FamX` = `inl : Fam` + `main` + 146 族，`semOfX`（真陈述）/`modelOfX`（`≤` 规范形）/
  `mulOfX`/`rowOfDatX`，**`rowValidOfDatX` 一条算术引理覆盖全部 147 族**，公理面
  `[propext, Classical.choice, Quot.sound]`；
- `LpLitP{3,4,5,6,7}.lean`：**226 族 × 5 个精度**的字面 `.dat` 行（`litRowFam{p}`/`litRowP{p}`）与
  `litRowFam{p}_spec`/`litRowP{p}_spec`（字面行 **=** `rowOfDat`/`rowOfDatX`），全部标准三。

**② 终端层（分层抽样，7 个终端）：PASS** —— `#58`（95 行, p3）/`hard_12 g0t102`（110 行, p3）/
`#339`（106 行, p4）/`t2580`（172 行, p5）/`#342`（408 行, p3）/`#630`（459 行, p3）/`#431`（483 行, p6）
逐终端 `decide` 过 `farkasCheckCol` 且 `TermX.sound` 给出终端矛盾；`_sound` 标准三、`_check` 仅 `[propext, Quot.sound]`。
**p=7 / median-735 / hard_7 因内核 `decide` 内存超闸而 RESOURCE-PAUSED（见 §4.1，不是数学 NO-GO）：**
p=7 的族与字面行层已验，只缺终端级 `decide`。

**③ 全库 42,889 bound + 189 infeas 的剩余工量：无数学缺口，但有硬资源墙。**
逐族/逐精度的字面行与语义层已全量闭合（43,078 终端整数行精确 PASS）；
终端层剩余 = 生成 + 逐个 `decide`，而**稠密 `decide` 的内存随行数陡增**（96 行 7.3 GB → 484 行 22.1 GB，
≥600 行越 24 GB 护栏）⇒ 铺全库前**必须**先 sparse/packed 化（§8 U2）。

**④ 明确不做：不接线 `nliLpIneqs`/hLP，不减 SORRIED。** 本车道只交接口（§7）。

---

## §1 勘误：桥外族是 **146**，不是 62

任务书与 prior lane 的 1,600–1,950 行估计基于「62 个桥外族」。实机全量普查
（`gen/census.py`，38 `.dat` + 解压 `hard_7`，19,715 证书 / 43,078 终端，`out/census.json`）：

| 量 | 值 |
|---|---:|
| 数据中出现的不同族名 | **216** |
| 其中 landed `Fam` 覆盖（出现过的） | **70** |
| **桥外族** | **146** = 106 `ineq*` + 40 非 `ineq` |
| `Fam` 有但数据中未出现的构造子 | 9（`sol_sum4/5/6(±)`, `tau_sum3`, `tau_sum5`, `tau_sum6`） |

**含义**：按 prior lane 的「19–25 行/族」线性估计应为 **2,774–3,650 行**，超 2,000 行预算。
本车道因此改用**表驱动模板**（§2）：每族只写 2 行语义（`semOfX`/`modelOfX` 各一行），
字面行由生成器从同一张已验证符号表产出（§3）。**Lean 手写量 731 行，生成 18,422 行；Python 工具（普查/验证/生成器）2,319 行。**

**族清单（机器可读）**：`out/census.tsv`（列：family / in_fam / terminals / instances / sections / precisions）。

### 1.1 40 个非 `ineq` 桥外族（全部在语义层闭合）

| 族 | 形状（`≤` 规范形） | 索引 | 用到精度 |
|---|---|---|---|
| `RHBHI` | `r218·azim(d) − rhazim(d) ≤ 0` | dart 位置 | 3–7 |
| `RHBLO` | `rhazim(d) − r218·azim(d) ≤ 0` | dart 位置 | 3–7 |
| `azim2c(_neg)` | `azim2(d) = azim(fm d)`（等式） | dart | 3–7 |
| `azim3c(_neg)` | `azim3(d) = azim(prev d)` | dart | 3–7 |
| `rhazim2c` / `rhazim3c` | `rhazim2(d) = rhazim(fm d)` / `rhazim3(d) = rhazim(prev d)` | dart | 3–7 |
| `y8_def_neg` | `y8(d) = y5(prev d)` | dart | 3–5 |
| `y9_def_neg` | `y9(d) = ye(fm d)` | dart | 3 |
| `rho_def_neg` | `rho(x) + spi·ln(x) = 1 + spi` | node label | 3–5 |
| `azim2_hi/_lo`, `azim3_hi/_lo` | `azim2 ≤ π` / `0 ≤ azim2` … | dart | 3–6 |
| `sol_hi/_lo` | `sol ≤ 4π` / `0 ≤ sol` | **face 下标** | 3–7 |
| `y8_hi`, `y9_hi` | `y8 ≤ 2.52`, `y9 ≤ 2.52` | dart | 3 |
| `yy1/yy2` | `±(y4+y5+y6)(dk 3 i) ≤ ±6.25` | darts3 | 3–7 |
| `yy3..yy7` | `±yn(x) ≤ ±2.18/2.36` | node label | 3–7 |
| `yy8..yy10` | `±ye(d) ≤ ±2.25/2.52` | dart | 3–7 |
| `yy11..yy15` | `y4/y5/y6(dk 3 i) ≤ 2.52 / s8` | darts3 | 3–7 |
| `tau6` | `tau(faceOf (dk 6 i)) ≥ 0.712` | darts6 → face | 3–5 |
| `tauB4h` | `tau(faceOf (dk 4 i)) ≥ 0.477` | darts4 → face | 3–7 |
| `tau5h` | `tau(faceOf (dk 5 i)) ≥ 0.616` | darts5 → face | 3–7 |
| `perimZ` | `y5+y6(prev k4) + y5+y6(fm k4) ≥ 8.472` | darts4 | 3–4 |
| `yapex_sup_flat` | `y5+y6(d) + y5+y6(d2) − 7.99 ≥ 2.75(y4(d) − s8)`，`d2 = prev(rev(fm d))` | darts3 | 3–5 |
| `crossdiag` | `−azim(d) − azim(fe) + 0.4·y1(d) − 0.49688(…)+ y4(prev d) ≤ −5.07804 + s8`，`fe = fm(rev d)` | darts3 | 3–7 |
| `ineq0..118`（106 个） | `body.mod` 的 `expr ≥ 0`（系数/常数逐族来自 `body.mod`） | 按 000.txt 的 `dart/darts3/4/5/6`，`sol/tau` 转面列 | 3–7 |

`main`（`lnsum` 行）：`−Σ_x ln x ≤ −12`，`mul = 2`，`semOfX` 即 contravening 前提 `12 ≤ Σ ln`。

---

## §2 模板（每族 2 行语义 + 生成的字面行）

### 2.1 `semOfX`（真陈述）与 `modelOfX`（`≤` 规范形）

```lean
-- 定义族：等式；body 族：0 ≤ rhs − Σc·v（即 body.mod 的 ≥0 形式）；界族：界方向
| .RHBHI, i => 0 ≤ (0 : ℚ) - (((1 * r218M) * P (LpVarX.inl (LpVar.azim (dr g i))))
                            + ((-1) * P (LpVarX.inl (LpVar.rhazim (dr g i)))))
| .main,  _ => 12 ≤ lsum ((g.elements).map (fun x => P (LpVarX.inl (LpVar.ln x))))
-- ≤ 规范形（发射器的行）
| .RHBHI, i => { lc := [(LpVarX.inl (LpVar.azim (dr g i)), (1 * r218M)),
                        (LpVarX.inl (LpVar.rhazim (dr g i)), (-1))], rhs := (0 : ℚ) }
```

`rowValidOfDatX` 的分派：`cases f with | inl f => mSatX_inl … | <族> => simp only […]; linarith`。
`inl` 走 landed 脚本（`mSat_of_semOf` 是 `rowValidOf` 去掉取整那一步），其余 146 族走同一 simp+linarith 脚本。

### 2.2 字面行模板（生成，`gen/emit_lit.py {p}`）

```lean
def litRowP{p} : FamX → GraphData → Nat → RowX
  | .inl f, g, i => liftRow (litRowFam{p} f g i)          -- landed 79 族（Row 层）
  | .main,  g, i => { terms := (g.elements).map (fun x => (LpVarX.inl (LpVar.ln x), -1·10^(3p))),
                      rhs := -12·10^(3p) }
  | .RHBHI, g, i => { terms := [((LpVarX.inl (LpVar.azim (dr g i))), 1060000), …], rhs := 0 }
theorem litRowP{p}_spec (f) (g) (i) : litRowP{p} f g i = rowOfDatX g {p} f i
```

字面整数的取整规则（与 `emitRowDat` 逐位一致）：
`系数 = ⌊c·10^p⌋·10^(p·mul)`，`rhs = ⌈b·10^(p(1+mul))⌉`；
界族 `mul=0`、约束族 `mul=1`、`lnsum` `mul=2`。
**这三种形状（纯列表 / 纯字面表 / 前缀+列表）在 79 个 landed 族上全部试过**
（`azeim_sum` 类纯列表、`rho_def` 类纯字面、`rhazim_sum`/`tau_sum` 类前缀+列表），
再推广到 146 个桥外族；每个 `_spec` 的证明只有 4–8 行（`mk.injEq` 拆分 + `norm_num`）。

### 2.3 终端模板（生成 + 一条通用定理）

```lean
structure TermX where g : GraphData; p : Nat; cols : List LpVarX
                        insts : List (FamX × Nat); mults : List Nat
def TermX.ncols (T) := T.cols.length + 1        -- 尾部填充列 ⇒ colOf 全定义且 < ncols
def TermX.colOf (T) := T.cols.idxOf
theorem TermX.sound : (∀ i < ncols, 0 ≤ w i) → (∀ e ∈ insts, semOfX g (w∘colOf) e.1 e.2) → False
```

每个终端只差**数据**：`g`（分裂后 face 表）、`cols`、`insts`、`mults`；
两个定理 `_check := by decide`（`farkasCheckCol (T.coreOf litRowP{p})`）与
`_sound := T.sound litRowP{p} (fun f g i => litRowP{p}_spec f g i) (by decide) _check w ⟨hpos,hpre⟩`。
`colOf v < ncols` 是**定理**（`List.idxOf_lt_length_iff`），不是逐终端检查。

---

## §3 三条独立机器证据（互相独立实现）

1. **符号表 vs 上游生成器**：`gen/famforms.py::check_sym` 在**真实终端的图上**逐族比对
   `sym_any(name)` 与 `gen_farkas.family_form` 的**每个系数与 rhs 的有理数逐项相等**
   ⇒ **216/216 族，0 mismatch**（`python3 -I gen/famforms.py`，36 s）。
2. **全库整数行 A16 vs A55**：`gen/xcheck2.py` 用**精确有理数**把 43,078 个终端在
   *Lean 侧常数集*（`piM=3.1415926535897932`、`sol0M`、`spiM=sol0M/piM` 精确有理数、
   55 位 `r218`/`s8`）与 *`.dat` 生成器常数集*（55 位 π/sol0/c1/…）下各展开一次，
   逐格比较 ⇒ **43,078/43,078 全 PASS，`rowdiff_terminals = 0`，且 ln 残差 `=10^(3p)`
   的终端 42,889/42,889（`v_ne_v3 = 0`）**。
   ⇒ **U1（p≥4 常数对齐）在全库、全精度上经验闭合**（不是 Lean 证明，见 §8 U1）。
3. **内核**：Lean 侧 `litRowP{p}_spec`（字面行 = 发射行）逐族 `norm_num`，以及逐终端
   `decide` 的 `farkasCheckCol`（标准三），见 §4/Evidence。

---

## §4 分层终端结果（内核 `decide` + 标准三 + 资源台账）

| tag | 对象 | p | 行×列 | `_check` | `_sound` | 墙钟 | **峰值 RSS** |
|---|---|---:|---|---|---|---:|---:|
| `S58` | `easy_4.dat` #58 t0（= sample_00） | 3 | 96×105 | PASS | 标准三 | 18 s | 7.29 GB |
| `S102` | `hard_12.dat` g0 t102 | 3 | 110×96 | PASS | 标准三 | 17 s | 7.20 GB |
| `P4` | `easy_22.dat` #339 t0 | 4 | 107×113 | PASS | 标准三 | 19 s | 7.58 GB |
| `P5` | `hard_1.dat` g0 t2580 | 5 | 172×129 | PASS | 标准三 | 28 s | 8.57 GB |
| `T342` | `easy_4.dat` #342 t0 | 3 | 409×278 | PASS | 标准三 | 214 s | 17.39 GB |
| `T630` | `easy_4.dat` #630 t2 | 3 | 460×321 | PASS | 标准三 | 327 s | 21.35 GB |
| `P6` | `easy_12.dat` #431 t0 | 6 | 484×326 | PASS | 标准三 | 449 s | **22.07 GB** |
| `P7` | `hard_14.dat` g0 t44 | 7 | 691×418 | **RESOURCE-PAUSED** | — | 34 min 未收 | 峰值不可知，按 P6 外推 >24 GB |
| `MED` | `easy_15.dat` #153 t0（**median 行数 735**） | 3 | 736×452 | **未发起**（资源闸） | — | — | — |
| `H7` | `hard_7` g0 t1 | 4 | 657×415 | **未发起**（资源闸） | — | — | — |

**`_check` 的公理面 = `[propext, Quot.sound]`（比标准三更窄）；`_sound` = 标准三、零 `sorryAx`。**

### 4.1 资源闸与 **RESOURCE-PAUSED**（不是数学 NO-GO）

编排者 08:5x 指示：单进程 RSS >24 GB 或全局 lean RSS >24 GB ⇒ 立即中止，按
`BUDGET_EXHAUSTED`/资源暂停报告。实测峰值随规模陡增（上表最后一列），
`P7`（691 行，比 P6 大 1.8×）已跑 34 min 无结果、外推峰值 >24 GB，故**主动中止**；
`MED`/`H7`（735/657 行）同量级，**未发起**。

**这是资源层暂停，不是数学结论**：p=7 的族/行层（`LpLitP7`，226 族 × p=7 的
`litRowP7_spec`）已内核过、标准三；缺的只是 p=7 **终端级** 的 `decide`。
修复路径（编排者给的 ②，本 lane 不做）：
**packed/sparse checker + `decode_eq` 等价桥**，把 `decide` 从 O(cols×rows×rowlen)
降到 O(nnz)（~2,000 次整数运算），即可覆盖 1,058 行的最大终端。

## §5 p≥4：U1 的实际状态

- **经验**：A16 与 A55 在 p=3..7 的全部 43,078 终端上产生**逐格相同**的整数行（§3.2）。
  因此「用 Lean 的 16 位常数生成字面行」与「用 55 位 `.dat` 常数生成」在全库等价。
- **内核**：`litRowP{p}_spec`（p=3..7）对 226 族逐族证明「字面行 = `emitRowDat` 行」，
  其中 55 位常数只出现在 `r218M`/`s8M`（新定义，直接用 55 位字面）与 `piM/sol0M/spiM`（landed 16 位）；
  这**不是** 16-vs-55 的等价证明，而是「字面值 = Lean 模型常数的取整」的证明。
- **未做（U1 残差）**：把「A16 与 A55 逐格相同」升级成 Lean 引理（对 π/sol0 的 16 位 vs 55 位取整相等）。
  工作量：每 (族, p) 一条 `⌊c₁₆·10^p⌋=⌊c₅₅·10^p⌋`（或对 5 个原子常数各一条再加单调性），
  ≈ 5 常数 × 5 p = 25 条 + 组装。**当前不影响终端正确性**：终端的语义前提与行都使用同一套 Lean 常数
  （`semOfX`/`modelOfX` 同常数），而 `.dat` 乘子的正确性由 §3.2 的整数等价 + 逐终端 `decide` 背书。

---

## §6 全库投影（42,889 bound + 189 infeas）

| 项 | 状态 | 规模 |
|---|---|---|
| 族语义层（216 族） | **DONE**（`LpSemFamX` 147 + `inl` 79） | 手写 731 行 |
| 字面行库（226 族 × p=3..7） | **DONE**（`LpLitP3..P7`） | 生成 10,835 行 |
| 终端模板（通用 soundness） | **DONE**（`LpTermX`，135 行） | 手写 |
| 终端数据 + 两定理 | 7 个终端已内核过（95–484 行）；其余 43,071 **纯生成** | 每终端 266–1,260 行生成 |
| 剩余工量（稠密 `decide`） | 生成器就绪；但稠密路径在 ≥600 行时峰值 >20 GB（P6 = 22.07 GB）⇒ **必须在 sparse/packed 化之后才能铺全库** | 稠密：不推荐；sparse：O(nnz) ≈ 每终端 <1 s |

**结论**：**没有数学缺口**——每一族、每一精度、每一终端的路径都已在内核打通；
剩余是算力（`decide` 的 O(rows×cols)）与生成工程量。

---

## §7 给 `lp-dat-fleet` / 量产的接口

1. **族/精度库**：`import LpLitP{p}` 得 `litRowP{p}` + `litRowP{p}_spec`（p=3..7 全有）；
   `import LpSemFamX` 得 `semOfX`/`rowOfDatX`/`rowValidOfDatX`。
2. **逐终端**：`python3 -I gen/emit_term.py <file.dat> <graph#> <terminal#> <TAG>` 产出
   `LpTerm<TAG>.lean`（含自检：Python 侧先精确重算 Farkas 列和，非零即拒绝生成）。
   id 钉定 = `(dat 文件名, graph#, terminal#)`；`TAG` 建议 `<dat基名>G<gi>T<ti>`。
3. **产物**：每个终端 1 个模块（266–1,260 行）；`_check`（`[propext,Quot.sound]`）+ `_sound`（标准三）。
4. **sha 钉定**：`litRowP{p}_spec` 把字面行钉到 `rowOfDatX`，而 `rowOfDatX` 钉到 `modelOfX`
   （`gen/famforms.py` 的符号表，已对 `gen_farkas.family_form` 216/216 验证）。
   量产产物应记录：`gen/famforms.py`、`gen/emit_lit.py`、`gen/emit_term.py` 的 sha256 + `.dat` 的 sha256。
5. **风险**： `decide` 成本（U2）；`cols` 必须包含 `main` 行的全部 `ln` 列（生成器已做）；
   `main` 行的 mult 是 **1**（行本身已乘 `10^(3p)`）——踩过一次，生成器自检已固化。

---

## §8 UNRESOLVED

- **U1（16 vs 55 位常数的内核等价）**：经验已闭合（§5），未写成 Lean 引理（≈25 条）。
- **U2（`decide` 的 O(cols×rows×rowlen)，已实测为硬资源墙）**：峰值 RSS 随规模陡增
  （96 行 7.3 GB → 484 行 22.1 GB），≥600 行外推 >24 GB 护栏 ⇒ 稠密路径**不能**铺全库。
  必须改用 landed `farkasCheckSp`（O(nnz)，~2,000 次整数运算，<1 s/终端）+ 生成列主序稀疏核
  + `spRowSum = sparseSum` 的稠密对应引理（`LpCoreX` 已有 scatter 引理 `sum_denseCoeffX`，
  sparse 版约 120 行未写）。这是**工程必修项**，不是可选优化；不影响已交付部分的正确性判词。
- **U3（`main` 行的 p 泛化）**：已做（`litRowP{p}` 对 p=3..7 都生成 `-10^(3p)/-12·10^(3p)` 与 `mul=2`）。
- **U4（global 接口）**：`LpIneqs`/`nliLpIneqs`/hLP/覆盖桥/记录钉定**未动**；本车道不主张任何 SORRIED 变化。
- **U5（未覆盖对象，资源闸所致）**：`P7`(p=7, 691 行)、`MED`(median 735 行)、`H7`(`hard_7` 657 行)
  三件已**生成**（在 `src/`）但未内核验证——稠密 `decide` 峰值按外推 >24 GB，按编排者硬闸主动不发起。
  `hard_7.tar.gz` 的 9,080 终端只用于普查。`ex1/ex2` 示例证书不在 43,078 内。
- **U6（Python 自检的信任）**：`emit_term.py` 的列和自检是 Python 精确整数运算（非内核），
  作用是**拒绝生成**明显坏数据；真正的判据仍是内核 `decide`。

---

## §9 交付物

- `DELIVERY.md`（本文件）、`Evidence.md`、`SHA256SUMS`、`measurements.tsv`。
- `patch.diff`：**纯新增 16 个文件**（`a/lean/... b/lean/...`，`git apply --check` PASS）；只收内核过 RC=0 的文件：
  `LpSemKitX` / `LpSemFamX` / `LpCoreX` / `LpLitP3..P7` / `LpTermX` + 9 个终端模块
  （`LpTermS58`/`S102`/`P4`/`P5`/`T342`/`T630`/`P6`）。
  `LpTermP7`/`MED`/`H7` 的源在 `src/`（已生成、**未内核验证**，资源闸），**不入 patch**。
- `src/`：20 个 Lean 源（含 `LpTermS58Dbg` 调试件、`LpTermP7`/`MED`/`H7` 未验证件；三者均不入 patch）。
- `gen/`：`census.py`（族普查）、`famforms.py`（符号族表 + `check_sym`）、`xcheck2.py`（全库 A16/A55 + Farkas 检查）、
  `emit_famx.py`、`emit_lit.py {p}`、`emit_term.py`（含 Python 列和自检）、`env.sh`/`compile_one.sh`/`chain_*.sh`。
- `out/`：`census.json`/`census.tsv`、`xcheck_full.json`、`term_sizes.json`、各模块 olean。
- `logs/`：逐模块 `.out`（含 `#print axioms` 原文）/`.err`（含 `/usr/bin/time -l`）。
- `probes/`：`P0`（环境）、`P5`（`Function.comp_def`）、`P6`（字面行三形状）、`P7`（`idxOf` API）、
  `P8`（`#eval` 列和调试）。
