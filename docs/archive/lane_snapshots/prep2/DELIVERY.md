# Phase 4 prep 重求解 P2 车道 — 交付报告

日期：2026-10-23
工作树：`/tmp/p4p2`（从 main HEAD `b403c17b` 克隆）
纪律：全程 `nice -n 19`；求解最多 2 并发；Lean 一次一个目标、未用 `-j/-K`；
未跑 `auto_gate.sh`；未 git add/commit/push；未改 `lean/Kepler/Text/*`。

---

## 0. 结论（先行）

1. **队列可用**：812 条记录全部入队
   (`pipeline/interval/out/prep_queue.jsonl`)，含 idv/family/line/route/class/
   ops/ite/nvars/叶数档/case JSON/阻塞标记。R1 101 条已用 bb_arb 实测探针
   （400k 节点 / 20 s 上限），pilot 6 条回归 **PASS**（plain/TM 叶数与节点数
   逐项等于 prep1 DELIVERY）。
2. **defs/发射器两个 pilot blocker 已修**：`g` / `mud_*_x_v1` 六向量缺失、
   以及 defs 返回函数/6-向量时调用 9 个参数的 arity 问题；全量 prep 发射
   745→**793/812**，余 19 条全部是 `recursion limit`（真深记录）。
3. **`--leaves=N` 的 `_sub` bug 已修**：采样路径的 `modBox` 现在取收缩后的
   网格盒（与 tree 根一致），并新增 `--leaf-start=N` 以采样证书后段的 TM 区。
4. **R1 新增 12 条 Lean 内核闭合**（均非 pilot 记录）：`lake build` 全绿，
   `#print axioms` 全部为 `propext, Classical.choice, Quot.sound`；
   0 `native_decide`/`admit`/新 axiom/sorry。求解 ≤0.03 s/条，单模块 build
   5.5–58.6 s。
5. **混合 checker GO（有成本前提）**：复用/补齐了 main+tm 同树内核件
   （新 `CertMixed.BBTreeM`，因 `CertG` 在 HEAD 已因 SF-42 sqrtRel 后 pilot
   失烤而无法重编）。202 叶样本（12 tm）build 绿、标准三；46,099 叶全树
   发射 2.6 s / 132 shards / 29 MB。实测纯 tm 叶 **1.33 CPU-s/叶**，
   外推全案 **≈3.1 CPU-h**（plain 路线约 15 CPU-h）。时间盒内未跑全树 build。

---

## 1. 队列口径与规模

产物：`pipeline/interval/out/prep_queue.jsonl`（812 行，一行一记录），
生成器 `pipeline/interval/prep_queue.py`。

字段：`idv / family / line / route / class / nvars / disjuncts / ops / ite /
depth / sqrt_ops / case_json / pilot_case / emit_status / probe /
leaves_known / tm_leaves_known / leaf_tier / tier_source / static_score /
blockers / flags / cost_rank`。

规模与叶数档（T0≤32 / T1≤128 / T2≤512 / T3≤2048 / T4≤8192 /
T5≤32768 / T6>32768）：

| 路由 | 记录 | 各档计数 | 阻塞 |
|---|---|---|---|
| R1 | 101 | T0 11, T1 56, T2 16, T3 5, T4 3, T5 3, T6 7 | 5 |
| R2 | 665 | T0 10, T1 4, T2 9, T3 77, T4 7, T5 12, T6 546 | 10 |
| R3 | 39 | T0 5, T5 18, T6 16 | 39 |
| R4 | 7 | T2 1, T5 1, T6 5 | 7 |

R1 阻塞 5 条 = `prep-2125338128`（mixed checker，本报告 §4）+
4 条 `emit recursion limit`（`prep-1347067436 / 6601228004 / 6877738680 /
9692636487`，无 case JSON）。R2 阻塞 10 条为 `emit recursion limit`。
R3/R4 按路由定义全部标阻塞（第三武器未建 / 手证）。

**R1 实测探针**（`prep_probe.py`，plain，400k nodes，20 s，2 jobs，
97 条有 case）：closed 32 / node-limit 63 / timeout 2 / 无 case 4。
32 条 closed 中 6 条是 pilot；其余 26 条按 plain 叶数从小到大选批。
`prep-QZECFIC wt0`（profile 归 R1，实为 sqrt+atn 混合）20 s timeout，
`prep-4680581274 delta issue-cayleyR` 同。

**回归校验**：`python3 pipeline/interval/prep_queue.py --regress` → PASS。
队列内 pilot 6 条的 `leaves_known/tm_leaves_known` 与探针 plain
leaves/nodes 均逐项等于 prep1 DELIVERY 表：

| idv | plain 叶/节点 | TM 叶/节点 |
|---|---|---|
| prep-2125338128 | 134539 / 269077 | 46099 / 92197 |
| prep-8495326405 | 48 / 95 | 41 / 81 |
| prep-2171548893 | 46 / 91 | 41 / 81 |
| prep-5550839403 delta | 1729 / 3457 | 1728 / 3455 |
| prep-9368433105 | 26 / 51 | 26 / 51 |
| prep-5557288534 delta | 487 / 973 | 487 / 973 |

叶数档来源标注：`pilot`（pilot 实测）、`measured`（本 lane 探针实测）、
`static`（未探针记录，`score = ops + 6*ite + 20*sqrt_ops` 的静态档，
只用于排序，不是测量值）。

---

## 2. 工具链修复

### 2.1 `defs_prep` 缺符号（pilot blocker 2）

`parse_defs.py` 两处修复：

1. `walk_syms` 对 `app` 节点无条件加入闭包根。定义参数自身被应用时
   （`mul6 f g ... = f ... * g ...`）会把约束变量 `g` 误判成全局符号。
   现在 `app` 名在 `bound` 中则跳过。`g` 从 missing 列表消失。
2. `extract_defs` 用 OCaml `let` 名而不是引号内声明的常量名
   （`let mud_135_x = new_definition \`mud_135_x_v1 ...\``）。现在优先使用
   引号内名字，读不出时回退 `let` 名。`mud_126_x_v1 / mud_135_x_v1 /
   mud_234_x_v1` 全部进入 defs，`--in ineqs_prep_ast` 闭包 missing=0。

### 2.2 六向量/柯里化调用（新发现，pilot 未列）

修复后仍有 48 条记录 `arity mismatch applying 'mud_*' (9 args, 3 params)`
（`flat_term2_*`、`gamma3f_x_div_sqrtdelta`、`gamma23_full8_x` 等同型）：
定义返回函数/6-向量，语句把剩余 6 个变量继续应用。`emit_rpn.py` 的
`ev_app` 现在先代换声明参数，再把剩余实参应用到结果值；不改变已闭合
记录的语义。

### 2.3 `--leaves=N` `_sub` bug

`emit_lean.py` 采样分支把 `modBox` 写成原始 case box，而 `reconstruct`
的树根是 `sample_leaves` 返回的收缩网格盒，`boxSub` 的 `decide` 因此证伪。
现在采样分支 `box = box_lit(rootfrac)`；并新增 `--leaf-start=N`（跳过证书
前 N 叶后再采样，跳过叶若落在网格盒内仍纳入，保证完整分割），用于采样
证书后段的 tm 叶区。

**全量发射结果**：793/812 条 case JSON（`out/cases_prep_all/`），
19 条 SKIP 全部 `recursion limit`（15× prep-7550003505 + 4 条）。
pilot 6 条 case JSON 重新发射后 md5 与 prep1 完全一致。

---

## 3. R1 批量闭合（12 条，全部新增）

流程：case JSON → `bb_arb --tm`（预算 4M 节点 / 600 s，实际 ≤0.03 s）→
plain 证书（Lean 现行 BBTree 只收全 main 叶）→ `emit_lean.py` →
单目标 `lake build` → `#print axioms`。

| # | idv | module | plain 叶 | TM 叶 | shards | build s | axioms |
|---|---|---|---|---|---|---|---|
| 1 | prep-1965189142 34 | C1965189142_34 | 1 | 1 | 1 | 28.08* | 标准三 |
| 2 | prep-TSKAJXY-delta_x4 | CTSKAJXY_delta_x4 | 1 | 1 | 1 | 5.52 | 标准三 |
| 3 | prep-6096597438 a | C6096597438a | 1 | 1 | 1 | 5.61 | 标准三 |
| 4 | prep-8631418063 | C8631418063 | 12 | 12 | 1 | 6.04 | 标准三 |
| 5 | prep-4559601669b | C4559601669b | 27 | 27 | 1 | 6.73 | 标准三 |
| 6 | prep-4559601669 | C4559601669 | 40 | 40 | 1 | 7.37 | 标准三 |
| 7 | prep-8346775862 | C8346775862 | 40 | 40 | 1 | 7.49 | 标准三 |
| 8 | prep-4680581274 delta top issue | C4680581274deltatopissue | 49 | 27 | 1 | 9.22 | 标准三 |
| 9 | prep-1117202051 | C1117202051 | 152 | 80 | 5 | 20.52 | 标准三 |
| 10 | prep-6170936724 | C6170936724 | 354 | 353 | 10 | 26.25 | 标准三 |
| 11 | prep-1348932091 delta | C1348932091delta | 711 | 711 | 8 | 36.86 | 标准三 |
| 12 | prep-2485876245a | C2485876245a | 1731 | 1731 | 21 | 58.56 | 标准三 |

\* 首条 build 含依赖重放（CertBool/CertTM 等），单独看模块约 5–6 s。

- 证书：`out/prep_run/certs/<id>_{plain,tm}.cert.json`（24 个）。
- `prep-8346775862` 核心是 2 路析取，证书命中 `disj:0`，发射为 BBTreeD，
  终定理是“存在析取项成立”，同样标准三、无 sorry。
- 被筛掉的 2 条：`prep-ZTGIJCF0`、`prep-6096597438 b`（含 atan，plain
  emitter 需要 `--fill` 的 trans 参数）；已用两条纯多项式记录替换。
- 模块 `#print axioms` 原文：`'..._pos' depends on axioms:
  [propext, Classical.choice, Quot.sound]`（12/12，build log 在快照）。
- 源码零 `native_decide`/`admit`；`sorry` 只出现在 docstring 文本。

合计新增叶数 3,119（plain 口径），总 build 墙钟 218.25 s。

---

## 4. 混合 checker（main + tm 同树）— GO，成本前提

### 4.1 现状与 blocker

- `CertG.BBTreeG` 本来就有 `.leaf`（checkPos）和 `.taylorLeaf`（checkPosTM）
  两种叶；**但 `CertG` 在 HEAD 不能重编**：其 sqrt/TM pilot
  （`exGExprTM`、`exTM1B` 等）在 SF-42 sqrtRel 粒度变更后 `by decide`
  返回 false，且 CertG 不在默认构建闭包，旧 olean 掩盖了问题。
- 因此新增最小内核件 `lean/Kepler/Interval/CertMixed.lean`：
  `inductive BBTreeM n e` = `.leaf box (checkPos e box = true)` |
  `.taylorLeaf box ps (checkPosTM e box ps = true)` | `.node`；
  `covers/coversB/coversB_sound/bb_soundM` 与 `CertG` 同构（只保留
  全局表达式，不含 pilot）。零 sorry/新 axiom，`decide` 全部内核检查。
- `emit_lean.py` 新增 `--mixed-tm`：证书 hit ∈ {main, tm}，main 叶发射
  `.leaf box (by decide)`，tm 叶发射 `.taylorLeaf box TMParams.empty
  (by decide)`；自动 shard（BBTreeM shards + splitOKB 骨架）。当前仅支持
  无 sqrt/div/trans 的表达式（本记录是纯多项式，TMParams 全空）。

### 4.2 验证与成本

- **样本**：`prep-2125338128` TM 证书，`--leaves=100 --leaf-start=36300`
  → 202 叶（12 tm），5 shards；逐 shard + root 全部 `lake build` 绿，
  `CBench2125M_pos` 标准三。shared 源码/日志在快照。
- **全树发射**：46,099 叶（39,532 main + 6,567 tm），132 shards，
  29 MB，2.63 s，无 reconstruct 错误（发射到 /tmp，未 build）。
- **纯 tm 叶基准**：128 个 tm 叶一个 shard = **169.98 s** ⇒ 1.33 CPU-s/叶
  （main 叶同规模 shard 约 6–10 s，≈0.05–0.08 s/叶）。
- **全案外推**：6,567×1.33 + 39,532×0.06 ≈ 11,100 CPU-s ≈ **3.1 CPU-h**
  （单核口径；plain 134,539 叶约 15 CPU-h；repair 模拟 97,403 叶约 11 CPU-h）。
  132 个 shard 可在多核并行，单核墙钟约 3.1 h。
- **裁决：GO**。内核路径可编译、可闭合、无新公理；未在 1.5 h 时间盒内
  跑全树 build，建议在目标机独占窗口按 shard 分批 build（每 shard 128 叶
  ≈170 s，132 shards）。

---

## 5. 雷区（从 #460 起）

- **#460** `parse_defs.walk_syms` 的 `app` 节点必须做 binder 检查：定义参数
  被应用会产生幻影全局符号（`g`），并可能让闭包 missing 列表假阳性。
- **#461** `extract_defs` 必须用引号内声明的常量名：OCaml `let` 名可与
  HOL 常量名不同（`mud_135_x` vs `mud_135_x_v1`，`VORONOI_SET` vs
  `voronoi_set`）；按 `let` 名索引会让语句符号“缺定义”。
- **#462** prep 语句会对返回函数/6-向量的定义继续应用 6 个变量
  （`mud_*_x_v1 y2 y4 y6 x1..x6`）。发射器必须支持柯里化过应用，
  不能要求实参数 == 声明参数数。
- **#463** `emit_lean --leaves` 的 `modBox` 必须取 `sample_leaves` 返回的
  收缩网格盒；取原始 case box 会让 `_sub` 的 `decide` 逐维证伪。
- **#464** `--leaves` 前缀采样只覆盖证书前段；2125 的 tm 叶从第 36,364 叶
  才开始，必须用 `--leaf-start`，否则混合样本里 tm 叶数为 0。
- **#465** `CertG` 在 HEAD 不可重编：旧 sqrt/TM pilot 未随 SF-42 sqrtRel
  重烤，且模块不在默认闭包，残留 olean 会造成“假绿”。混合路径请用
  `CertMixed`，不要 import `CertG`。
- **#466** 混合树 shard 必须设 `maxRecDepth 1000000`；默认 1000 在 64 叶
  嵌套树上会在叶 `decide`/coversB 处 recursion depth 报错。
- **#467** `BBTreeM.leaf` 只有 `(box) (hcert)` 两个参数（无 `el/hsame`）；
  从 `BBTreeG.leaf` 复制 4 参数形式会 type mismatch。
- **#468** build 缓存陷阱（SF-42 已记）：`.lake` 可能把源变更/缺失 olean
  判 fresh；诚实重编目标前删 `{olean,ilean,trace,hash}` 或看 `Building` 行。
  本 lane 首次 12 条 build 前未清缓存，但目标源为新文件，不触发假绿；
  `CertMixed` 首次 build 为真实编译。
- **#469** 队列静态叶数档不可当测量值：同 ops=77 的 R1 记录实测 487 /
  1729 / 134,539 叶；选批必须以探针/实测为准，pilot 6 条已回归。

---

## 6. 产物 md5

脚本/队列：

| 文件 | md5 |
|---|---|
| pipeline/interval/parse_defs.py | e572d7b26b7c0405bd58c48bfa828e80 |
| pipeline/interval/emit_rpn.py | 736eb0a44be2e58f484debcf0e18b2ee |
| pipeline/interval/emit_lean.py | 2444df255dbce100ac355764ad9069fc |
| pipeline/interval/prep_queue.py | fddbb72b0a9748fb466c9efd71ca55ca |
| pipeline/interval/prep_probe.py | d0a8296ab2790a0ed10c15ddd581425e |
| pipeline/interval/out/prep_queue.jsonl | d434aef3a70ea25dd39d31eca2664520 |
| pipeline/interval/out/defs_prep.json | 8965163cc9fa4b1cad17d3ce2e4f98e3 |
| lean/Kepler/Interval/CertMixed.lean | 42ff9e93e4068774a952159ee98c2cc7 |
| lean/.../Cases/CBench2125M.lean | 9241b9032ad1277bb6bf0426f26dca9a |

R1 模块：

| module | md5 |
|---|---|
| C1965189142_34 | 783e9586782f9fbf7f64a774b76a601f |
| CTSKAJXY_delta_x4 | 9fccef10ace91703351f179e7d460cfd |
| C6096597438a | d547c54b510e70bd7e93f2ae6ab0a14d |
| C8631418063 | eb57979ddc3b55b4a6f169f80d7fb223 |
| C4559601669b | b47ab828aff4769650f6c29d0bf77f00 |
| C4559601669 | c6de81aeba2e4eff149d47d98e1f636f |
| C8346775862 | cf5c2cfcffb492e148160bf241673fa3 |
| C4680581274deltatopissue | fc7350369a4dad8dc9ae70865d5955b4 |
| C1117202051 | 61b03c40b56de0ab726138e94f0de017 |
| C6170936724 | b9a3e9894d8b299741301331d735de80 |
| C1348932091delta | e91e824aff08664ec1ee03d9bc189d36 |
| C2485876245a | 7d4485c8c3bce8cbeedaf8ef9ffac0bd |

case/cert 的逐条 md5 见 `logs/r1_batch_manifest.json`；全量 md5 清单见
快照 `MD5SUMS`。

---

## 7. 快照内容

`~/c17_backup/lane_snapshots/prep2/`：

- `DELIVERY.md`, `PROGRESS.md`
- `pipeline/`：4 个修改脚本 + 2 个新脚本
- `pipeline_out/`：`defs_prep.json`, `prep_queue.jsonl`, `prep_probe.jsonl`,
  `emit_all_cases.log`, `r1_batch_manifest.json`
- `cases_prep_all/`：793 个 case JSON（队列引用）
- `scerts/`：12 条 R1 的 plain+tm 证书（24 个）
- `lean/`：12 个闭合模块 + 分片目录、`CertMixed.lean`、混合样本
  `CBench2125M.lean` + 分片
- `logs/`：全部 solver/emit/build/probe/benchmark 日志
- `MD5SUMS`：上述产物 md5

---

## 8. 下一步建议

1. **R1 收尾**：剩余 closed 候选（未选批）按 plain 叶数还有
   `prep-3078028960`(1358)、`prep-JNTEFVP 1`(3142)、
   `prep-4680581274 delta issue-cayleytr0`(5422) 等；纯多项式可直接复用
   本 runbook。含 atan/sqrt 的 R1 需要 `--fill`（FillParams stage A/B），
   不在本 lane 范围。
2. **R1 大案 2125**：用 `emit_lean.py --mixed-tm --shard-leaves=512` 发全树
   （已验证 132 shards/2.6 s），在独占窗口逐 shard build；预计 ~3.1 CPU-h。
   tm 叶的 `TMParams.empty` 已由样本验证，但全树仍应抽 3–5 个高风险 shard
   先烤（tm 叶集中区）。
3. **R2**：先按 queue 的 ops/ite 排序，选 ops<5k 且非 sqrt/atn 的 R2 小案；
   `prep-2445657182`（27k ops/72 ite）仍是重案，需要 per-node 计时/新策略。
4. **R3**：39 条全部阻塞，等第三武器（radicand 预切分 / t=√u 换元）；
   本 lane 的 currying 修复已经让 7550003505 的 case 可达（除 recursion
   limit 的 15 条）。
5. **`--leaves` 路径**：已修复并新增 `--leaf-start`；正式证书若使用采样，
   仍需确认采样盒是证书叶的完整并集（本 lane 的 reconstruct 会拒绝非分割）。
6. 若要把混合路径并入主链，建议把 `CertMixed` 加进默认构建闭包并补
   1–2 个纯内核 smoke 定理（不依赖任何 pilot 数据）。
