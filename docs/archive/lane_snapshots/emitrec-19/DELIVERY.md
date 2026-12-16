# DELIVERY — emitrec-19（修 `emit_rpn.py` 递归，把 19 条 no_case 变成可探）

- 车道：`emitrec-19`；工作单：`/tmp/emitrec-19-workorder.md`
- 主仓 HEAD：`518f01dd`（`docs(history): 补 gamma4-w4 行`，2026-11-05）
- 工作目录：`/tmp/emitrec/`；修复只在 `/tmp/emitrec/wt/pipeline/interval/emit_rpn.py`
  （原件 `pipeline/interval/emit_rpn.py` sha256 `9a667f51…b8060` 未动）
- 性质：纯 Python 诊断 + 工作副本修复 + `bb_arb` 探针。**零 Lean 编译、零 `emit_lean.py`、
  零 olean、零主仓 tracked 改动**（`git diff HEAD -- pipeline` 为空；`?? lean/Kepler/Text/Gamma4*`
  为其他车道既有 dirty 面，未触碰）。

## 1. 结论先行

- **19/19 是同一个根因**：`mu6_x` 的零参定义体里残留了定义头 LHS
  （HOL 源里是 `(mu6_x : real->…->real) = <rhs>`），emitter 把 `mu6_x` 当成对自身的
  引用无限内联 ⇒ `RecursionError`。不是数学上真的无限展开。
- **逐类计数：a = 19，b = 0，c = 0。**
  - a1（定义头自引用，导致 RecursionError）：19/19；
  - a2（修掉 a1 后暴露的第二个纯代码缺口：零参定义内联成 6-向量值后被当函数应用，
    `ev_app` 只接受 `Closure`）：4/19（4 条 poly）。
- **语义环：无。** 唯一的重复名是定义头 `mu6_x -> mu6_x`（HOL 的 `(f:type) = rhs`
  定义头，不是对 f 值的使用）。环路径：15 条 mixed 为 `mu6_x -> mu6_x`；
  4 条 poly 为 `taud_D1_num_x -> mu6_x -> mu6_x` / `taud_D2_num_x -> mu6_x -> mu6_x`。
- **发出：19/19**（原 emitter 793/812，修后 812/812，skipped=0）。
- **探针：closed 0 / limit 4 / timeout 15 / error 0。**
  4 条 poly 都是 2M 节点 `limit`（pending 15–19）；15 条 `7550003505*` 全部 180 s `timeout`。
- **回归：修后重发 812 条，793 条旧 case 逐字节一致（sha256 全等，0 差异）。**

## 2. W1 — 递归根因（复现 + 定位）

### 2.1 复现

原始 emitter 对任意一条 19 记录（例：`prep-7550003505 0 3 3`）在 `translate_record`
阶段立刻 `RecursionError`（默认 limit=1000）；完整 traceback 见
`logs/repro_traceback.log`（3017 行）。调用链（按首次出现顺序）：

```
<module> -> translate_record -> term -> ev -> ev_op -> ev_app -> lookup
```

`lookup` 里零参定义的 `return self.ev(body, {})`（原文件 `emit_rpn.py:538`）与
`ev` 里 `{"const": name} -> lookup` 形成闭环；栈里唯一重复的名字是 `mu6_x`。
这与 census §2.2「`sys.setrecursionlimit(200000)` 仍立即复发」完全一致：
它是自环，不是深度不足 ⇒ **排除 (c)**。

### 2.2 根因（数据/解析伪影，不是语义环）

1. 源定义 `reference/flyspeck/text_formalization/nonlinear/nonlin_def.hl:404`：

   ```hol
   let mu6_x = new_definition `(mu6_x:real->real->real->real->real->real->real) =
     (constant6 (#0.012) + constant6 (#0.07) * (constant6 (#2.52) - proj_y1)
       + constant6 (#0.01) * ((constant6 (#2.52 * &2) - proj_y2 - proj_y3)))`;;
   ```

   这是带类型标注的**零参** `new_definition`：`(mu6_x : 类型) = rhs`，
   LHS 是定义头（HOL 语法），**不是**对 mu6_x 值的一次使用。

2. `pipeline/interval/parse_defs.py:625-668` 的 `split_header` 只认
   `NAME params = body`：对 `( mu6_x ) = rhs`，`prefix[0]` 是 `(`，
   `pb.IDENT_RE.match(prefix[0])` 失败 → `return None, toks`（第 651 行），
   于是整句 `(mu6_x) = rhs` 被当作 body 交给 `parse_term`。

3. `defs_prep.json` 里 `mu6_x` 的记录：`params: []`，
   `body_ast = {"op":"=","args":[{"const":"mu6_x"}, <rhs>]}`。
   全库扫描：`defs_prep.json` 中 **只有 mu6_x 一个**零参定义的 body 是
   「LHS == 自身名」的等式（`__meta__/__unsupported__` 之外）。

4. `emit_rpn.RPNEmitter.lookup` 对零参定义直接 `self.ev(body, {})` 内联；
   `ev` 见到 `{"const":"mu6_x"}` 又走 `lookup` ⇒ 自环。

### 2.3 19 条逐条归类

15 条 `7550003505*`：`mu6_x` 在记录体里被直接引用（模块级零参定义）→ 栈 `mu6_x -> mu6_x`。
4 条 poly：记录体是 `taud_D1_num_x x1…x6` / `taud_D2_num_x x1…x6`，这两个零参定义体内
`let mu = mu6_x` → 栈 `taud_D{1,2}_num_x -> mu6_x -> mu6_x`。

| 类别 | 条数 | 说明 |
|---|---:|---|
| (a) 代码/数据缺口，可修 | **19** | a1 定义头自引用 19；a2 `ev_app` 非 Closure 应用缺口 4（poly） |
| (b) 真·语义无限展开 | 0 | `mu6_x` 定义有限；LHS 是定义头 |
| (c) 递归深度设置 | 0 | 200k 仍复发，自环而非深度 |

## 3. W2 — 最小修复（仅工作副本）

`patch.diff`（73 行）三处改动，全部在 `emit_rpn.py`：

1. **`strip_def_header(name, body)`**（新增）：零参定义体若是 `{"op":"="}` 且 LHS 去掉
   `paren` 包装后恰为**定义自身名**，取出 RHS 作为定义体。只对「LHS == 自身名」触发，
   其它 `=` 原样返回——不改写任何真实等式约束，也不把定义兜底成常数/True。
2. **内联环检测**（`lookup`）：`self.inline_stack` 记录零参定义内联栈；重复出现即
   `raise Skip("recursive constant definition: a -> b -> a")` 打印完整环路径。
   真语义环从此是**逐条 Skip + 环路径**，不再是 `RecursionError`。
3. **`ev_app` 非 Closure 应用**：`lookup(name)` 内联出 `PointWise`/`TupleVal`
   （6-向量值）后，用 `apply_value` 逐点施加实参——与既有的「head 已是值」分支语义一致。
   这是把 4 条 poly 发出来的必要条件；不涉及任何兜底。

自检 `selftest()` 全部通过；19 条全部 `EMIT`：

| id | class | vars | ops | disj | 中点冒烟 |
|---|---|---:|---:|---:|---|
| prep-7550003505 0 0 3 | mixed | 6 | 33238 | 8 | OK |
| prep-7550003505 0 1 3 | mixed | 6 | 32013 | 5 | OK |
| prep-7550003505 0 2 3 | mixed | 6 | 35440 | 6 | OK |
| prep-7550003505 0 3 3 | mixed | 6 | 35545 | 8 | OK |
| prep-7550003505 0 3 4 | mixed | 6 | 35383 | 7 | OK |
| prep-7550003505 1 1 3 | mixed | 6 | 30808 | 4 | OK |
| prep-7550003505 1 2 3 | mixed | 6 | 34225 | 4 | OK |
| prep-7550003505 1 3 3 | mixed | 6 | 34330 | 6 | OK |
| prep-7550003505 1 3 4 | mixed | 6 | 34168 | 5 | OK |
| prep-7550003505 2 2 3 | mixed | 6 | 37662 | 6 | OK |
| prep-7550003505 2 3 3 | mixed | 6 | 37757 | 7 | OK |
| prep-7550003505 2 3 4 | mixed | 6 | 37595 | 6 | OK |
| prep-7550003505 3 3 3 | mixed | 6 | 37862 | 9 | OK |
| prep-7550003505 3 3 4 | mixed | 6 | 37700 | 8 | OK |
| prep-7550003505 3 4 4 | mixed | 6 | 37548 | 8 | OK |
| prep-1347067436 | poly | 6 | 1085 | 4 | OK |
| prep-6601228004 | poly | 6 | 523 | 2 | OK |
| prep-6877738680 | poly | 6 | 1081 | 4 | OK |
| prep-9692636487 | poly | 6 | 523 | 2 | OK |

结构性对齐：19/19 的 `1 + len(disj)` 与 `prep_queue.jsonl` 的 `disjuncts` 字段完全一致；
`vars` 均为 6，与队列 `nvars` 一致；`notes` 只有「N 路析取」记录，无被丢弃前件/choice。

## 4. W3 — 探针

命令（与 census §3 一致，**无 `--vars`**）：

```sh
nice -n 19 ~/c17_backup/tools/prep-p2/bb_arb /tmp/emitrec/cases/<safe>.json \
  --prec 64 --max-nodes 2000000 --cert /tmp/emitrec/certs/<safe>.cert.json
```

并发 3（`ThreadPoolExecutor(3)`），单条 180 s 墙钟（`subprocess` + `killpg(SIGKILL)`），
cert 记录字节数后立即删除（本批无 closed，全部 cert_bytes=None，未落盘）。

| id | class | probe_status | leaves | nodes | pending | wall_s | ops | T_pred (s) | bucket |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| `prep-1347067436` | poly | limit | — | 2000000 | 15 | 46.8 | 1085 | na | C |
| `prep-6601228004` | poly | limit | — | 2000000 | 17 | 38.6 | 523 | na | C |
| `prep-6877738680` | poly | limit | — | 2000000 | 19 | 62.4 | 1081 | na | C |
| `prep-9692636487` | poly | limit | — | 2000000 | 15 | 38.0 | 523 | na | C |
| `prep-7550003505 0 0 3` | mixed | timeout | — | — | — | 180.0 | 33238 | na | C |
| `prep-7550003505 0 1 3` | mixed | timeout | — | — | — | 180.0 | 32013 | na | C |
| `prep-7550003505 0 3 3` | mixed | timeout | — | — | — | 180.0 | 35545 | na | C |
| `prep-7550003505 0 3 4` | mixed | timeout | — | — | — | 180.0 | 35383 | na | C |
| `prep-7550003505 1 1 3` | mixed | timeout | — | — | — | 180.0 | 30808 | na | C |
| `prep-7550003505 1 3 3` | mixed | timeout | — | — | — | 180.0 | 34330 | na | C |
| `prep-7550003505 1 3 4` | mixed | timeout | — | — | — | 180.0 | 34168 | na | C |
| `prep-7550003505 3 3 3` | mixed | timeout | — | — | — | 180.0 | 37862 | na | C |
| `prep-7550003505 3 3 4` | mixed | timeout | — | — | — | 180.0 | 37700 | na | C |
| `prep-7550003505 3 4 4` | mixed | timeout | — | — | — | 180.0 | 37548 | na | C |
| `prep-7550003505 0 2 3` | mixed | timeout | — | — | — | 180.0 | 35440 | na | C |
| `prep-7550003505 1 2 3` | mixed | timeout | — | — | — | 180.0 | 34225 | na | C |
| `prep-7550003505 2 2 3` | mixed | timeout | — | — | — | 180.0 | 37662 | na | C |
| `prep-7550003505 2 3 3` | mixed | timeout | — | — | — | 180.0 | 37757 | na | C |
| `prep-7550003505 2 3 4` | mixed | timeout | — | — | — | 180.0 | 37595 | na | C |

**统计**：closed 0 / limit 4 / timeout 15 / error 0；cert 落盘 0 个（本批无 closed）。

T_pred 公式：`T ≈ L×(0.032 + 8e-5·ops)`（秒，census E3.1）；分档 A ≤ 3600 s，
3600 < B ≤ 14400 s，其余 C。**未 closed 的条目不外推，一律记 C**。

## 5. 正确性验证（防止「修出假 case」）

1. **回归**：原 emitter 发 793 条（19 条 RecursionError Skip），修后发 812 条；
   793 条共同 case 的 sha256 **逐字节全等，0 差异**（`logs/regression_diff.log`）。
2. **4 条 poly 独立数值校验**（`work/verify_poly.py`，不经过 emitter 的展开器）：
   按 `nonlin_def.hl` / `sphere.hl` 手写 `delta_x / delta_x1 / mu6_x / flat_term /
   taud_x / taud_D1_num_x / taud_D2_num_x` 浮点实现，在 case 盒内随机取点，
   把 case 的每条 prog（主 + disj）在退化盒上求区间，检查包含手算值：
   **1,888 次 prog-点求值，0 次包含失败（相对容差 1e-9），0 次符号不一致**；
   其中 128 个点因 `delta_x < 0`（sqrt 非实）跳过。严格有理包含的最大偏差
   ≤ 2.3e-13，即参考实现自身的 double 舍入量级。
3. **mu6_x 单元校验**（`work/test_mu6.py`）：直接用修后 emitter 展开
   `{"const":"mu6_x"}`、施加 6 个变量并编译，在 200 个随机点与手写公式对比：
   **0 mismatch**。这正是 15 条 `7550003505*` 新启用的唯一新定义路径。
4. 4 条 poly 的独立数值校验同时覆盖了 `taud_x/taud_D1/taud_D2` 的 6-向量应用路径
   （即修复 3 的 `apply_value` 分支），且符号全对。

## 6. 值不值得继续（一句话）

**值得把「修 emitter」这一步收下（代价极小、19 条全可发、793 条零回归），但这 19 条本身
按 2M/180 s 的 plain B&B 仍没有一条 closed：4 条 poly 停在 pending 15–19 的 limit
（与 census 里 9 条 limit 同一「曲面/guard 边界停滞」画像），15 条 mixed 全部 180 s 超时、
连 pending 都拿不到——要排期必须先上 `--bbg --disj-gd`/disj 专用路线并做 limit 阶梯，
而不是继续加墙钟。**

## 7. 产物清单

- `DELIVERY.md`（本文件）
- `emit_delta.tsv`（19 行，表头逐字按工单）
- `patch.diff`（对 `emit_rpn.py` 的修复，仅工作副本）
- `logs/`
  - `repro_traceback.log`：原始 emitter 的完整 RecursionError traceback（3017 行）
  - `cycle_trace.log`：19 条逐条环路径
  - `emit19_patched.log` / `emit812_orig.log` / `emit812_patched.log`：发射日志
  - `regression_diff.log`：793 条逐字节回归结果
  - `verify_poly.log`：4 条 poly 的独立数值校验
  - `test_mu6.log`：mu6_x 单元校验
  - `probe_results.jsonl`（原始 JSONL）/ `probe_<safe>.log`（逐条 stdout/stderr，
    timeout 件为空——块缓冲 + SIGKILL，与 census §3 同因）
  - `probe_runner.log`
- 工作脚本留在 `/tmp/emitrec/work/`（`repro.py`、`repro_orig.py`、`trace_cycle.py`、
  `trace_all.py`、`verify_poly.py`、`test_mu6.py`、`run_probes.py`、`gen_tsv.py`）。
