# DELIVERY — fat1-terminal-export-w1

## 0. 最终状态

**总状态：PARTIAL（真实树完成；三终端 unchanged-checker 均不兼容；Lean 未启动）。** 旧 `BLOCKED_RUNTIME` 已解除。

- `TREE_EXPORTED = **GO/PASS**`：唯一 #2028 已真实导出并独立验收，不重跑。
- `LEAF_COMPATIBLE = **BLOCKED/UNRESOLVED**`：三条真实终端的 RPN/直接定义双求值与 HOL enclosure 全一致，但 unchanged Rule P、base C、朴素 IA 均 **0/3 PASS**。
- `LEAN_PILOT = **NOT_RUN**`：没有外部兼容终端，故未创建 `.lean`、未编译、无 olean，`#print axioms` N/A。
- 不预支 SORRIED −1；真实树不等于整债闭合，不把三终端失败外推成全部 248 叶失败。

## 1. 单根树与运行证据

| 项目 | 实测结果 |
|---|---|
| 唯一 HOL 进程 | `PROCESS_FINISHED`，RC=0，wall **386.635335334 s** |
| verifier SHA-256 | `444b4025d20bae541c5ee0caff0384b84c273de8075634d3ab22b3da9f3ce0da` |
| 单行输入 SHA-256 | `46dc26ec4ad24aa1bea9377385184df409a0873cee8b00acced0ccd7aa5e4739` |
| 最终 theorem hash | `8bce332b164e00df341aedb2a4c538c1` |
| 事件流 | 1,478 events，6,769,966 bytes，SHA-256 `e87fc9fc2b6c4b90ec0077aec7c61e9f6c6a49001c8977c1dff5bd796b3e3324` |
| 真实树 | **248 Taylor pass + 247 ordinary glue**；raw/mono/convex/pass_mono 全 0；max_depth 10 |
| 独立树验收 | glue open/close、父子路径/轴/点/盒、根 prep 盒、完整二叉树、stdout hash/count 全 PASS |
| 独立 ifloat 复核 | **248/248** 个 `second_error/upper/lower` 精确一致，`ifloat_bound_rechecks=248` |

urban #13037 的 248/247 仅作同哈希参考；本次独立结果也恰好为 248/247，未强行匹配。原 output 的 143.248434 s、urban 的 772.034700 s、本次 wall 与 stdout 内部 Time 均不用于全债外推。

产物：`out/hol_events.jsonl`、`out/result_tree_2028.json`、`out/RESULT_TREE_2028.tsv`、`out/TERMINALS_2028.tsv`、`out/tree_validation.json`、`out/run_audit.json`、`logs/validate_tree.log`。

## 2. 最终 OCaml/Camlp5 兼容增量

工具链：`ocamlc/ocamlopt 5.5.2`、`camlp5r 8.05.04 (ocaml 5.5.2)`、`camlp-streams 5.0.1_9`、`ocaml-num 1.6_4`。

- 官方 chooser 对 Camlp5 8.05 指定的 `pa_j_8.04.00.ml`，及 `instrument/pa_j_replacement.patch`。
- 旧 `or`/`&` 在原 precedence 层分别生成 `if e1 then true else e2`、`if e1 then e2 else false`；预处理探针和 `parser.cmx` 均 RC=0。
- `Pervasives` 兼容、两处 `Array.create -> Array.make`、插桩 `function_info` 声明顺序、单根 guard、完整树插桩与独立验收器。
- `construct_certificate` 导出根、glue open/close、父子路径/轴/点/盒及真实终端 f/df/ddf/error/upper/lower。

文本 `or/& -> ||/&&` 的 43 文件迁移已完整回滚：它改变 precedence、误用 `Parser.(||)` 并破坏短路。`out/ocaml5_operator_migration.json` 保留负结果；临时 preterm 调试已移除。`instrument/` 保存最终源码和独立 patch。

## 3. 三条真实终端的最终诊断

选择均来自 `tree_validation`，不是 prep 根或替代盒：

| path / 类别 | 双求值与 enclosure | Rule P loBound / 结果 | base C loBound / 结果 | 朴素 IA lo,hi / 结果 |
|---|---|---|---|---|
| `LLLRRLLLR` 最薄余量 | PASS | -0.47358856685033446 / **NEG** | -1.1317220952764722 / **NEG** | [-1.796804849664552, 2.1517277851864542] / **NEG** |
| `RRRRRRR` 最大盒半径 | PASS | -1.8349250187340294 / **NEG** | -3.9222203635417245 / **NEG** | [-1.6753850942559643, 2.8271479613278268] / **NEG** |
| `RRLRRRL` 复杂主支最大 error | PASS | -1.691689939572558 / **NEG** | -3.5953821690841083 / **NEG** | [-2.13078439331309, 3.2436003270307867] / **NEG** |

三条路径均为 function_index 0（复杂主析取）。每条在 center/all-lo/all-hi 三点均完成 RPN 与直接 Lean 定义的二阶 AD 对照，合计 **9 个点集**：

- RPN 与直接定义的值/梯度/Hessian 最大差约 `6.75e-80`、`8.04e-81`、`1.28e-81`。
- 比较使用 HOL `f = -(Lean 正余量)` 与 `y=sqrt(x)` 的复合 x 偏导/Hessian，未直接比较 y 偏导。
- 两个求值器的 f/df/ddf 点值均落在 HOL enclosure 内；HOL `second_error/upper/lower` 精确复算通过，中心值位于上下界内。
- **未发现表示/实现错误。** 当前证据指向现有一阶 Rule P/base C/朴素 IA 证力不足，而不是 RPN 与 Lean 定义不一致。
- 需要新的证明路线或额外二阶证力；具体局部路线 **UNRESOLVED**。未实现、未授权修改 certtm 或全局引擎。

`out/terminal_diagnostics.json` 保存所有点值、盒、参数、loBound、CPU 秒与限制；`out/TERMINAL_DIAGNOSTICS.tsv` 为摘要。诊断总 wall **80.26 s**。早期驱动错误（零证书计数、base C 解包、负指数 float）均保留日志并修正，最终结果是上述实际整数镜像求值，不是 `FILL_NONE`。

## 4. 数量、成本与禁止外推

| 项目 | 数量/状态 |
|---|---|
| 真实树终端 | 248 |
| 已做双求值 + unchanged-checker 的真实终端 | **3** |
| 未做该诊断的真实终端 | **245** |
| 双求值/enclosure PASS | **3/3** |
| unchanged Rule P PASS | **0/3** |
| unchanged base C PASS | **0/3** |
| 朴素 IA PASS | **0/3** |
| 外部兼容、可做 Lean 的终端 | **0** |
| Lean 新声明/olean/公理面 | 0 / N/A / 无新增 |

不对 245 个未测终端做通过率推断。普通 glue、树恢复、bank 接线、Lean 消费与全债成本分别未决；不以三叶或单叶秒数外推全债 GO。

## 5. 重放与边界

- `RUNPLAN.md`、`REPLAY.sh`、`Evidence.md`、`out/environment_audit.json` 已更新为最终结果。
- 仅离线验收已有树：`python3 -I scripts/validate_tree.py`；不启动 HOL。
- 三终端诊断：`python3 -I scripts/diagnose_terminals.py`；不启动 Lean。
- `SHA256SUMS` 覆盖全部交付文件并逐条校验通过。

主仓 tracked、`.lake`、`reference/` 零改动；未跑八根/全树/农场，不动其它车道或恢复链，不改 certtm，不新增 axiom/sorry/admit/native_decide，不预支顶层 −1。
