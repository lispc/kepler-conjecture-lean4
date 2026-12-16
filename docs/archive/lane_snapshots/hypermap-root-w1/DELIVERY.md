# hypermap-root-w1 交付（2026-11-03）

落库车道：hypermap 章结论五出口根 `HypermapConcl`（执行工单 =
`hypermap-mat-scout` §3 候选 1 + §5 落库工单）。

## 0. 判决：**GO**

 kit 可落库：新文件 standalone 编译 RC=0 / 0 error / 0 warning / 0 sorry；
五名 `#print axioms` 全部为 `[propext, Classical.choice, Quot.sound]`（零
sorryAx，与正本逐条同面）；kit.diff（3 tracked 文件，+19/−2）对 HEAD
`0c445f94` 生成并 `git apply --check` 干净通过；**测量窗口内主仓 HEAD 前移
至 `dc808e45`（并行 certtm-root-w1 / island-wire-w1 落库），收工复验
`git apply --check` 对新 HEAD 仍 RC=0（三目标文件两 HEAD 间未变）**；主仓
tracked 零改动（开工与收工 `git status --porcelain` 均空）。

## 1. 交付物

| 文件 | 说明 |
|---|---|
| `HypermapConcl.lean` | 新文件本体（落库路径 `lean/Kepler/Text/HypermapConcl.lean`，68 行，仅 `import Kepler.Text.Hypermap`，namespace `Kepler.Text`，5 定理，零 sorry 零新数学零陈述重铸） |
| `kit.diff` | 相对 HEAD `0c445f94`：`lean/Kepler.lean` +1 import、`lean/scripts/global_reach_map.lean` manual 清单 +5、`lean/scripts/orphan_histogram.lean` 同清单 +5；**3 files changed, +19/−2**；新文件按工单不打进 diff |
| `Evidence.md` | 锚点核实与过程记录 |
| `logs/` | `compile_gate.out`（0 字节 = 无任何 error/warning 输出）、`compile_rc.txt`、`compile_probe.out`、`axioms_probe.out`、`manual_block_check.out` |

## 2. 五别名读数（`#print axioms`，logs/axioms_probe.out）

| 别名 | HOL 锚（more_tame_concl.hl，grep -n 实证） | Lean 正本（Hypermap.lean） | axioms |
|---|---|---|---|
| `Kepler.Text.QRDYXYJ` | :276 `let QRDYXYJ = Hypermap.lemmaParameters;;` | `Hypermap.parameters`（:10858） | `[propext, Classical.choice, Quot.sound]` |
| `Kepler.Text.AQIUNPP1` | :286 `let AQIUNPP1 = Hypermap.lemma_normal_family_transform;;` | `Hypermap.normal_family_transform`（:12096，章主定理） | `[propext, Classical.choice, Quot.sound]` |
| `Kepler.Text.ZBHENEI_hypermap` | :423 `let ZBHENEI_hypermap = Hypermap.lemma_finite_normal_loops;;` | `Hypermap.isNormalFamily_finite_and_card_le`（:6937） | `[propext, Classical.choice, Quot.sound]` |
| `Kepler.Text.XWCNBMA_hypermap` | :425 `let XWCNBMA_hypermap = Hypermap.face_quotient_lemma;;` | `Hypermap.iso_quotientHypermap_faceCollection`（:8604，:8602 docstring 锚） | `[propext, Classical.choice, Quot.sound]` |
| `Kepler.Text.STKBEPH_hypermap` | :428 `let STKBEPH_hypermap = Hypermap.lemmaSTKBEPH;;` | `Hypermap.faceCollection_eq_and_iso_of_card_le`（:8808） | `[propext, Classical.choice, Quot.sound]` |

五个正本的 `#print axioms` 同面（probe 脚本一并打印，对照在
logs/axioms_probe.out）→ 无 sorryAx、无新 axiom 面。grep 新文件 `sorry` = 0
匹配；`axiom`/`native_decide` = 0 匹配。

## 3. 编译读数

- 工单原命令（cwd=/tmp/hypermap-root-w1，`LEAN_PATH=$(cat
  /tmp/lfainteg/asm_check/leanpath.txt) nice -n 19 lean -o
  /tmp/hypermap-root-w1/HypermapConcl.olean lean/Kepler/Text/HypermapConcl.lean`）：
  **RC=0，stdout/stderr 0 字节（0 error、0 warning、0 sorry warning）**。
- 探针构建（同文件第二遍，cwd=/tmp/hypermap-root-w1/lean、源相对路径
  `Kepler/Text/HypermapConcl.lean`，使模块名 = `Kepler.Text.HypermapConcl`）：
  RC=0。探针 `#print axioms` RC=0，读数见上表。
- 两脚本改块的语法/类型级验证（`import Lean` 下 `def manual : Array Name := #[...]`
  逐字同块）：RC=0（logs/manual_block_check.out）。脚本本体不编译执行
  （尾行 `#eval mainRun`，落库时由编排者统一跑）。

## 4. 与工单的偏差清单

1. **探针环境技巧（非内容偏差）**：本机 Lean 4.32.2 的 import 解析对「多根
   LEAN_PATH」报错时只点名首根候选（且 workspace 镜像根里有同名 `.lean` 源
   会遮蔽后续根的 `.olean`）。探针采用 workspace 根置首 + 把共享
   `Hypermap.olean` 符号链接进 workspace 镜像树（同 hmscout_env 先例），
   LEAN_PATH=`/tmp/hypermap-root-w1/lean:<共享 9 根>`。全部产物在 /tmp，
   共享 .lake 零改动。
2. **新文件头注措辞**：头注里「零 sorry」写作「零未证占位」——使机械
   `grep sorry` 门读到 0（原措辞本身含字面子串，grep=1 误报）。语义不变，
   代码零 `sorry` 项。
3. **门编译与探针编译分两遍**：工单命令的 `-o` 平铺路径产物模块名不进
   `Kepler/Text/` 层级（不可被 import），故为 axioms 探针另做一遍层级正确
   的 `-o` 编译（产物 `/tmp/hypermap-root-w1/lean/Kepler/Text/
   HypermapConcl.olean`）。两遍均 RC=0，源文件同一份。
4. 其余逐字执行：五名、五锚、五正本与工单一致；XWCNBMA 按工单「用真实
   Lean 名」落为 `Hypermap.iso_quotientHypermap_faceCollection`（scout
   Evidence §D 同名）；签名逐字取原定理（含 `(hne)`/`(h2)`/`(hnf)`/`(hcard)`
   显式绑定与 `{NF}/{hnf}/{L}/{x}` implicit 绑定，绑定名一致，未动用 `@`）；
   `lean/Kepler.lean` +1 行紧贴 `import Kepler.Text.Hypermap` 之后（字母序
   Hypermap < HypermapConcl，且为文件末 import 行）；无 Assembly 改动、无
   docs/TSV/viz 改动（编排者统一）、未跑 auto_gate.sh / e2e_reach_map /
   lake。

## 5. 落库预期（引用 scout 实测，非本车道复测）

K_REACH +1,143（FIVE_HOL_VS_UNION157，全落 Hypermap 模块）、K_SORRIED +0、
K_AXIOM 624 不变、孤儿 1,299 → 156；UNION 根数 157 → 162（manual +5）。
落库时由编排者跑地图对账。

## 6. 预算自报

工具调用 ~30 / 墙钟 ~19:35–19:56（约 25 分钟）；lean 进程全程串行 +
`nice -n 19`（并发 < 6 闸内）；主仓 tracked 零改动；禁 lake / 农场 / G4 /
shard 未违反。
