# 用纯数学破解《电梯生存须知》｜按下哪一层，才能活着回到地面？

[中文论文 PDF](output/pdf/Elevator-Rules.pdf) · [English paper PDF](output/pdf/Elevator-Rules-EN.pdf) · [LaTeX 源码](paper/) · [生路证明](Escape.lean)

**能按负六楼时，选负六楼。** 别回应镜里的模仿者，用回忆分散注意力，等电梯下降后再升回地面。这是我们用 Lean 4 验证的第一条生路。它有两个前提，电梯确实会完成这趟往返，你也能坚持到它升回地面。

## 没有负六楼怎么办？

故事还给负一楼留下了一条有条件的退路。对面电梯门关闭、显示正快速接近、楼梯间没有阻断信号时，才考虑从右侧楼梯间离开。这条路依赖信号真实，而且楼梯必须确实通往住所。负二楼即使能挤出去，也只回到了另一个临界区。

[撤离证明](Escape.lean)把回到地面或住所作为脱险终点。如果其他楼层的有利条件可能同时落空，只有负六楼可选、且往返时间上限不超过乘客耐力时，才有统一保证。故事里记载的最长一次行程，不能保证下一次不会更久。

## 同时亮起的按钮能否全都服从？

[《电梯生存须知》](https://rule-wiki.wikidot.com/elevator-survival-guide)分别要求乘客在负六、负五、负三、负二、负一楼可用时选择对应楼层。负四楼要求重新检查。假定首次只能选择一层，任何同时亮起两个肯定选项的面板都有冲突。

**64 种数字面板中，52 种无法同时满足全部按键指令。** 其余 12 种有 10 种只触发一个候选，2 种没有肯定候选。组合数不等于实际遇到这些面板的概率。

## 负六楼可能输，为什么还选它？

把肯定指令放宽为候选方案，暂用故事给出的平均生还率作为名义评分。假定每个楼层的评分都可独立上下浮动至多 `d` 个百分点。选择时只知道区间，事后才知道各层的实际分值。**遗憾**指事后最高分与所选楼层的分差。

| 候选为负六楼和负三楼 | 选负六楼的最大遗憾 | 选负三楼的最大遗憾 |
| --- | ---: | ---: |
| 允许误差 2 个百分点 | 0 | 9 |
| 允许误差 3 个百分点 | 1 | 11 |
| 允许误差 8 个百分点 | 11 | 21 |

当 `d = 3`，负六楼可低至 87，负三楼可高至 88。负六楼有可能输一分，却仍能把最坏遗憾压到最小。这个最优性结论已对任意非空候选列表和共同整数半径证明。

[Model.lean](Model.lean) 中的 `Elevator.census` 核验冲突计数，`regret_exact` 给出精确公式，`optimal` 证明实际选择算法最优，`threshold` 证明当两层均可选时，零遗憾恰要求 `d ≤ 2`。

本文研究虚构场景中的首次按键。故事没有给出统一的统计口径、样本及误差范围。数字和误差模型不构成真实电梯的安全建议。

底本为 X 岛 hCpCIiC，No.68252977，档案馆第 3 版。本文与规则释义按 [CC BY-SA 3.0](https://creativecommons.org/licenses/by-sa/3.0/) 分享。

## 复现 Lean 4 证明

安装 Lean 和 Lake 后，在项目根目录执行以下命令。仓库锁定 Lean 4.36.0，只需标准库。

```sh
lake build
lake exe audit
lake env lean Check.lean
```

[Model.lean](Model.lean) 定义和验证规则，[Escape.lean](Escape.lean) 检验生路与失败情形。构建时会核验两个文件。演示程序输出部分算例，最后一条命令列出 17 个定理的公理依赖。

### 用 LaTeX 编译中英文论文

在根目录用 [Tectonic](https://tectonic-typesetting.github.io/) 编译。首次运行会下载所需的宏包和 Fandol 中文字体。两篇论文分别从 [中文正文](paper/body.tex) 和 [英文正文](paper/english.tex) 读取内容。

```sh
tectonic --outdir output/pdf paper/Elevator-Rules.tex
tectonic --outdir output/pdf paper/Elevator-Rules-EN.tex
```

## 用纯数学破解规则怪谈

| 项目 | 要找的生路 |
| --- | --- |
| [动物园规则怪谈](https://github.com/fengzian0116/zoo-rules-lean) | 怎样才能活着出园？ |
| [妈妈留的纸条](https://github.com/fengzian0116/mothers-note-lean) | 怎样独自在家活过三十天？ |
| [大洛山登山健身步道](https://github.com/fengzian0116/luo-mountain-lean) | 第 61 分钟，该不该越过黄线？ |
| [流光玻璃厂规则怪谈](https://github.com/fengzian0116/glass-factory-lean) | 怎样在五分钟内逃出车间？ |
| [电梯生存须知](https://github.com/fengzian0116/elevator-rules-lean) | 按下哪一层，才能活着回到地面？ |
| [雪山小屋](https://github.com/fengzian0116/snow-cabin-lean) | 守在炉火旁，能活到救援来吗？ |

选篇参考[规则怪谈档案馆高分页面](https://rule-wiki.wikidot.com/highest-rated-pages)。六篇论文均为独立研究稿，研究与写作由 Codex 辅助。
