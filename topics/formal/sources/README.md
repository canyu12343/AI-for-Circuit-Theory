# 历史源代码的版本和取用方法

[位宽基线](ReviewFinal.zip) 保存 2,838 个 Lean 模块和原始清单，入口是 `ReviewFinal`。[研究增补](Research-Extensions.zip) 增加 4,661 个模块以及跨包的 `index.json`。索引另外引用 13 个源码包，按内容哈希选出 18,442 个模块。两个数字有交集，不要相加计算工作量。位成本的 [BitReviewAll](../bitcost/BitReviewAll.lean) 及其 189 个依赖另行逐文件保存。

## 取用

需要完整仓库。下面的检查只使用 Python 3.10 以上标准库。第一条命令列出 64 个未被其他模块导入的入口，其他被导入的模块也可单独选取。

~~~sh
python -B -X utf8 tools/history.py --list
python -B -X utf8 tools/history.py --all
python -B -X utf8 tools/history.py --baseline --all
python -B -X utf8 tools/history.py MgAll --out .local/MgAll
python -B -X utf8 tools/history.py --baseline ReviewFinal --out .local/baseline
~~~

指定的输出目录必须尚不存在。工具只提取所选模块和递归依赖，逐项校验压缩包和文件摘要、输入名称、导入关系及禁用关键字。默认只读。版本不同的同名模块分目录保存。若需要复核某个依赖较小的入口，可继续运行

~~~sh
python -B -X utf8 tools/history.py QfReview --out .local/history-QfReview
python -B -X utf8 tools/replay.py QfReview --src .local/history-QfReview
~~~

最后一行会用到 Lean 4.36.0。体量大的入口建议先用 `--index-only` 估计规模。当前研究的 [QfDichotomy](../../stability/lean/QfDichotomy.lean)、[QfGlobal](../../stability/lean/QfGlobal.lean) 和 [FsTwo](../../stability/lean/FsTwo.lean) 应直接用新版公开目录复算。

## 如何判读

- 基线 2,838 项的文件摘要逐项匹配原始清单。历史 `ReviewFinal` 包含形式化的定理和有限表。它不替代生成表格的外部计算，也不自动推出其他手稿的结论。
- 18,442 个模块按历史构建记录筛选。每个模块都属于至少一张记录成功且全部源码哈希相符的依赖表。该集合不收录未能匹配这类记录的临时试验。
- 本轮对两个索引做全量读取，验证导入关系、源文件摘要与禁用关键字。还实取了 `MgAll` 的 2,107 项依赖闭包和 `ReviewFinal` 的 2,838 项依赖闭包。以上是源码审计。历史成功记录包含不同的构建与复查方式，不能统一写作本轮所有入口均通过 `leanchecker --fresh`。
- 大型工程的数学判断应先确定具体入口、条件和外部数据。源码归档中的基准测试、辅助计数和演示入口不等同于论文主定理。

[返回形式化索引](../README.md)
