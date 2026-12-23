# 简单多边形测地闭盘的精确穿刺数

本地 Lean 4.38.0-rc1 证明包。入口是 [Exact.lean](Exact.lean) 和 [Statement.lean](Statement.lean)。

- `Piercing.exact_four` 证明 [Target.lean](Target.lean) 中的 `ExactFour`。四点总是足够，任何对所有实例都成立的穿刺点数上界至少是四。
- `Piercing.polygon_four` 展开平面、闭多边形、路径长度下确界、两两相交及穿刺点的条件。任意宇宙层级的指标类型均可，允许无限族、重复盘、半径零和边界点。
- `Piercing.square_witness` 给出一个正方形和十六个半径为正的测地闭盘，任意三个点都会漏掉至少一盘。整数数据在 [Data.lean](Data.lean) 和 [lower16.json](lower16.json)。

## 快速重放

完整版 Piercing-Four-Checked.zip 内有 proof.ndjson。解压后在该目录运行下面三条命令。需要 Python 3.11 或更新版本，以及 Lean 4.38.0-rc1 工具链的两个检查器。检查器直接读取导出声明，无需 mathlib 缓存。Windows 上可用以下路径。

```powershell
$bin = "$HOME/.elan/toolchains/leanprover--lean4---v4.38.0-rc1/bin"
python -X utf8 -B check_names.py proof.ndjson
& "$bin/leanchecker.exe" --from-export proof.ndjson
& "$bin/leanchecker-paranoid.exe" --from-export proof.ndjson
```

三个程序均应返回 0。check_names.py 只检查导出格式中的定理名和公理名。实际证明由两个检查器重放。导出文件的 SHA256 为 `a0781c3ba8ec762a518bfda53357d54541f60424d8af7810e7b0d9998dae16e0`。

## 从源码复编

两个版本都有 295 个 Lean 源文件、逐文件摘要 manifest.json、依赖版本 dependencies.json 和本机复编脚本。脚本适用于本项目的 Windows 环境。需要已经编译的 mathlib 及依赖库，原环境从 `$HOME/.gemini/antigravity/scratch/delaunay-lean/.lake/packages` 各子目录读取 .lake/build/lib/lean。脚本不会下载或安装依赖。换机时需按实际工具链及缓存位置修改 build.py、replay.py、check_export.py 中的路径。导出重放不受这些路径影响。

```powershell
python -X utf8 -B replay.py
```

复编脚本打印新建目录名。把下面的 clean-XXXX 换成对应目录名，可对新生成的文件进行摘要和日志核对，再导出这三条定理的依赖闭包并重放。

```powershell
python -X utf8 -B replay.py --audit clean-XXXX
python -X utf8 -B check_export.py clean-XXXX
```

[audit.txt](audit.txt)、[names10.log](names10.log)、[export10.log](export10.log) 来自此次本地验收。源包中的 replay.py 从解压目录读取 lower16.json。精简版 Piercing-Four-Source.zip 不含 proof.ndjson。

## 证明范围

第二版使用修正后的支撑投影及重建的证书。详细证明以 Lean 为准。两个重放程序来自同一个 Lean 工具链。结果尚未经过独立同行评议。
