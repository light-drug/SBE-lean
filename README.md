# MathTest

## 常用命令的区别

在项目根目录（`lakefile.toml` 所在目录）下执行以下命令。

| 命令 | 作用 |
| --- | --- |
| `lake update` | 更新项目依赖及版本锁定文件 `lake-manifest.json` |
| `lake exe cache get` | 下载 Mathlib 等包预编译缓存 |
| `lake build` | 编译 `lakefile.toml` 中指定的默认目标 |
| `lake build SBE` | 编译 `SBE` 库中的所有模块 |
| `lake env lean SBE/SBE_58.lean` | 在项目环境中单独检查 `SBE/SBE_58.lean` |

