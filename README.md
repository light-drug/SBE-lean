# MathTest

## Common commands

Run these commands from the project root, where `lakefile.toml` is located.

| Command | Description |
| --- | --- |
| `lake update` | Update project dependencies and the lockfile `lake-manifest.json`. |
| `lake exe cache get` | Download precompiled files for Mathlib and its supported dependencies. |
| `lake build` | Build the default targets specified in `lakefile.toml`. |
| `lake build SBE` | Build all modules in the `SBE` library. |
| `lake env lean SBE/SBE_58.lean` | Check `SBE/SBE_58.lean` in the project's Lean environment. |
