# Machine library

These 34 Lean modules come from Anthropic’s [formalization of the Exponential Time Hypothesis](https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof) at commit `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`. The original copyright notices and the [Apache 2.0 license](LICENSE) are included.

The proof uses the timed programs and their compiler to mathlib’s TM2 model through [Bridge.lean](../Bridge.lean). The ETH conjecture is not a hypothesis of any of the three theorems.

| Upstream directory under `eth/proof/` | Local files |
| --- | --- |
| `machines/` | `ToTuring/`, `StepMachines/` |
| `rates/PaddedDescent/` | `PaddedDescent/Host.lean` |
| `networks/Groundwork/` | `Groundwork/Net/Defs.lean` |
| `statements/` | `NetworkStatements.lean`, `StepMachineStatements.lean`, `ThreeSatStatement.lean` |

Local imports use the prefix `SmaleB.Complexity.Vendor`. The original Lean namespaces are preserved. The port from Lean 4.33.1 to 4.34.1 updates deprecated conditional lemmas and uses explicit rewrites for two list folds in [List1.lean](ToTuring/Lib/List1.lean).
