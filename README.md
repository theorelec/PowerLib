# PowerLib

PowerLib is a Lean 4 library of theorems for power systems and power electronics. Every admitted result is a kernel-checked Lean theorem.

PowerLib was first developed in a personal repository and synchronized here; it is now developed in this repository, in the open, for the community.

## Goals

- **Automated theorem proving (ATP):** prove given propositions, synthesizing certificates where possible.
- **Automated theorem discovery (ATD):** generate conjectures, prove or refute them, and admit the verified results.

PowerLib builds directly on [Mathlib](https://github.com/leanprover-community/mathlib4) and [ControlLib](https://github.com/AnandGokhale/ControlLib) (formerly LeanForControl) and reuses their results.

## Layout

| Path | Contents |
|---|---|
| `PowerLib/` | the library (namespace `PowerLib`, umbrella module `PowerLib.lean`) |
| `PowerLib/Upstream/` | import interfaces to Mathlib and ControlLib |
| `PowerLibTest/` | verification tests |
| `PowerLibExample/` | usage examples |
| `integrations/` | integration profiles |
| [Rules.md](Rules.md) | formalization, classification, provenance and admission rules |

## Building

From the repository root:

```sh
lake exe cache get
lake build admission
(cd integrations/leanforcontrol && lake build admission)
```

`lake build admission` builds `PowerLib`, `PowerLibTest` and `PowerLibExample` and runs the whole-package admission audit; it is the required check. Plain `lake build` compiles only `PowerLib`, without the audit.

## Dependencies

| Dependency | Current pin |
|---|---|
| Lean | v4.34.1 (`lean-toolchain`) |
| Mathlib | v4.34.1, commit `d13f23b` |
| ControlLib | fork [theorelec/ControlLib](https://github.com/theorelec/ControlLib), branch `powerlib-v4.34.1`, commit `5d24bf0` |

All pins are temporary: PowerLib moves to newer releases of Lean, Mathlib and ControlLib as they appear. Upgrades are manual and follow ControlLib: Lean and Mathlib move to the versions the chosen ControlLib revision uses, the root package and `integrations/leanforcontrol` keep identical pins, and upstream changes are absorbed in `PowerLib/Upstream/`, never by editing upstream sources (Rules §16). Each pin is an exact revision; `lakefile.lean` requires Mathlib and ControlLib at full commit hashes, and `lake-manifest.json` records every resolved package.

ControlLib is required under its former name `LeanForControl`. The fork adds one commit on top of upstream `7507ed0` that makes it build with Lean and Mathlib v4.34.1 (proof-local changes, no statement changes); it is replaced by an upstream revision once one builds unchanged with the pinned versions.

## Contributing

Issues and pull requests are welcome. Read [Rules.md](Rules.md) first; a change is merged only after `lake build admission` passes in the root package and in the integration profile.

## License

PowerLib is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for attribution and prior licensing information. Third-party material retains its own licensing terms.
