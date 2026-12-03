# SLCL: the Stochastic Lambda Calculus in Lean

 This is a project under construction to formalize the Stochastic Lambda Calculus in Lean4
and hopefully to formalize its semantics using Chargeurard's et al.'s Omnisemantics. 

## Layout

| # | Path | Contents |
| - | ---- | -------- |
| 1 | `SLCL/`, `SLCL.lean` | The Lean library short for Stochastic Lambda Calculus in Lean |
| 2 | `papers/` | The research papers the work draws on |
| 3 | `formalmetacoq/` | Arthur Charguéraud's Coq developments, including the omnisemantics in Rocq. |
| 4 | `docs/` | Documentation |

## Build

```
lake exe cache get
lake build
```

The project depends on [CSLib](https://github.com/leanprover/cslib), pinned in
`lakefile.toml`, and through it on Mathlib. The toolchain is in
`lean-toolchain`.

## Packages

| # | Package | Path | Comment | 
| - | ------- | ---------------------- | ------------|
| 1 | Mathlib | .lake/packages/        | |
| 2 | CSLib   | .lake/packages/cslib/  | CSLib has a locally nameless representation that might be useful for this work. |
