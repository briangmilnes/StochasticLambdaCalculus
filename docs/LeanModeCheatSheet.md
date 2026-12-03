# lean4-mode Cheat Sheet

For `lean4-mode` on lsp-mode in Emacs, as installed in `~/.emacs.d/elpa/`.
The bindings were read from `lean4-mode/lean4-settings.el` and
`lean4-mode/lean4-mode.el`, and the symbols from
`lean4-mode/data/abbreviations.json`.

## Evaluating the buffer

Lean has no command that evaluates the buffer. The Lean server rechecks the
whole file every time you open or edit it, from the top down. An orange bar in
the left fringe marks the lines still being checked; when it disappears, the
file is checked. Errors and warnings appear as underlines and in `C-c ! l`.

| # | To | Do |
| - | -- | -- |
| 1 | Check the file | Nothing: open it or edit it |
| 2 | Recheck after a file it imports changed | `C-c C-d` |
| 3 | Check the file from scratch in a compilation buffer | `C-c C-x` (runs `lake env lean FILE`) |
| 4 | Check the whole project | `C-c C-p C-l` (`lake build`) |
| 5 | See an `#eval` or `#check` result | Put point on the command, with `*Lean Goal*` open |

## Stepping through a proof

Open the goal buffer once with `C-c C-i`. From then on, `*Lean Goal*` shows the
proof state **at point** and updates whenever point moves, so stepping is
ordinary cursor motion. lean4-mode has no step commands of its own.

| # | To | Do |
| - | -- | -- |
| 1 | Step forward one tactic | `C-n` (`next-line`) |
| 2 | Step back one tactic | `C-p` (`previous-line`) |
| 3 | See the goal before a tactic | Put point at the start of its line (`C-a`) |
| 4 | See the goal after a tactic | Put point at the end of its line (`C-e`) |
| 5 | Leave the rest of a proof unwritten | Replace it with `sorry`, which closes the goal; Lean reports a warning. Tactics after a `sorry` fail with "no goals" |

## lean4-mode keys

| # | Key | Command | Effect |
| - | --- | ------- | ------ |
| 1 | `C-c C-i` | `lean4-toggle-info` | Show or hide the `*Lean Goal*` buffer: goals and messages at point |
| 2 | `C-c C-d` | `lean4-refresh-file-dependencies` | Restart the file's server process; recompile and reload imports. Use it after an imported file changes |
| 3 | `C-c C-p C-l` | `lean4-lake-build` | `lake build` in a compilation buffer |
| 4 | `C-c C-x`, `C-c C-l` | `lean4-std-exe` | Run `lean` on the current file |
| 5 | `C-c C-k` | `quail-show-key` | Show the keystrokes that type the symbol at point |
| 6 | `TAB` | `lean4-tab-indent` | Indent |

`lean4-settings.el` also defines `C-c C-r` (restart the server) and `S-SPC`
(completion), but `lean4-set-keys` never binds either key. To restart the
server, use `s-l w r` or the menu item Lean 4 → Restart lean process; for
completion, use `C-M-i`.

## lsp-mode keys (prefix `s-l`, the default `lsp-keymap-prefix`)

| # | Key | Command | Effect |
| - | --- | ------- | ------ |
| 1 | `M-.` | `xref-find-definitions` | Go to the definition, including into Mathlib and CSLib |
| 2 | `M-,` | `xref-go-back` | Return from the definition |
| 3 | `M-?` | `xref-find-references` | Find references |
| 4 | `s-l h h` | `lsp-describe-thing-at-point` | Type and docstring at point |
| 5 | `s-l a a` | `lsp-execute-code-action` | Apply a code action, such as the "Try this" suggestion from `exact?` or `apply?` |
| 6 | `s-l r r` | `lsp-rename` | Rename a symbol |
| 7 | `s-l w r` | `lsp-workspace-restart` | Restart the Lean server |
| 8 | `C-M-i` | `completion-at-point` | Complete the identifier at point |

## Errors (flycheck, prefix `C-c !`)

| # | Key | Effect |
| - | --- | ------ |
| 1 | `C-c ! l` | List every error in the buffer |
| 2 | `C-c ! n`, `C-c ! p` | Next or previous error |

## Unicode input: type `\` and then the abbreviation

| # | Type | Get | Type | Get | Type | Get |
| - | ---- | --- | ---- | --- | ---- | --- |
| 1 | `\to`, `\r`, `\->` | → | `\l` | ← | `\iff` | ↔ |
| 2 | `\fun`, `\lam` | λ | `\forall`, `\all` | ∀ | `\ex` | ∃ |
| 3 | `\and` | ∧ | `\or` | ∨ | `\not` | ¬ |
| 4 | `\le` | ≤ | `\ge` | ≥ | `\ne` | ≠ |
| 5 | `\in` | ∈ | `\notin` | ∉ | `\sub` | ⊆ |
| 6 | `\cap` | ∩ | `\cup` | ∪ | `\empty` | ∅ |
| 7 | `\N` | ℕ | `\Z` | ℤ | `\R` | ℝ |
| 8 | `\a` | α | `\b` | β | `\G` | Γ |
| 9 | `\x` | × | `\o`, `\circ` | ∘ | `\.` | · |
| 10 | `\|-` | ⊢ | `\top` | ⊤ | `\bot` | ⊥ |
| 11 | `\<`, `\>` | ⟨ ⟩ | `\[[`, `\]]` | ⟦ ⟧ | `\{{`, `\}}` | ⦃ ⦄ |
| 12 | `\_1` | ₁ | `\^1` | ¹ | `\-1` | ⁻¹ |
| 13 | `\mapsto` | ↦ | `\t` | ▸ | `\==` | ≡ |

`\<>` is not an abbreviation; type `\<` and `\>` separately. `C-c C-k` on a
symbol shows its abbreviation.

## Lean commands to type in a file

| # | Command | Effect, shown in `*Lean Goal*` |
| - | ------- | ------------------------------ |
| 1 | `#check e` | The type of `e` |
| 2 | `#print n` | The definition of `n` |
| 3 | `#eval e` | Evaluate `e` |
| 4 | `#print axioms n` | The axioms the proof of `n` depends on |
| 5 | `sorry` | Close a goal without proof; Lean reports a warning |
| 6 | `exact?`, `apply?` | Search for a lemma that closes the goal; apply the result with `s-l a a` |
