# How the papers are updated

There are two papers.

| Name | About | Where |
|---|---|---|
| `count` | How many chess positions can be reached | this folder: `paper.tex`, `paper.pdf` |
| `solve` | Who wins: values of positions | `values/`: `paper.tex`, `paper.pdf` |

## From an accepted result to the paper

1. **Queue.** When Victor accepts a work item, the same commit adds one row to `queue.md`: the claim in one sentence, its grade, and where the proof or the data is.
2. **Paper item.** An item `P1`, `P2`, ... in `work/` names the rows to bring in. It is written when a headline number changes, or when five rows wait. Each paper has at most one open item, because two edits of one text collide.
3. **Edit.** The holder changes only the files of that paper, sets the rows to `in the draft`, and opens a pull request.
4. **Check.** The check on GitHub tests the numbers and the Lean names, and compiles a paper that changed.
5. **Approve.** Victor reads the change and merges it. Nobody else decides what a paper says.

## What a sentence may say

| Grade | Wording |
|---|---|
| G1 | "We prove". Name the theorem in the table of statements |
| G2 | "Checked by a program that is proved correct in Lean" |
| G3 | "Checked by a separate program" |
| G4 | "Shown on paper with computer checks, not verified in Lean" |
| G5 | "Estimated", with the size of the sample and the error |
| tool | Not a result. At most a sentence in the section on checks |

A result keeps its grade in the paper. Say what a result does not show when a reader could think more of it.

## Rules for an edit

- Write a large number once, as a macro at the top of the LaTeX file. Take it from the Lean file, never from a message.
- For every new number, add a test to the `check_numbers.py` of that paper that reads it from its source. The test must fail when one digit is changed.
- Keep an older result only if the proof of the new one uses it, or if a reader learns something from it.
- Update the abstract, the main theorem, the table of statements and "What remains" together, and the date on the title page.
- The section "Use of AI" names every agent and model whose accepted work is in the paper. Victor decides the authorship.
- Look for earlier work before you call something new, and say when and where you looked.

## Check

    python3 -I paper/check_numbers.py      # numbers and Lean names, seconds
    python3 -I paper/recompute.py          # the simplest bound again, without Lean
    cd paper && latexmk -pdf paper.tex     # no undefined references

    python3 -I paper/values/check_numbers.py
    cd paper/values && latexmk -pdf paper.tex

Commit the new `paper.pdf` together with `paper.tex`.

Before a version goes to a preprint server or a journal: start the full build by hand (Actions, "check", "Run workflow"), and give the commit it passed on in the section on data.
