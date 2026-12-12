# Updating the proof index

Run these commands from a full checkout of `main` with Python 3.10 or later. The generator uses only the standard library.

```sh
python3 scripts/readme.py --scan
python3 scripts/readme.py --scan --check
git diff -- README.md docs
```

The first command looks for new rational bounds in committed versions of `Submission.lean` for Catalan, matroid prophet, van der Waerden, critical-line zeros, Heilbronn, average sensitivity and 3SUM. It compares fractions exactly, skips ties and stops for review on weaker or unrecognised statements. Review imported numbers against the theorem and check that the model, assumptions and scope still match. The script does not run Lean, commit files or publish anything.

For the other histories, or for results with a new interpretation, edit [results.csv](results.csv) directly. Add the problem slug, Git author date, full commit SHA, exact value, optional note, a short description of what changed, and an optional `external` tag (used only when importing another competitor's Lean submission, which splits the chart into two panels so the external jump is not plotted). Use the first commit establishing each result. Order rows within a problem from earliest to latest. A baseline may be an upstream result formalized here.

- Contingency tables store the prefactor and use the note for the power of d.
- Directed shortest paths store the log power in the edge threshold.
- Sidorenko stores the offset valid at D ≥ 33 for the chart. Record the full threshold in the note and the change in the script’s `SPECIAL` mapping.
- Block sensitivity distinguishes finite seed checks from family theorems in the notes.

Edit [portfolio.md](portfolio.md) for the introduction and single-result packages. Edit [histories.md](histories.md) for the index captions and mathematical context. Paths in both templates are relative to the repository root. Review the text whenever a proof changes. For a new history, add its metric and direction in [the generator](../scripts/readme.py).

Run `python3 scripts/readme.py` to regenerate the README and graphs from the local data alone. Use `python3 scripts/readme.py --check` for a read-only consistency check. Commit the data, templates and generated files together.
