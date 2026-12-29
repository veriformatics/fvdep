# Research for the statement form + the steps viewer

Two Gemini Deep Research reports (12-29), read whole; below = what bears on ITERATE. `source` = the quote read in the primary text by MAIN; `abstract` = in the publisher's abstract; `report` = the report's word alone, a lead.

## Statement form

- No controlled study compares statement forms (relation, inverse law, property list, reference program, table, prose + formula) on programmers new to a proof language; none shows that prose beside Lean, line by line, reads better than Lean alone (report: searched, none found) → the form = a judgment; the evidence that counts = people reading ours.
- A relation fails silently when it leaves out a clause. IronSpec, OSDI 2024 (source): a `Sort` specification "is incorrect, as it neglects to mention any relationship between the input and output sequences"; the tool "has led to the discovery of ten specification bugs across all six real-world verified systems". Ours: one theorem per operation = exactly one result is correct → a missing clause that would allow a second result cannot pass; a clause that states the wrong thing still can (fidelity to the standard = people + test vectors).
- A codec's statement must be two-sided. EverParse, USENIX Security 2019 (source): "a correct parser may accept inputs outside the range of the serializer, or multiple serializations of the same message". Ours: `decode text = some bytes ↔ IsBase64 text bytes` = both sides.
- A reference program as the statement mixes what with how (report, opinion) = the reason step 1 stands beside the statement.
- Proposed by the report, absent from the prototype: a small table of boundary examples beside the statement (accepted + refused inputs); mutation of the statement (each clause weakened → a proof must fail).

## Viewer

- Animation against static views, for trends in data, not code. Robertson et al., IEEE TVCG 2008, doi 10.1109/TVCG.2008.125 (abstract): "Animation is the least effective form for analysis; both static depictions of trends are significantly faster than animation, and the small multiples display is more accurate." → supports `wall` (all programs side by side); `morph`'s motion = a short transition the reader starts, never the sole way to compare.
- No controlled study of side-by-side against unified diffs for people (report: none found).
- Text about a change = beside the changed lines (split-attention effect; report).
- Lines of code = an honest size label, not a measure of difficulty. Cognitive Complexity, arXiv 2007.12520 (source): it "positively correlates with comprehension time and subjective ratings of understandability", "mixed results for the correlation with the correctness of comprehension tasks". A count of ideas per step = the author's label.
- Speed chart: one machine, spread shown, a log axis labeled + the numbers written out (report, opinion).
- The report's ranking for this viewer: side-by-side diff, step bar, speed against size with a path, small multiples, timeline, staircase, layered map, automatic morph last.
