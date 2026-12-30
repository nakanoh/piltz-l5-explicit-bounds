# Public duplication check

We screened for a pointwise error bound on the **fourfold** divisor summatory function with the contour main term of the pinned Piltz file. The search covers the L5 power envelopes with multipliers 1200, 22000 and 100000, their restriction to an initial interval, and the weighted fourth-moment estimates. A matching topic, function name, or component lemma is insufficient to identify a duplicate theorem.

## GitHub

The upstream repository is google-deepmind/formal-conjectures. We enumerated pull requests with the GitHub search_prs connector, using state all, creation time ascending, 100 per page. The inclusive lower endpoint of each next page is the preceding page's last creation time. The upper endpoint was fixed by a newest-first search. The retained columns in github.jsonl are number, creation time, state, update time and matched title/body substrings. The search pattern is in pattern.txt. We counted each pull request once. GitHub's closed state includes merged pull requests. The separate REST calls gh00 through gh03 count all, open, closed unmerged and merged, respectively. The searches span a time interval and do not form an atomic snapshot. The IDs matched the earlier input scan. The one change of state was #11595 on Erdos problem 52, merged at 2026-12-30T11:11:05Z according to the GitHub pull request metadata.

We also searched titles, bodies and comments through the public REST API. The bare Piltz query has a genuine hit. The more specific Piltz and explicit query has zero hits. Positive controls in patches.json give file and theorem names projected from the patches for #11114 (the conjecture, base cases and examples) and #6022, #8354 and #9077 (the twofold divisor problem). Candidate exclusions are documented in review.json.

The separate public nakanoh/piltz-l4-explicit-bounds repository is related prior work. At commit d5f42718f4c1e0541bfee315ae755aa37e820708, Solution.lean blob 813995ff3f84eac05fb8ba299d80678a2be31172, initialError below 3000 assumes Coeffs. The global theoremI assumes Coeffs, ZetaFourth, LargeInput and HyperbolaInputs and includes the earlier multiplier 106000 at exponent 3/5. Its uniform theoremIIInitial starts at order five. The present search does not claim priority over related methods or shared definitions.

## Palomar

We checked the current public results API against the hash-pinned input archive. The live unfiltered first page had the same bytes, revision, release and totals. We reused the complete listing from that exact release. We verified the chain of 188 pages, the hashes of their saved copies and the four version-specific supplements, which include both abbreviated entries. We compared all 4,677 latest registered records by title, abstract, theorem names and source repository. The Unicode normalization and search expression appear in palomar.py. The retained columns in palomar.jsonl are page, ID, version and matched substrings. The CLI output includes candidate titles and the release hash. The current API checks also include direct searches by term and by source repository. Only the public data endpoint was queried.

## Reproduction and limits

Run `python3 -B verify.py` here to check the projections, candidate coverage, raw empty responses and counts. To independently regenerate the Palomar projection, run `python3 -B palomar.py FC-scout-l5-piltz-20261230.zip` with the original archive path as the argument. To repeat the public REST queries, run `python3 -B refresh.py later` with curl installed and a fresh output directory name. Results may change. Run Python with assertions enabled.

The files under live named ghNN.json and palNN.json are unmodified response bodies for zero-result searches. For responses with results, live/receipts.jsonl contains request URLs, HTTP dates, status, byte lengths, response hashes and selected metadata. Nonempty responses are projected to exclude unneeded personal data. The checks count hits and verify review coverage. Judgments of mathematical equivalence remain human-readable comparisons. Full-text comparison of all proof files, private submissions, search-index lag and priority are UNVERIFIED.
