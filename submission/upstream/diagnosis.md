# GitHub submission failure, 3 December 2026

No PR has been created. The verified Lean files and published English PDF have not changed.

## Observed cause

GitHub returns an internal server error while comparing changes in the `lefttosolve2/open-math-agents` repository and its fork network. The empty HTTP 500 response causes `gh` to print `unexpected end of JSON input`; this is not a Lean parsing error. PR creation returns HTTP 502 or an internal GraphQL error. The public GitHub comparison page also returns HTTP 500.

A control compares a single existing upstream commit, entirely independently of our branch:

`GET /repos/lefttosolve2/open-math-agents/compare/0c0cdaed4210f53f40ef0258658e0fcddf9cb9f3...4cab853a70a0b207c90c389c98fdda8a8b2a327b`

It returned HTTP 500, Content-Length 0, request ID `E165:3F450F:28E279:3EBE7A:6B10E920`. Comparisons in our small mathematics repository succeed. Authentication works and the core quota remained above 4,900/5,000. Thus the observed failure is not specific to the submitted proof bytes or the local checkout.

The exact-parent-to-submission comparison also fails through official GitHub endpoints in Australia East, the US (`iad`), Singapore (`southeastasia`), and Brazil (`brazilsouth`). See the saved response headers in `one-commit-control.json` and `region-controls.json`. Alternate endpoints were used only for public read requests, with normal TLS verification; no credentials were sent to third-party hosts.

## Repairs and retry

Recreated the submission with an ordinary Git commit in a fresh non-shallow checkout, preserving both verified file hashes. The branch is `Alphabeta-Math:mo-469530-clean-20261203`, head `12aceecbe6205d2146e9238c1d4e6ca02e2b7a90`. A canonical fork-tracking `gh pr create` attempt still returned HTTP 502. Post-error PR lookups found no PR. Earlier REST, GraphQL, HTTP/1.1, and web routes also failed.

Updated `submit_pr.py` to target this branch, check all superseded heads for duplicates, and retain HTTP status/request IDs instead of reporting only a JSON parsing error. The timer remains disabled and inactive; no new automatic retries were enabled.

These observations isolate a GitHub-side repository comparison failure. They do not identify GitHub's private internal defect or establish that every PR creation failure has exactly the same internal cause. There is no supported local repair demonstrated by these tests; GitHub or the upstream administrators may need to investigate the recorded request IDs. No separate support message or issue was posted.
