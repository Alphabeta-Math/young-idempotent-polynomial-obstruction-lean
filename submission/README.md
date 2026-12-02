# LeftToSolve delivery

The complete source question is in `StatementCandidate.lean`; the completed single-file disproof is in `compat4.33/OfficialDisproofCandidate.lean`. The trusted official local checker accepted both files. The disproof uses only `propext`, `Classical.choice`, and `Quot.sound`, and does not use the statement's intentionally unfinished value. Exact hashes, compiler output, and source correspondence are recorded in `compat4.33/VERIFIED.json`, `official-checker/receipts/`, and `notes/`.

The native twenty-endpoint formalization and its full Lake build are complete. The English PDF is published at https://getcurious.cc/downloads/young-idempotent-polynomial-obstruction.pdf.

GitHub returned repeated HTTP 502 errors for PR creation through authenticated CLI GraphQL and REST. The integration could read the repository but lacked permission to create the upstream PR. No PR number is claimed without a successful lookup. `upstream/pr-status.json` is the authoritative delivery status.

The verified two-file branch is `Alphabeta-Math:mo-469530-verified-20261203`. `submit_pr.py` checks the frozen inputs, completed native build, both accepted local verdicts, expected account, and existing PRs before attempting submission. It verifies the exact two remote file blobs after creation, then records and pushes the PR URL. It creates no duplicate if an error response followed a successful request.

The WSL timer retries every ten minutes, bounded by twelve creation attempts and a two-hour deadline. It stops on successful submission or changed verified inputs. These retries make no Lean or mathematical changes. Units are retained in `systemd/`.

Inspect: `systemctl --user status young-collapse-pr-retry.timer` and `journalctl --user -u young-collapse-pr-retry.service`.

Stop: `systemctl --user stop young-collapse-pr-retry.timer`.
