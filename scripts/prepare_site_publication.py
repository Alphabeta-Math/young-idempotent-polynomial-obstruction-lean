#!/usr/bin/env python3
"""Prepare the authorized Get Curious publication after native Step 4."""
from datetime import datetime
from pathlib import Path
from zoneinfo import ZoneInfo
import hashlib
from html import escape
import json
import shutil
import sys

ROOT = Path(__file__).resolve().parents[1]
SITE = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT.parent / 'getcurious.cc'
state = json.loads((ROOT / 'state.json').read_text())
assert state.get('plan', {}).get('items'), 'Native plan is not ready'
assert all(item['id'] in state['proved'] for item in state['plan']['items']), 'Proofs remain'
assert state.get('proofGraph', {}).get('verified'), 'Final native proof-link audit remains'
slug = 'math-young-idempotent-polynomial-obstruction'
title = 'A parabolic obstruction to polynomial collapse between Young idempotents'
description = 'A four-strand counterexample shows that a middle Young projector cannot always be absorbed into a polynomial.'
today = datetime.now(ZoneInfo('Australia/Sydney'))
date = today.date().isoformat()
template = (SITE / 'articles/_template.html').read_text()
template = template.replace(template[template.index('<!--'):template.index('-->')+3], '', 1)
for key, value in {
    'SLUG_HERE': slug, 'TITLE_HERE': title, 'DESCRIPTION_HERE': description,
    'CATEGORY_LABEL_HERE': 'Mathematics', 'CATEGORY_HREF_HERE': '../pages/math',
    'AUTHORS_HERE': 'Ian Xiao', 'ISO_DATE_HERE': date,
    'PRETTY_DATE_HERE': today.strftime('%B %d, %Y').replace(' 0', ' '),
    'READ_TIME_HERE': '3 min read',
}.items():
    template = template.replace(key, value)
template = template.replace('  <link rel="stylesheet" type="text/css" href="https://tikzjax.com/v1/fonts.css" />\n', '')
template = template.replace('  <script src="https://tikzjax.com/v1/tikzjax.js"></script>\n', '')
start = template.index('      <div class="article-body container">')
end = template.index('\n      </div>', start) + len('\n      </div>')
body = r'''      <div class="article-body container" data-pagefind-body>
        <p>Fan Zhou asks whether a middle Young idempotent can always be removed from a polynomial sandwich in the type-A degenerate affine Hecke algebra. For standard tableaux whose shapes form a tight dominance chain, the proposed identity is</p>
        \[ e_T P(x)e_S Q(x)e_R=e_T F(x)e_R. \]
        <p>The answer is negative. Take four strands, \(P=Q=x_1\), and tableaux with rows \(T=(14;2;3)\), \(S=(12;34)\), and \(R=(123;4)\). Their shapes form the saturated chain \((2,1,1)\lessdot(2,2)\lessdot(3,1)\).</p>
        <p>The parabolic subgroup \(S_{\{1,2,3\}}\subset S_4\) explains the obstruction. Its sign and trivial projectors force every nonzero collapsed sandwich to have polynomial filtration degree at least three. The expression with the middle projector has degree two, so no polynomial of any degree can replace it.</p>
        <p>The paper expresses these projectors in Ian Xiao’s evaluated string-diagram language, with explicitly defined polynomial decorations. A separate exact finite representation certificate proves failure for seminormal projectors as well. The two conventions are distinguished because the original question leaves its Young-idempotent convention unspecified.</p>
        <p><a href="/downloads/young-idempotent-polynomial-obstruction.pdf" type="application/pdf">Read the complete English paper (PDF)</a> · <a href="https://github.com/Alphabeta-Math/young-idempotent-polynomial-obstruction-lean">English source, Lean formalization, and verification evidence</a></p>
        <p>This answers the displayed universal polynomial-existence question. The original author’s broader motivation about an unspecified Koszul algebra is a separate question.</p>
        <p>Original question: <a href="https://mathoverflow.net/questions/469530">Fan Zhou, MathOverflow 469530, 19 April 2024</a>, listed as <a href="https://lefttosolve.com/p/mo-469530">LeftToSolve mo-469530</a>. Diagrammatic background: <a href="https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean">Bimodule String Diagrams and the Generalized Mackey Decomposition</a>.</p>
      </div>'''
disclosure = (ROOT / 'AI_DISCLOSURE.md').read_text().split('\n\n', 1)[1].strip()
body = body.replace('      <div class="article-body container" data-pagefind-body>\n',
                    '      <div class="article-body container" data-pagefind-body>\n        <p class="ai-assistance">' + escape(disclosure) + '</p>\n')
template = template[:start] + body + template[end:]
assert '_HERE' not in template
(SITE / 'articles' / f'{slug}.html').write_text(template)
pdf = ROOT / 'english/young-idempotent-polynomial-obstruction.pdf'
destination = SITE / 'downloads' / pdf.name
shutil.copyfile(pdf, destination)
catalog_path = SITE / 'data/articles.json'
catalog = json.loads(catalog_path.read_text())
catalog['articles'] = [a for a in catalog['articles'] if a['slug'] != slug]
catalog['articles'].insert(0, {'slug': slug, 'title': title, 'category': 'math',
                              'authors': ['Ian Xiao'], 'date': date, 'excerpt': description})
catalog_path.write_text(json.dumps(catalog, ensure_ascii=False, indent=2) + '\n')
receipt = {'prepared_at': today.isoformat(), 'site': str(SITE), 'slug': slug,
           'pdf_sha256': hashlib.sha256(destination.read_bytes()).hexdigest(),
           'published': False, 'next': 'Build sitemap/search, commit and push; verify live exact PDF bytes.'}
(ROOT / 'publication').mkdir(exist_ok=True)
(ROOT / 'publication/preparation.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt))
