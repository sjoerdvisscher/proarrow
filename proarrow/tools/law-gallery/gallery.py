#!/usr/bin/env python3
"""Draw selected proarrow laws as string diagrams, into an HTML page or the wiki.

    python3 proarrow/tools/law-gallery/gallery.py html OUT.html
    python3 proarrow/tools/law-gallery/gallery.py zx OUT.html
    python3 proarrow/tools/law-gallery/gallery.py wiki PATH/TO/proarrow.wiki

The diagrams are rendered by Proarrow.Tools.Diagrams.Svg.lawSvgsWith, through `cabal repl
lib:proarrow` run from the repository root. SECTIONS below is the one place that says which laws
are drawn, with which options, and how each section is introduced.
"""

import html
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))

# Each section draws the laws of one or more structure lists, each with its options: the fields of
# Options to switch from defaultOptions, or '' for defaultOptions itself. A part with a third field
# 'pro' draws the laws of a profunctor class instead, with proLawSvgsWith.
SECTIONS = [
    dict(key='category', title='Category', parts=[("'[CategoryOf]", 'explicitIdentities = True')],
         desc='Identities are units for composition, which is associative. Drawn with explicit identities, so each id is a dashed frame; associativity draws the same on both sides, as a string diagram does not record how a composite was bracketed.'),
    dict(key='monoidal', title='Monoidal', parts=[("'[Monoidal]", 'explicitCoherence = True')],
         desc='Unitors and associator are invertible and natural, the tensor is a bifunctor, and the triangle and pentagon commute. Drawn with explicit coherence. The unit is a wire of its own, drawn dotted and labelled 𝐈, so a unitor is a unit wire running into another wire or out of it. The associator is drawn with brackets: at the top the pair grouped in its input, at the bottom the pair grouped in its output. Without explicit coherence, both sides of these laws draw the same. Tensor interchange draws the same either way: that string diagrams do not tell the two apart is what the law says.'),
    dict(key='symmetric', title='Symmetric monoidal', parts=[('SymMonoidalStructures', 'explicitSwaps = True')],
         desc='The swap undoes itself, is natural, and satisfies the hexagon. Drawn with explicit swaps, so each swap is a crossing of its own; without them, a swap only moves wires and most of these draw the same.'),
    dict(key='traced', title='Traced', paired=True,
         parts=[('TracedStructures', 'explicitCoherence = True, explicitSwaps = True')],
         desc='Follow the feedback wire on the left or on the right. Each pair shows the same law with tensor order reversed. Superposing puts the extra wire on the side opposite the loop. The last row uses symmetry. Coherence moves feedback across the diagram with two swaps, and yanking straightens a traced swap.'),
    dict(key='dialogue', title='Dialogue', parts=[('DialogueStructures', '')],
         desc='The first two equations show that curryDual and uncurryDual undo each other. Follow the wire around a bend. Its dual runs backwards, drawn hollow and labelled with ⁻¹. The remaining equations check applyDual at the unit and the definitions of dual, linear distribution in both directions and double-negation introduction.'),
    dict(key='starautonomous', title='*-autonomous', parts=[('StarAutonomousStructures', '')],
         desc='The dual is an involution: dualInv undoes dual on hom-sets, and doubleNeg undoes doubleNegInv. Double negation is only a relabelling here, so the inverse laws are straight wires.'),
    dict(key='closed', title='Closed', paired=True,
         parts=[('ClosedStructures', ''), ('ClosedStructures', '', 'rev')],
         desc='Follow the input b as it bends into a hollow wire. Left closure curries b out of b ⊗ a → c. Right closure curries it out of a ⊗ b → c. The left column reverses tensor order throughout the right closure laws. The crossings come from the way SVG represents the internal hom using dual wires. Neither law set assumes symmetry.'),
    dict(key='isomix', title='Isomix', parts=[('IsoMixStructures', '')],
         desc='The unit of par is isomorphic to the unit: dualUnit and its inverse are drawn as a relabelling of the unit wire, so both inverse laws are empty diagrams. The duality counit joins a dual and its wire into the unit, drawn as one bend; its definition law compares it with the one derived from the dialogue structure, which goes into the unit of par first.'),
    dict(key='compactclosed', title='Compact closed', parts=[('CompactClosedStructures', '')],
         desc='The dual distributes over the tensor, and the zigzag identities hold, with the duality unit and counit drawn as one bend each, so a zigzag is a wire bent up and down again, dual on its middle stretch. The definition law compares the unit with the one derived from the *-autonomous structure; the counit comes from the isomix structure.'),
    dict(key='monoids', title='Monoids',
         parts=[("'[Monoidal, Supplies Monoid]", 'explicitCoherence = True'),
                ("'[Monoidal, SymMonoidal, Supplies CommutativeMonoid]", '')],
         desc='Every object is a monoid: the unit point is a unit for the merge point, which is associative, and commutative when the monoids are commutative ones. The unit laws are drawn with explicit coherence, so they show the unitor they equal.'),
    dict(key='comonoids', title='Comonoids',
         parts=[("'[Monoidal, Supplies Comonoid]", 'explicitCoherence = True'),
                ("'[Monoidal, SymMonoidal, Supplies CocommutativeComonoid]", '')],
         desc='Every object is a comonoid: the discard point is a counit for the copy point, which is coassociative, and cocommutative when the comonoids are cocommutative ones. The counit laws are drawn with explicit coherence.'),
    dict(key='copydiscard', title='Copy and discard', parts=[('CopyDiscardStructures', 'explicitCoherence = True')],
         desc='A copy-discard category copies and discards with its supplied comonoids, and these respect the tensor: copying or discarding a pair is copying or discarding both parts, and on the unit they do nothing. Drawn with explicit coherence, so the unit wire and the regrouping show.'),
    dict(key='frobenius', title='Frobenius', parts=[('FrobeniusStructures', '')],
         desc='The monoids and comonoids together are special Frobenius algebras: a copy then a merge is the identity, and the Frobenius law holds. These are the spiders that make every other bend here work.'),
    dict(key='monoidalprofunctor', title='Monoidal profunctor', parts=[('MonoidalProfunctor', 'explicitCoherence = True', 'pro')],
         desc='A monoidal profunctor puts elements side by side with **, with one as its unit. The unit laws and associativity hold up to the unitors and the associator, and ** is natural. The profunctor is drawn as the identity profunctor on diagrams, so an element is a shaded box. Drawn with explicit coherence.'),
    dict(key='strong', title='Strong', parts=[('(Strong Tensor)', 'explicitCoherence = True', 'pro')],
         desc='Strength for the tensor: act puts a wire next to an element. Acting with the unit or with a tensor is the unitor or the associator, act is natural in the element, and an arrow on the extra wire can go above the element or below it. Drawn with explicit coherence.'),
    dict(key='costrong', title='Costrong', parts=[('(Costrong Tensor)', 'explicitCoherence = True', 'pro')],
         desc='Costrength for the tensor: coact feeds wires of an element back as a loop, as a trace does. An element with tensored ends is made from p with arbitrary arrows g and h around it. Coacting is natural, an arrow slides along the loop, and coacting with the unit or with a tensor is trivial or nests. Drawn with explicit coherence.'),
]

GHCI_HEADER = '''\
:set -XNoOverloadedLists -XDataKinds -XTypeApplications
import Prelude hiding (Monoid)
import Proarrow.Tools.Diagrams.Svg
import Proarrow.Core (CategoryOf)
import Proarrow.Category.Monoidal
import Proarrow.Monoid (Supplies, Monoid, Comonoid, CommutativeMonoid, CocommutativeComonoid)
import Proarrow.Category.Monoidal.Hypergraph (FrobeniusStructures)
import Proarrow.Category.Monoidal.Strength (TracedStructures)
import Proarrow.Category.Monoidal.CopyDiscard (CopyDiscardStructures)
import Proarrow.Category.Monoidal.Closed (ClosedStructures)
import Proarrow.Category.Monoidal.Dialogue (DialogueStructures)
import Proarrow.Category.Monoidal.StarAutonomous (StarAutonomousStructures)
import Proarrow.Category.Monoidal.IsoMix (IsoMixStructures)
import Proarrow.Category.Monoidal.CompactClosed (CompactClosedStructures)
import Proarrow.Category.Monoidal.Strength (Strong, Costrong)
'''


def call(structures, opts, kind='laws'):
    """The Haskell expression drawing the laws of one structure list, or of one profunctor class
    when kind is 'pro'."""
    if kind == 'rev':
        return f'revLawSvgsWith @{structures} defaultOptions'
    fn = 'proLawSvgs' if kind == 'pro' else 'lawSvgs'
    if opts:
        return f'{fn}With @{structures} defaultOptions{{{opts}}}'
    return f'{fn} @{structures}'


def draw(out):
    """Render every section's diagrams into the directory out, as <key>-<n>.svg. Returns the rows
    (file id, section key, law name), in order."""
    script = [GHCI_HEADER, *save_script(out)]
    for s in SECTIONS:
        script.append(f'save {hs_string(s["key"])} (' + ' ++ '.join(call(*p) for p in s['parts']) + ')')
    return draw_rows(out, 'lib:proarrow', script)


def save_script(out):
    return [
        f'let out = {hs_string(out)}',
        'let save grp ds = mapM_ (\\(i, (n, d)) -> writeFile (out ++ "/" ++ grp ++ "-" ++ show i ++ ".svg") d'
        ' >> appendFile (out ++ "/index.txt") (grp ++ "-" ++ show i ++ "\\t" ++ grp ++ "\\t" ++ n ++ "\\n"))'
        ' (zip [1 :: Int ..] ds)',
        'writeFile (out ++ "/index.txt") ""',
    ]


def draw_rows(out, target, script):
    output = run_repl(target, script)
    with open(os.path.join(out, 'index.txt'), encoding='utf-8') as f:
        rows = [line.rstrip('\n').split('\t') for line in f if line.strip()]
    if not rows:
        sys.exit('no diagrams were drawn:\n' + output)
    return rows


def run_repl(target, script):
    """Run the lines of script in `cabal repl target` from the repository root, exiting with its
    output if anything went wrong. Returns the output."""
    result = subprocess.run(['cabal', 'repl', '-v0', target], cwd=ROOT, input='\n'.join(script) + '\n',
                            capture_output=True, text=True)
    output = result.stdout + result.stderr
    if result.returncode != 0 or re.search(r'error|exception', output, re.I):
        sys.exit(output)
    return output


def hs_string(s):
    return '"' + s.replace('\\', '\\\\').replace('"', '\\"') + '"'


def read(path):
    with open(path, encoding='utf-8') as f:
        return f.read()


def write(path, text):
    with open(path, 'w', encoding='utf-8') as f:
        f.write(text)


def render_pictures(wiki, subdir, script):
    """Run `script` in `cabal repl test:test`, which writes SVG files into the directory named by
    its `{tmp}` placeholders, and copy each into the wiki's images/<subdir>, coloured for GitHub's
    light and dark themes."""
    target_dir = os.path.join(wiki, 'images', subdir)
    os.makedirs(target_dir, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        run_repl('test:test', [line.replace('{tmp}', hs_string(tmp + os.sep)) for line in script])
        for file in sorted(os.listdir(tmp)):
            target = os.path.join(target_dir, file)
            write(target, standalone(read(os.path.join(tmp, file))))
            print(f'written to {target}')


def figures(section, rows):
    """Keep the original file ids while placing corresponding laws in adjacent columns."""
    items = [(fid, name) for fid, key, name in rows if key == section['key']]
    if not section.get('paired'):
        return items
    if section['key'] == 'closed':
        names = {'curry left inverse': 'curry then uncurry', 'curry right inverse': 'uncurry then curry'}
        half = len(items) // 2
        return [(fid, side + ' closure · ' + names.get(name, name))
                for right, left in zip(items[:half], items[half:])
                for side, (fid, name) in [('Left', left), ('Right', right)]]
    by_name = {name: fid for fid, name in items}
    laws = [name.split(' ', 1)[1] for _, name in items if name.startswith('left ')]
    pairs = [(by_name[side + ' ' + law], side.title() + ' trace · ' + law)
             for law in laws for side in ('left', 'right')]
    return pairs + [(fid, name) for fid, name in items if not name.startswith(('left ', 'right '))]


def html_page(svgs, rows, target, sections=SECTIONS, title='Law diagrams', intro=None):
    template = read(os.path.join(HERE, 'template.html'))
    if intro is not None:
        template = template.replace('<title>Proarrow Law Diagrams</title>', f'<title>Proarrow {html.escape(title)}</title>')
        template = re.sub(r'<header>.*?</header>', f'<header><h1>{html.escape(title)}</h1>{intro}</header>', template, count=1, flags=re.S)
    out = []
    if len(sections) > 1:
        out.append('<nav aria-label="Structures">')
        for s in sections:
            count = sum(1 for r in rows if r[1] == s['key'])
            out.append(f'<a href="#{s["key"]}">{s["title"]}<span>{count}</span></a>')
        out.append('</nav>')
    for s in sections:
        codes = ''.join(f'<p><code>{html.escape(call(*p))}</code></p>' for p in s['parts'])
        grid = 'grid paired' if s.get('paired') else 'grid'
        out.append(f'<section id="{s["key"]}"><div class="sh"><h2>{s["title"]}</h2><p>{html.escape(s["desc"])}</p>'
                   f'{codes}</div><div class="{grid}">')
        for fid, name in figures(s, rows):
            svg = read(os.path.join(svgs, fid + '.svg'))
            svg = svg[svg.index('<svg '):]
            svg = svg.replace('<svg ', '<svg role="img" aria-label="' + html.escape(name) + '" ', 1)
            w = float(re.search(r'viewBox="[-\d.]+ [-\d.]+ ([\d.]+)', svg).group(1))
            cls = ' class="wide"' if w > 520 and not s.get('paired') else ''
            out.append(f'<figure{cls}><figcaption>{html.escape(name)}</figcaption><div class="dia">{svg}</div></figure>')
        out.append('</div></section>')
    if intro is None:
        out.append('<footer>Generated by <code>Proarrow.Tools.Diagrams.Svg.lawSvgs</code>, which lays each diagram out'
                   ' from how it is built: tensors side by side, composites stacked with a band of wires between them,'
                   ' and trace loops round the side.</footer>')
    write(target, template.replace('<!-- sections -->', '\n'.join(out)))
    print(f'{len(rows)} diagrams written to {target}')


def zx_page(svgs, target):
    rows = draw_rows(svgs, 'test:test', [
        'import Examples.ZXRewrite.Svg (ruleSvgs)',
        *save_script(svgs),
        'either (ioError . userError) (save "zx") ruleSvgs',
    ])
    sections = [dict(key='zx', title='Cleanup rules', parts=[], desc='')]
    intro = ('<p>Each equation reads from left to right. Boundary labels ending in an ellipsis stand for '
             'arbitrary sequences of legs. Colour change is shown with three legs.</p>')
    html_page(svgs, rows, target, sections, 'ZX rewrite rules', intro)


WIKI_INTRO = '''\
Selected proarrow laws, drawn as string diagrams. Each law is an equation between two ways of building an arrow, and each picture draws both sides exactly as the law builds them, without simplifying either one. So where a law says two different constructions agree, you see two different pictures next to each other.

The object variables of a law are single wires, labelled *a* to *e*, and the arbitrary arrows a law asks for are boxes with the names the law gives them. In the profunctor sections at the end, the elements a law is about are shaded boxes named *p*, *p′* and *p″* and the wires go up to *f*. Copying and merging are drawn as points, a dual wire is drawn hollow and labelled with ⁻¹, the unit is a dotted wire labelled **I**, and a trace is a loop round the side.

The pictures are made by `Proarrow.Tools.Diagrams.Svg`, which lays each diagram out from how it is built: a tensor puts its sides next to each other, a composite stacks them with a band of wires in between, and a trace draws its loops. Some sections are drawn with options that show more of the structure; the code under each heading says which.

'''


def standalone(svg):
    """An SVG for a page that does not style it: GitHub's own colours, light and dark, chosen by the
    reader's colour scheme. Only the core of a dual wire is painted; it gets GitHub's default dark
    background, written out rather than left to a CSS variable, which not every SVG renderer
    supports."""
    svg = svg.replace('var(--sd-paper,#fff)', '#ffffff')
    theme = '.sd{color:#1f2328}@media (prefers-color-scheme: dark){.sd{color:#e6edf3}.sd .di path{stroke:#0d1117}}'
    return svg.replace('</style>', theme + '</style>', 1)


def wiki_page(svgs, rows, wiki):
    img = os.path.join(wiki, 'images', 'law-diagrams')
    os.makedirs(img, exist_ok=True)
    for fid, _, _ in rows:
        write(os.path.join(img, fid + '.svg'), standalone(read(os.path.join(svgs, fid + '.svg'))))
    anchor = lambda title: title.lower().replace(' ', '-').replace('*', '')
    out = [WIKI_INTRO, ' · '.join(f'[{s["title"]}](#{anchor(s["title"])})' for s in SECTIONS) + '\n']
    for s in SECTIONS:
        separator = '<br>\n' if s.get('paired') else '  \n'
        codes = separator.join(f'`{call(*p)}`' for p in s['parts'])
        out.append(f'\n## {s["title"]}\n\n{s["desc"]}\n\n{codes}\n')
        columns = 2 if s.get('paired') else 3
        cells = []
        for fid, name in figures(s, rows):
            w = float(re.search(r'width="([\d.]+)"', read(os.path.join(svgs, fid + '.svg'))).group(1))
            cells.append(f'<td align="center" valign="top"><b>{html.escape(name)}</b><br>'
                         f'<img src="images/law-diagrams/{fid}.svg" alt="{html.escape(name)}" width="{min(300, round(w))}"></td>')
        out.append('\n<table>\n' + ''.join('<tr>' + ''.join(cells[i:i + columns]) + '</tr>\n' for i in range(0, len(cells), columns))
                   + '</table>\n')
    write(os.path.join(wiki, 'Law-diagrams.md'), ''.join(out))
    print(f'{len(rows)} diagrams written to {wiki}')


def main():
    if len(sys.argv) != 3 or sys.argv[1] not in ('html', 'wiki', 'zx'):
        sys.exit(__doc__)
    mode, target = sys.argv[1], os.path.abspath(sys.argv[2])
    with tempfile.TemporaryDirectory() as svgs:
        if mode == 'zx':
            zx_page(svgs, target)
            return
        rows = draw(svgs)
        if mode == 'html':
            html_page(svgs, rows, target)
        else:
            wiki_page(svgs, rows, target)


if __name__ == '__main__':
    main()
