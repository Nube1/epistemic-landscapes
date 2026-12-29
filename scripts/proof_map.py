"""Which results rest on which. Reads the paper and the Lean files, and writes analysis/figures/proof_map.png,
proof_effort.png and results/proof_map.json.

Paper: a dot marks a result whose proof cites another. Lean: a theorem uses another if it names it in its
statement or proof, so uses that Lean finds by itself (instances, simp) are missed."""
import json
import re
from pathlib import Path

import numpy as np

from epilandscapes.output import BLACK, LIGHT, Output, plt

ROOT = Path(__file__).resolve().parents[1]
KIND = {"theorem": "Thm", "proposition": "Prop.", "corollary": "Cor."}


def paper():
    """Numbered results in order, with label, title and section, and the labels cited in each proof."""
    s, out = (ROOT / "paper/main.tex").read_text(encoding="utf-8"), []
    heads = [(m.start(), m.group(1)) for m in re.finditer(r"\\section\{([^}]*)\}", s)]
    for m in re.finditer(r"\\begin\{(theorem|proposition|corollary)\}\[(.*?)\]\\label\{(.*?)\}", s):
        end = re.search(r"\\begin\{(?:theorem|proposition|corollary)\}|\\(?:sub)?section\{", s[m.end():])
        block = s[m.end():m.end() + (end.start() if end else 0)]
        proof = "".join(re.findall(r"\\begin\{proof\}.*?\\end\{proof\}", block, flags=re.S))
        inside = block.split("\\end{" + m.group(1) + "}")[0]
        out.append(dict(number=len(out) + 1, name=f"{KIND[m.group(1)]} {len(out) + 1}", title=m.group(2).replace("--", "-"), label=m.group(3),
                        section=[h for p, h in heads if p < m.start()][-1], proof=proof, body=inside))
    owner = {x: r["number"] for r in out for x in [r["label"], *re.findall(r"\\label\{(eq:.*?)\}", r["body"])]}
    for r in out:
        r["uses"] = sorted({owner[x] for x in re.findall(r"\\(?:eq)?ref\{(.*?)\}", r["proof"]) if x in owner} - {r["number"]})
        del r["proof"], r["body"]
    return out


def lean():
    """Every theorem and definition: file, number of lines, and the others it names."""
    items, bodies, places = {}, {}, {}
    rule = re.compile(r"^(?:@\[.*?\]\s*)?(?:private |protected |noncomputable )*(theorem|lemma|def|structure|abbrev)\s+([\w.']+)"
                      r"|^(namespace|end|section)\b[ ]*([\w.]*)", re.M)
    for f in sorted((ROOT / "lean/Landscapes").glob("*.lean")):
        s = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), f.read_text(encoding="utf-8"), flags=re.S)
        s = re.sub(r"--.*", "", s)
        marks, inside = list(rule.finditer(s)), []
        for a, b in zip(marks, [*marks[1:], None]):
            if a.group(3) in ("namespace", "section"):
                inside.append(a.group(4) if a.group(3) == "namespace" and a.group(4) != "Landscapes" else "")
            elif a.group(3) == "end":
                inside = inside[:-1]
            if a.group(3):
                continue
            text = s[a.start():b.start() if b else len(s)]
            space = ".".join(x for x in inside if x)
            name = f"{space}.{a.group(2)}" if space else a.group(2)
            items[name] = dict(file=f.stem, kind=a.group(1), lines=sum(bool(x.strip()) for x in text.splitlines()))
            bodies[name], places[name] = set(re.findall(r"[\w']+(?:\.[\w']+)*", text[a.end() - a.start():])), space
    for n, words in bodies.items():
        uses = {w for w in words if w in items} | {f"{places[n]}.{w}" for w in words if f"{places[n]}.{w}" in items}
        # h.name stands for Kind.name when the proof also mentions Kind.
        tails = {w.split(".")[-1] for w in words}
        uses |= {q for q in items if "." in q and q.split(".")[-1] in tails and q.split(".")[0] in words | {places[n]}}
        items[n]["uses"] = sorted(uses - {n})
    return items


def status():
    """The table of lean/README.md: the Lean theorems for each result, and whether a step is cited."""
    out = {}
    for line in (ROOT / "lean/README.md").read_text(encoding="utf-8").splitlines():
        m = re.match(r"\| (?:Theorem|Proposition|Corollary) (\d+),.*?\| (.*?) \|", line)
        if m:
            out[int(m.group(1))] = (re.findall(r"`([\w.]+)`", m.group(2)), "**part" in m.group(2))
    return out


def closure(items, names):
    seen, stack = set(), [n for n in names if n in items]
    while stack:
        n = stack.pop()
        if n not in seen:
            seen.add(n)
            stack += items[n]["uses"]
    return seen


def draw_map(out, results, need):
    n = len(results)
    shared = np.array([[len(need[a["number"]] & need[b["number"]]) if j < i else 0 for j, b in enumerate(results)]
                       for i, a in enumerate(results)], float)
    fig, ax = plt.subplots(figsize=(8.6, 6.6))
    im = ax.pcolormesh(np.where(np.tri(n, k=-1) > 0, shared, np.nan), cmap="Greys", vmin=0, vmax=20, edgecolors="0.9", lw=0.4)
    for i, r in enumerate(results):
        for u in r["uses"]:
            i2, j2 = max(i, u - 1), min(i, u - 1)
            ax.plot(j2 + 0.5, i2 + 0.5, "o", ms=9, mfc="white", mec=BLACK, mew=1.4)
        for j in range(i):
            if shared[i, j]:
                ax.text(j + 0.5, i + 0.5, int(shared[i, j]), ha="center", va="center", fontsize=6.5,
                        color="white" if shared[i, j] > 12 and not (j + 1 in r["uses"] or i + 1 in results[j]["uses"]) else BLACK)
    ax.set_yticks(np.arange(n) + 0.5, [f"{r['name']}: {r['title']}" for r in results], fontsize=7.5)
    ax.set_xticks(np.arange(n) + 0.5, [r["name"] for r in results], rotation=90, fontsize=7.5)
    ax.invert_yaxis()
    ax.legend([plt.Line2D([], [], marker="o", ls="", ms=9, mfc="white", mec=BLACK, mew=1.4)],
              ["one of the two proofs in the paper cites the other"], loc="upper right")
    fig.colorbar(im, ax=ax, label="Lean statements that both proofs use", shrink=0.7)
    out.picture(fig, "proof_map")


def draw_effort(out, results, items):
    fig, ax = plt.subplots(1, 2, figsize=(10, 4.6), sharey=True)
    pos = [-r["number"] for r in results]
    for a, key, title in ((ax[0], "lean_theorems", "(a) Lean statements needed"), (ax[1], "lean_lines", "(b) Lines of Lean needed")):
        a.barh(pos, [r[key] for r in results], color=["white" if r["cited_step"] else LIGHT for r in results], edgecolor=BLACK,
               hatch=["///" if r["cited_step"] else "" for r in results], lw=0.8)
        for p, r in zip(pos, results):
            a.text(r[key], p, f" {r[key]}", va="center", fontsize=7)
        a.set_title(title)
    ax[0].set_yticks(pos, [f"{r['name']}: {r['title']}" for r in results], fontsize=7)
    fill = lambda **k: plt.Rectangle((0, 0), 1, 1, ec=BLACK, **k)
    ax[1].legend([fill(fc=LIGHT), fill(fc="white", hatch="///")], ["proved in full", "rests on a step cited from the literature"], loc="lower right")
    out.picture(fig, "proof_effort")


def main():
    results, items, table, sets = paper(), lean(), status(), {}
    for r in results:
        names, part = table[r["number"]]
        need = sets[r["number"]] = closure(items, names)
        part = part or any(results[u - 1]["cited_step"] for u in r["uses"] if u < r["number"])
        r.update(lean=names, missing=[n for n in names if n not in items], cited_step=part, lean_theorems=len(need),
                 lean_lines=sum(items[n]["lines"] for n in need))
    out = Output(ROOT)
    draw_map(out, results, sets)
    draw_effort(out, results, items)
    proofs = [v for v in items.values() if v["kind"] in ("theorem", "lemma")]
    out.json("proof_map", dict(results=results, lean=dict(files=len({v["file"] for v in items.values()}), theorems=len(proofs),
                                                         definitions=len(items) - len(proofs), lines=sum(v["lines"] for v in items.values()))))


if __name__ == "__main__":
    main()
