"""Build the Mathematical Finance submission from paper/main.tex.

The journal asks for double spacing, one-inch margins, tables and figure legends after the references, and figures as
separate files. This script moves the floats, changes the layout and leaves the text alone.
Output in dist/journal/: manuscript/ and supplement/, each with its own LaTeX file and figures, and eps/ for the printer.
"""
import re
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PAPER, OUT = ROOT / "paper", ROOT / "dist" / "journal"
MAIN, EXTRA, EPS = OUT / "manuscript", OUT / "supplement", OUT / "eps"


def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected one match, found {text.count(old)}: {old[:60]}")
    return text.replace(old, new)


def main():
    shutil.rmtree(OUT, ignore_errors=True)
    for folder in (MAIN, EXTRA, EPS):
        folder.mkdir(parents=True)
    text = (PAPER / "main.tex").read_text()
    tables = re.findall(r"\\begin\{table\}.*?\\end\{table\}\n?", text, flags=re.S)
    figures = re.findall(r"\\begin\{figure\}.*?\\end\{figure\}\n?", text, flags=re.S)
    for block in tables + figures:
        text = replace(text, block, "")

    text = replace(text, r"\documentclass[11pt,a4paper]{article}", r"\documentclass[12pt,a4paper]{article}")
    text = replace(text, r"\usepackage[margin=25mm]{geometry}", "\\usepackage[margin=1in]{geometry}\n\\usepackage{setspace,float}")
    text = replace(text, "\\maketitle\n", "\\maketitle\n\\doublespacing\n")
    text = replace(text, "\\begingroup\\small\n\\begin{thebibliography}", "\\clearpage\\begingroup\n\\begin{thebibliography}")

    tail = ["\\clearpage\\singlespacing\n\\section*{Tables}\n"]
    tail += [t.replace("[htbp]", "[H]") + "\\bigskip\n" for t in tables]
    legends, plates = ["\\clearpage\\doublespacing\n\\section*{Figure legends}\n"], []
    for number, block in enumerate(figures, 1):
        source = re.search(r"\\includegraphics\[[^\]]*\]\{(.*?)\}", block).group(1)
        caption, label = re.search(r"\\caption\{(.*)\}\\label\{(.*?)\}\n", block, flags=re.S).groups()
        shutil.copy(PAPER / source, MAIN / f"Figure{number}.pdf")
        subprocess.run(["pdftops", "-eps", "-level3", MAIN / f"Figure{number}.pdf", EPS / f"Figure{number}.eps"], check=True)
        legends.append(f"\\noindent\\refstepcounter{{figure}}\\label{{{label}}}\\textbf{{Figure \\thefigure:}} {caption}\\par\\medskip\n")
        plates.append("\\clearpage\\thispagestyle{plain}\\begin{center}"
                      f"\\includegraphics[width=.95\\linewidth]{{Figure{number}.pdf}}\\\\[1em]Figure {number}\\end{{center}}\n")
    text = replace(text, "\\end{document}", "".join(tail + legends + plates) + "\\end{document}")
    (MAIN / "manuscript.tex").write_text(text)
    extra = (PAPER / "supplement.tex").read_text()
    for number, source in enumerate(re.findall(r"\\includegraphics\[[^\]]*\]\{(.*?)\}", extra), 1):
        shutil.copy(PAPER / source, EXTRA / f"FigureS{number}.pdf")
        extra = replace(extra, f"{{{source}}}", f"{{FigureS{number}.pdf}}")
    (EXTRA / "supplement.tex").write_text(extra)
    for folder in (MAIN, EXTRA):
        subprocess.run(["latexmk", "-pdf", "-interaction=nonstopmode", "-halt-on-error", "-silent", f"{folder.name}.tex"],
                       cwd=folder, check=True)


if __name__ == "__main__":
    main()
