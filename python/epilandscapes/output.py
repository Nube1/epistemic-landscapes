"""Paths, tables and the figure style. Figures use grey levels and line styles together,
so they still read when printed in black and white."""
import csv
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

BLACK, DARK, MID, LIGHT = "black", "0.30", "0.50", "0.75"
LINES = [dict(color=BLACK, ls="-"), dict(color=DARK, ls="--"), dict(color=MID, ls="-."), dict(color=BLACK, ls=":")]

plt.rcParams.update({
    "font.family": "serif", "font.serif": ["STIXGeneral", "DejaVu Serif"], "mathtext.fontset": "stix",
    "font.size": 10, "axes.titlesize": 10, "legend.fontsize": 8, "legend.frameon": False,
    "axes.spines.top": False, "axes.spines.right": False, "lines.linewidth": 1.3,
    "pdf.fonttype": 42, "savefig.bbox": "tight",
})


class Output:
    """Writes tables to results/, figures for the paper to paper/figures/ and further graphs to analysis/figures/."""

    def __init__(self, root):
        self.results, self.figures = Path(root) / "results", Path(root) / "paper" / "figures"
        self.pictures = Path(root) / "analysis" / "figures"

    def table(self, name, rows):
        self.results.mkdir(parents=True, exist_ok=True)
        with open(self.results / f"{name}.csv", "w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
            w.writeheader()
            w.writerows(rows)

    def json(self, name, value):
        self.results.mkdir(parents=True, exist_ok=True)
        (self.results / f"{name}.json").write_text(json.dumps(value, indent=2) + "\n")

    def figure(self, fig, name):
        self.figures.mkdir(parents=True, exist_ok=True)
        fig.tight_layout()
        # No creation date, so an unchanged figure is an unchanged file in git.
        fig.savefig(self.figures / f"{name}.pdf", metadata={"CreationDate": None})
        plt.close(fig)

    def picture(self, fig, name, paper=False):
        """A graph for analysis/, and with paper=True also a PDF for the paper or its supplement."""
        self.pictures.mkdir(parents=True, exist_ok=True)
        fig.tight_layout()
        if paper:
            fig.savefig(self.figures / f"{name}.pdf", metadata={"CreationDate": None})
        fig.savefig(self.pictures / f"{name}.png", dpi=160, metadata={"Software": None})
        plt.close(fig)
