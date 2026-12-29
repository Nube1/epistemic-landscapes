PYTHON ?= python3

.PHONY: install test cpp results analysis markets paper overleaf journal clean
install:
	$(PYTHON) -m pip install ".[test]"
cpp:
	cmake -S . -B build/cpp && cmake --build build/cpp && ctest --test-dir build/cpp --output-on-failure
test: cpp
	$(PYTHON) -P -m pytest
results:
	$(PYTHON) -P -m epilandscapes all
	$(PYTHON) scripts/proof_checks.py
# The studies in analysis/. The second one downloads prices.
analysis:
	$(PYTHON) -P -m epilandscapes theorems
	$(PYTHON) -P scripts/proof_map.py
markets:
	$(PYTHON) -m pip install ".[markets]"
	$(PYTHON) -P -m epilandscapes markets
paper:
	cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error -silent main.tex supplement.tex
# One zip with the paper, the supplement and the figures, ready to upload to Overleaf.
overleaf:
	mkdir -p dist && cd paper && zip -q ../dist/epistemic-landscapes-overleaf.zip main.tex supplement.tex figures/*.pdf
# The same paper in the layout that Mathematical Finance asks for.
journal:
	$(PYTHON) scripts/journal.py
clean:
	rm -rf build dist && cd paper && latexmk -C -silent main.tex supplement.tex
