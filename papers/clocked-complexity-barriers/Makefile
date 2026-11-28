LATEX = pdflatex -interaction=nonstopmode -halt-on-error
BIBTEX = bibtex

all: main.pdf

main.pdf: main.tex references.bib
	$(LATEX) main.tex
	$(BIBTEX) main
	$(LATEX) main.tex
	$(LATEX) main.tex
	$(LATEX) main.tex

clean:
	rm -f main.aux main.bbl main.blg main.log main.out main.toc main.pdf

.PHONY: all clean
