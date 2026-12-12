#!/usr/bin/env python3
"""Typeset the mathematics in TeX and create the illustrated PDF with ReportLab."""
from io import BytesIO
from pathlib import Path
import os
import subprocess

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parents[1]
TMP = ROOT / "tmp" / "pdfs"
OUT = ROOT / "output" / "pdf" / "mimic-numbers.pdf"
SECTIONS = [
    "The distribution of mimic numbers", "The exact frequency law",
    "Which heights occur?", "The last input and its scale",
    "How large is a whole class?", "Where the frequency lies",
    "Smoothing the digit sum", "A moving bound and the mean",
    "Does a limiting shape exist?", "Fixed classes for the digit sum",
    "Where the row is largest", "The gap that sets the exponent",
    "Reaching the center", "Divisors above the base", "Vanishing fixed-height frequencies",
    "Computing a histogram", "Counting beyond a billion", "The three highest bins", "Two sharp percentages",
    "Every limiting percentage", "A check against the motivating data"
]
RUNNING = [
    "Research note", "Exact counts", "Endpoints", "Endpoints", "Class sizes",
    "Concentration", "Concentration", "Concentration", "Limiting behavior",
    "Digit sums", "Digit sums", "Digit sums", "Digit sums", "Signed extension",
    "Signed extension", "Computation", "Computation", "Concentration", "Concentration", "Limiting behavior", "Verification and references"
]
DARK = HexColor("#182A3A")
MUTED = HexColor("#425567")
TEAL = HexColor("#00675F")
LINE = HexColor("#C8D6D8")
FAINT = HexColor("#E9F2F2")


def chart(c, width, left):
    """The five kernel-checked counts, plotted on a common linear scale."""
    counts = [1, 2, 15, 441, 969]
    y = 168
    bar_x = left + 128
    right = width - left
    c.setFillColor(MUTED)
    c.setFont("Helvetica-Bold", 8.1)
    c.drawString(left, y, "HEIGHT")
    c.drawRightString(left + 104, y, "COUNT")
    c.drawString(bar_x, y, "SHARE OF ALL 1,428 MULTIPLES")
    c.setLineWidth(.6)
    c.setStrokeColor(LINE)
    c.line(left, y-6, right, y-6)
    for i, count in enumerate(counts):
        baseline = y-21-i*20.25
        c.setFillColor(DARK)
        c.setFont("Helvetica", 10.2)
        c.drawString(left+1, baseline, str(i))
        c.setFont("Helvetica-Bold", 10.2)
        c.drawRightString(left+104, baseline, f"{count:,}")
        c.setFont("Helvetica", 9.7)
        fraction = count/sum(counts)
        c.drawRightString(right, baseline, f"{fraction:.2%}")
        available = right-bar_x-55
        c.setFillColor(FAINT)
        c.rect(bar_x, baseline-.2, available, 8, fill=True, stroke=False)
        c.setFillColor(TEAL)
        c.rect(bar_x, baseline-.2, available*fraction, 8, fill=True, stroke=False)


def furniture(c, index, w, h):
    left = w * 17/184
    right = w - left
    c.setFont("Helvetica-Bold", 8.25)
    c.setFillColor(TEAL)
    c.drawString(left, h-34, "NUMBER THEORY" if index == 0 else "MIMIC NUMBERS")
    c.setFillColor(MUTED)
    c.setFont("Helvetica", 8.8)
    c.drawRightString(right, h-34, RUNNING[index])
    c.setLineWidth(.6)
    c.setStrokeColor(LINE)
    for y in [h-44, 40]:
        c.line(left, y, right, y)
    c.setFillColor(MUTED)
    c.setFont("Helvetica", 8.6)
    c.drawString(left, 25, "Lean 4.33.1     /     12 December 2026     /     v1.0.0     /     Published by Finley Mynott")
    c.setFont("Helvetica-Bold", 8.5)
    c.drawRightString(right, 25, f"{index+1:02d}    /    {len(SECTIONS):02d}")
    if index == 0:
        chart(c, w, left)


def main():
    TMP.mkdir(parents=True, exist_ok=True)
    OUT.parent.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    for _ in range(2):
        proc = subprocess.run(
            ["pdflatex", "-halt-on-error", "-interaction=nonstopmode",
             "-output-directory=" + str(TMP), "paper/mimic.tex"],
            text=True, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode:
            raise RuntimeError(proc.stdout[-2000:])
    if any(word in proc.stdout for word in ("Overfull", "undefined references", "Missing character")):
        raise RuntimeError("Check the TeX log before exporting")
    body = PdfReader(TMP / "mimic.pdf")
    assert len(body.pages) == len(SECTIONS)
    w, h = (float(value) for value in (body.pages[0].mediabox.width, body.pages[0].mediabox.height))
    layer = BytesIO()
    canvas = Canvas(layer, pagesize=(w, h), pageCompression=1, invariant=1)
    for i in range(len(body.pages)):
        furniture(canvas, i, w, h)
        canvas.showPage()
    canvas.save()
    overlay = PdfReader(layer)
    writer = PdfWriter()
    writer.clone_document_from_reader(body)
    for i, p in enumerate(writer.pages):
        p.merge_page(overlay.pages[i])
        p.compress_content_streams()
        writer.add_outline_item(title=SECTIONS[i], page_number=i)
    writer.add_metadata({"/Title": SECTIONS[0],
                         "/Publisher": "Finley Mynott",
                         "/ProjectLead": "Finley Mynott",
                         "/Version": "1.0.0",
                         "/Subject": "Exact frequencies, sharp endpoints and a concentration law",
                         "/Keywords": "digit functions, first hitting times, Lean 4"})
    writer.write(OUT)
    final = PdfReader(OUT)
    assert len(final.pages) == len(SECTIONS) == len(final.outline)
    assert len(final.pages[-1].get("/Annots", [])) >= 5
    print(f"Created {OUT.name} with {len(SECTIONS)} pages and bookmarks.")


if __name__ == "__main__":
    main()
