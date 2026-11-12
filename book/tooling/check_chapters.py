#!/usr/bin/env python3
"""Check the book sources before the reader is built.

The book has two halves, Part I on the Alpöge–Buckmaster proofs (libraries BoussinesqBlowup,
EulerBlowup, AffineCore) and Part II on the OpenAI proofs (Core, NavierStokes, Euler), between an
opening and a closing part. Every check below runs on both halves alike.

Errors (exit status 1):
- a chapter without front matter number, slug, title and summary, a slug that differs from the
  file name or from the chapter plan, or two chapters with one number;
- content/parts.json not covering every chapter exactly once, or a phase in content/_parts whose
  part is not the part of its chapter;
- a chapter link `#/chapter/<slug>/<anchor>` to no chapter, or to a heading, figure or details
  block the chapter does not have, and a "Figure N.M" whose chapter has fewer than M figures or
  whose link names another figure;
- a `[[Name]]` link that the last Lean run did not resolve: $BOOK_NAMES (one name per line), or
  else _build/lean/link-check.json, which tooling/collect_links.py writes from the built tree;
- an em or en dash in prose, captions or figure scripts (the en dash of the names Navier–Stokes
  and Alpöge–Buckmaster is allowed);
- a `lean` block whose first line is `-- from Module.Name` and whose remaining text does not
  appear verbatim (whitespace-normalized, doc comments optional) in that module's source in $BOOK_REPO;
- a citation `[@key]` missing from content/references.json, a figure image missing under
  content/assets, a GIF larger than 1.5 MB;
- plain-layer markup that is malformed: a `:::` container other than `::: plain` and
  `::: details Title`, a container inside another, an unclosed container or a stray `:::`; a
  glossary marker `{{cNN.key}}` with no entry in content/glossary/*.json, or one inside math, a
  heading, a code block, link text or a details title; a glossary key defined twice, not of the
  form cNN.key, or without a label and text.

Warnings: `lean` blocks without a `-- from` line (their text is not checked), filler words from
the spec's list, a GIF without a PNG still next to it, a figure script without a docstring, a
container without a blank line before its opening or after its closing line, a glossary entry no page uses.

Content inside `::: details` blocks is ordinary Markdown to every check here (Lean blocks,
citations, figures), as it is to tooling/collect_links.py.

Heading, figure and details anchors are computed here as the reader's data step computes them,
which checks the links again when it renders the chapters.

Usage: python3 tooling/check_chapters.py [--json report.json]
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import unicodedata
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = Path(os.environ.get("BOOK_REPO", Path(__file__).resolve().parents[1].parent))
CONTENT = ROOT / "content"
ASSETS = CONTENT / "assets"
GIF_LIMIT = 1_500_000
# The declaration names the [[links]] are checked against. $BOOK_NAMES is a list of names (one per
# line, name first, tab separated). Otherwise the last run of tooling/collect_links.py, which asks
# the built Lean tree about every linked name, left its answer in _build/lean/link-check.json.
_names_file = os.environ.get("BOOK_NAMES")
LINK_CHECK = ROOT / "_build" / "lean" / "link-check.json"
NAMES = ({line.rstrip("\n").split("\t")[0] for line in open(_names_file, encoding="utf-8")} - {""}
         if _names_file else set())
SHORT: dict[str, str] = {}
if not _names_file and LINK_CHECK.is_file():
    _resolved = json.loads(LINK_CHECK.read_text())
    NAMES = set(_resolved["found"])
    SHORT = dict(_resolved.get("short", {}))

SLUGS = {
    # Opening: both programs.
    0: "the-story-without-equations", 1: "what-is-proved", 2: "the-two-programs-compared",
    # Part I: the Alpöge–Buckmaster proofs.
    3: "how-buoyancy-grows-a-gradient", 4: "the-boussinesq-proof-in-one-pass",
    5: "one-stage-as-an-ordinary-differential-equation", 6: "certificates-checked-by-the-kernel",
    7: "a-layer-on-a-background", 8: "the-tower-as-one-system", 9: "climbing-the-staircase",
    10: "a-force-that-stays-smooth", 11: "reading-off-the-blowup", 12: "uniqueness-without-the-pressure",
    13: "the-analysis-underneath", 14: "swirl-plays-temperature", 15: "the-ring-tower",
    16: "into-three-dimensions", 17: "an-exactly-affine-core", 18: "letters-instead-of-numbers",
    # Part II: the OpenAI proofs.
    19: "the-physics-of-the-blowup", 20: "the-navier-stokes-proof-in-one-pass", 21: "the-leading-order-flow",
    22: "correcting-to-every-order", 23: "the-auxiliary-torus", 24: "oscillations-that-carry-momentum",
    25: "mean-corrections", 26: "closing-the-iteration", 27: "whole-space-and-torus-breakdown",
    28: "how-euler-amplifies", 29: "a-wave-packet-on-a-smooth-flow", 30: "amplification-and-transfer",
    31: "scales-and-iteration", 32: "the-limiting-datum",
    # Closing: the Lean proofs, the Comparator and the blowup ladder.
    33: "reading-the-lean-proof", 34: "the-blowup-ladder",
}
FILLER = ["actual", "actually", "genuine", "genuinely", "literal", "literally", "robust",
          "crucially", "note that", "it is worth", "in this chapter we will"]
# Names written with an en dash. Every caller removes them first (undash), so any dash left is an
# error.
DASHED_NAMES = ("Navier–Stokes", "Alpöge–Buckmaster")
DASH = re.compile(r"[—–]")


def undash(text: str) -> str:
    for name in DASHED_NAMES:
        text = text.replace(name, "")
    return text

CONTAINER_OPEN = re.compile(r"^ {0,3}:::[ \t]*([A-Za-z][\w-]*)(?:[ \t]+(.*?))?[ \t]*$")
CONTAINER_CLOSE = re.compile(r"^ {0,3}:::[ \t]*$")
CONTAINER_KINDS = {"plain", "details"}
MARKER = re.compile(r"\{\{([^{}\n]*)\}\}")
GLOSSARY_KEY = re.compile(r"^c\d{2}\.[a-z0-9][a-z0-9_.-]*$")
FENCE_OPEN = re.compile(r"^ {0,3}(`{3,}|~{3,})")

errors: list[str] = []
warnings: list[str] = []


def err(message: str) -> None:
    errors.append(message)


def warn(message: str) -> None:
    warnings.append(message)


def front_matter(text: str) -> tuple[dict, str, int]:
    match = re.match(r"^---\r?\n([\s\S]*?)\r?\n---\r?\n?", text)
    if not match:
        return {}, text, 0
    meta = {}
    for line in match.group(1).splitlines():
        pair = re.match(r"^([A-Za-z_][\w-]*):\s*(.*)$", line)
        if pair:
            meta[pair.group(1)] = pair.group(2).strip().strip("\"'")
    return meta, text[match.end():], match.group(0).count("\n")


def normalize(text: str) -> str:
    return " ".join(unicodedata.normalize("NFC", text).split())


def strip_doc_comments(text: str) -> str:
    """Drop `/-- ... -/` doc comments, so that a quote may leave out the documentation of the code it shows."""
    return re.sub(r"/--.*?-/", " ", text, flags=re.S)


_sources: dict[str, str | None] = {}
_bare_sources: dict[str, str | None] = {}


def module_source(module: str) -> str | None:
    if module not in _sources:
        rel = module.replace(".", "/") + ".lean"
        path = REPO / rel
        raw = path.read_text() if path.is_file() else None
        _sources[module] = normalize(raw) if raw is not None else None
        _bare_sources[module] = normalize(strip_doc_comments(raw)) if raw is not None else None
    return _sources[module]


def check_dashes(where: str, text: str) -> None:
    for number, line in enumerate(text.splitlines(), 1):
        if DASH.search(undash(line)):
            err(f"{where}:{number}: em or en dash: {line.strip()[:100]}")


def strip_code(text: str) -> str:
    """Prose only: drop fenced blocks, inline code and math, where words are not prose."""
    text = re.sub(r"^(```|~~~)[\s\S]*?^\1", "", text, flags=re.M)
    text = re.sub(r"\$\$[\s\S]*?\$\$", "", text)
    text = re.sub(r"`[^`\n]*`|\$[^$\n]*\$|\[\[[^\]]*\]\]|\{\{[^{}\n]*\}\}", "", text)
    return text


def load_glossary() -> dict[str, dict]:
    """Merge content/glossary/*.json; report duplicate, malformed and dashed entries."""
    merged: dict[str, dict] = {}
    for file in sorted((CONTENT / "glossary").glob("*.json")):
        where = str(file.relative_to(ROOT))
        try:
            entries = json.loads(file.read_text())
        except json.JSONDecodeError as error:
            err(f"{where}: not valid JSON ({error})")
            continue
        if not isinstance(entries, dict):
            err(f"{where}: expected an object of glossary entries")
            continue
        for key, entry in entries.items():
            if key.startswith("_"):
                continue
            if not GLOSSARY_KEY.match(key):
                err(f"{where}: glossary key {key!r} is not cNN.key (lowercase ascii)")
            if not isinstance(entry, dict) or not str(entry.get("label", "")).strip() \
                    or not str(entry.get("text", "")).strip():
                err(f"{where}: glossary entry {key} needs a non-empty label and text")
                continue
            if key in merged:
                err(f"{where}: glossary key {key} is also defined in {merged[key]['file']}")
                continue
            for field in ("label", "text"):
                value = str(entry[field])
                if DASH.search(undash(value)):
                    err(f"{where}: {key}.{field}: em or en dash: {value[:100]}")
                if MARKER.search(value):
                    err(f"{where}: {key}.{field}: glossary text cannot hold another marker")
                if value.count("$") % 2:
                    err(f"{where}: {key}.{field}: unbalanced $ in {value[:100]}")
            merged[key] = {"label": entry["label"], "text": entry["text"], "file": where}
    return merged


def math_spans(line: str) -> list[tuple[int, int]]:
    """Character ranges of $...$ and $$...$$ on one line, after blanking inline code."""
    blanked = re.sub(r"`[^`]*`", lambda match: " " * len(match.group(0)), line)
    return [match.span() for match in re.finditer(r"\$\$.*?\$\$|\$[^$]+\$", blanked)]


def check_markup(where: str, text: str, offset: int, glossary: dict, used: set[str]) -> None:
    """The plain-layer markup: `:::` containers and `{{cNN.key}}` glossary markers."""
    lines = text.splitlines()
    fence: str | None = None
    display = False
    container: tuple[str, int] | None = None
    for index, line in enumerate(lines):
        number = index + 1 + offset
        opener = FENCE_OPEN.match(line)
        if fence is not None:
            if opener and opener.group(1)[0] == fence[0] and len(opener.group(1)) >= len(fence) \
                    and not line.strip()[len(opener.group(1)):].strip():
                fence = None
            elif MARKER.search(line):
                err(f"{where}:{number}: glossary marker inside a code block")
            continue
        if opener:
            fence = opener.group(1)
            continue
        close = CONTAINER_CLOSE.match(line)
        start = CONTAINER_OPEN.match(line)
        # A container is a block of its own: a blank line before its opening line and after its
        # closing line (the inside may start and end without one).
        if start and index > 0 and lines[index - 1].strip():
            warn(f"{where}:{number}: `::: {start.group(1)}` needs a blank line before it")
        if close and index + 1 < len(lines) and lines[index + 1].strip():
            warn(f"{where}:{number}: closing `:::` needs a blank line after it")
        if close:
            if container is None:
                err(f"{where}:{number}: `:::` closes no container")
            container = None
            continue
        if start:
            kind, title = start.group(1), (start.group(2) or "").strip()
            if kind not in CONTAINER_KINDS:
                err(f"{where}:{number}: unknown container `::: {kind}` (only plain and details)")
            elif kind == "details" and not title:
                err(f"{where}:{number}: `::: details` needs a title")
            elif kind == "plain" and title:
                err(f"{where}:{number}: `::: plain` takes no title")
            if MARKER.search(title):
                err(f"{where}:{number}: glossary marker in a details title")
            if container is not None:
                err(f"{where}:{number}: `::: {kind}` inside the `::: {container[0]}` opened at line "
                    f"{container[1]} (containers do not nest)")
            container = (kind, number)
            continue
        if line.lstrip().startswith(":::"):
            err(f"{where}:{number}: malformed container line: {line.strip()[:60]}")
        was_display = display
        if line.count("$$") % 2:
            display = not display
        markers = list(MARKER.finditer(line))
        if not markers:
            continue
        if was_display and display:
            err(f"{where}:{number}: glossary marker inside display math")
            continue
        if re.match(r"^ {0,3}#{1,6}\s", line):
            err(f"{where}:{number}: glossary marker in a heading")
        spans = math_spans(line)
        links = [match.span(1) for match in re.finditer(r"\[([^\[\]]*)\]\(", line)]
        links += [match.span() for match in re.finditer(r"\[\[[^\]]*\]\]", line)]
        code = [match.span() for match in re.finditer(r"`[^`]*`", line)]
        for marker in markers:
            key = marker.group(1).strip()
            position = marker.start()
            if any(a <= position < b for a, b in code):
                continue
            if any(a <= position < b for a, b in spans):
                err(f"{where}:{number}: glossary marker {{{{{key}}}}} inside math")
                continue
            if any(a <= position < b for a, b in links):
                err(f"{where}:{number}: glossary marker {{{{{key}}}}} inside link text")
            if not GLOSSARY_KEY.match(key):
                err(f"{where}:{number}: glossary marker {{{{{key}}}}} is not of the form cNN.key")
            elif key not in glossary:
                err(f"{where}:{number}: glossary marker {{{{{key}}}}} has no entry in content/glossary")
            else:
                used.add(key)
    if container is not None:
        err(f"{where}:{container[1]}: `::: {container[0]}` is never closed")


def check_markdown(file: Path, references: set[str], glossary: dict, used: set[str]) -> None:
    where = str(file.relative_to(ROOT))
    text = file.read_text()
    _, body, offset = front_matter(text)
    check_markup(where, body, offset, glossary, used)
    check_dashes(where, text)
    prose = strip_code(text)
    for word in FILLER:
        for match in re.finditer(rf"\b{re.escape(word)}\b", prose, flags=re.I):
            line = prose[:match.start()].count("\n") + 1
            warn(f"{where}: filler word {word!r} (near prose line {line})")
    # Citations and declaration links are markup of the prose, not of code blocks.
    outside = re.sub(r"^(```|~~~)[\s\S]*?^\1", "", text, flags=re.M)
    for key in re.findall(r"\[@([A-Za-z0-9_:.-]+)\]", outside):
        if key not in references:
            err(f"{where}: citation [@{key}] is not in content/references.json")
    if NAMES:
        for name in re.findall(r"\[\[([^\]|\n]+)(?:\|[^\]\n]*)?\]\]", outside):
            name = name.strip()
            if name in NAMES:
                continue
            if name in SHORT:
                warn(f"{where}: [[{name}]] is written without its namespace; it resolves to {SHORT[name]}")
            else:
                err(f"{where}: [[{name}]] is not a declaration of the built tree"
                    + ("" if _names_file else " (or tooling/collect_links.py has not run since it was added)"))
    for src in re.findall(r"!\[[^\]]*\]\(([^)\s]+)", text):
        if not src.startswith("assets/") or not (ASSETS / src[len("assets/"):]).is_file():
            err(f"{where}: figure {src} not found under content/assets")
    # Lean blocks.
    for match in re.finditer(r"^```lean[^\n]*\n([\s\S]*?)^```", text, flags=re.M):
        block = match.group(1)
        line = text[:match.start()].count("\n") + 1
        first, _, rest = block.partition("\n")
        origin = re.match(r"^\s*--\s*from\s+([A-Za-z0-9_.'«»]+)\s*$", first)
        if not origin:
            warn(f"{where}:{line}: lean block has no `-- from Module` line; its text is not checked")
            continue
        module = origin.group(1)
        source = module_source(module)
        if source is None:
            err(f"{where}:{line}: `-- from {module}`: no such module in {REPO}")
            continue
        body = normalize(rest)
        # A block may elide parts of a statement with a line holding only `...` or `…`.
        pieces = [normalize(piece) for piece in re.split(r"^\s*(?:\.\.\.|…)\s*$", rest, flags=re.M)]
        bare = _bare_sources[module] or ""
        missing = [piece for piece in pieces
                   if piece and piece not in source and normalize(strip_doc_comments(piece)) not in bare]
        if body and missing:
            err(f"{where}:{line}: lean block does not appear verbatim in {module}: "
                f"{missing[0][:90]}")


def slugify(text: str) -> str:
    """The reader's slugify (reader/scripts/build-data.mjs)."""
    text = unicodedata.normalize("NFKD", text.lower())
    text = re.sub(r"[^\w\s-]", "", text, flags=re.ASCII).strip()
    text = re.sub(r"[\s_]+", "-", text)
    return re.sub(r"-+", "-", text) or "section"


def heading_text(line: str) -> str:
    """The text and inline code of a heading, as the reader's heading_ids rule joins them."""
    text = re.sub(r"^ {0,3}#{1,6}\s+", "", line).rstrip()
    text = re.sub(r"\s+#+\s*$", "", text)
    text = re.sub(r"\$\$.*?\$\$|\$[^$]+\$", "", text)
    text = re.sub(r"\[\[[^\]]*\]\]|\[@[^\]]*\]|\{\{[^{}]*\}\}", "", text)
    text = re.sub(r"!?\[([^\]]*)\]\([^)]*\)", r"\1", text)
    text = re.sub(r"\*\*|\*|__|`", "", text)
    return re.sub(r"\\(.)", r"\1", text)


FIGURE_LINE = re.compile(r"^!\[[^\]]*\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)\s*$")


def anchors_of(text: str) -> tuple[set[str], list[str]]:
    """Every id the reader gives a page (headings, figures, details blocks), and its figures in order."""
    ids: set[str] = set()
    figures: list[str] = []
    seen: dict[str, int] = {}

    def add(stem: str) -> str:
        count = seen.get(stem, 0) + 1
        seen[stem] = count
        anchor = stem if count == 1 else f"{stem}-{count}"
        ids.add(anchor)
        return anchor

    _, body, _ = front_matter(text)
    fence = None
    lines = body.splitlines()
    first = next((line for line in lines if line.strip()), "")
    for index, line in enumerate(lines):
        opener = FENCE_OPEN.match(line)
        if fence is not None:
            if opener and opener.group(1)[0] == fence[0] and len(opener.group(1)) >= len(fence):
                fence = None
            continue
        if opener:
            fence = opener.group(1)
            continue
        if re.match(r"^ {0,3}#{1,6}\s", line):
            # The reader drops a leading level-one title.
            if line is first and re.match(r"^ {0,3}#\s", line):
                continue
            add(slugify(heading_text(line)))
            continue
        figure = FIGURE_LINE.match(line)
        if figure and (index == 0 or not lines[index - 1].strip()):
            figures.append(add("figure-" + slugify(Path(figure.group(1)).stem)))
            continue
        start = CONTAINER_OPEN.match(line)
        if start and start.group(1) == "details" and start.group(2):
            title = re.sub(r"\$([^$]*)\$", r"\1", start.group(2).strip())
            add("details-" + slugify(title))
    return ids, figures


CHAPTER_LINK = re.compile(r"\]\(#/chapter/([^)/#\s]+)(?:/([^)\s]+))?\)")
FIGURE_MENTION = re.compile(r"\bFigures? (\d+\.\d+(?:(?:, | and | to | or )\d+\.\d+)*)")
FIGURE_LINK = re.compile(r"\[Figure (\d+)\.(\d+)\]\(#/chapter/([^)/#\s]+)/([^)\s]+)\)")


def check_links(pages: dict[str, str], numbers: dict[str, int]) -> None:
    """Chapter links, their anchors, and the figure numbers written in the prose."""
    from urllib.parse import unquote
    anchors = {slug: anchors_of(text) for slug, text in pages.items() if slug != "landing"}
    by_number = {numbers[slug]: slug for slug in anchors}
    for slug, text in pages.items():
        where = "content/landing.md" if slug == "landing" else f"chapter {slug}"
        outside = re.sub(r"^(```|~~~)[\s\S]*?^\1", "", text, flags=re.M)
        for target, anchor in CHAPTER_LINK.findall(outside):
            if target not in anchors:
                err(f"{where}: link #/chapter/{target} names no chapter")
            elif anchor and unquote(anchor) not in anchors[target][0]:
                err(f"{where}: link #/chapter/{target}/{anchor} names no heading, figure or details block")
        prose = strip_code(text)
        for match in FIGURE_MENTION.finditer(prose):
            for label in re.findall(r"\d+\.\d+", match.group(1)):
                chapter, ordinal = (int(part) for part in label.split("."))
                figures = anchors[by_number[chapter]][1] if chapter in by_number else None
                if figures is None or ordinal > len(figures):
                    err(f"{where}: Figure {label} does not exist")
        for chapter, ordinal, target, anchor in FIGURE_LINK.findall(outside):
            chapter, ordinal = int(chapter), int(ordinal)
            if target in anchors and numbers.get(target) != chapter:
                err(f"{where}: Figure {chapter}.{ordinal} links to chapter {numbers.get(target)} ({target})")
            elif target in anchors:
                figures = anchors[target][1]
                if ordinal > len(figures) or figures[ordinal - 1] != unquote(anchor):
                    actual = figures.index(unquote(anchor)) + 1 if unquote(anchor) in figures else None
                    err(f"{where}: [Figure {chapter}.{ordinal}] links to {anchor}, which is "
                        + (f"Figure {chapter}.{actual}" if actual else "not a figure of that chapter"))


def check_parts(numbers: dict[str, int]) -> None:
    """content/parts.json covers every chapter once, and each phase sits in its chapter's part."""
    file = CONTENT / "parts.json"
    if not file.is_file():
        err("content/parts.json is missing")
        return
    parts = json.loads(file.read_text())["parts"]
    for number in sorted(numbers.values()):
        owners = [part["id"] for part in parts if part["first"] <= number <= part["last"]]
        if len(owners) != 1:
            err(f"content/parts.json: chapter {number} is in {len(owners)} parts")
    part_of = {slug: next((part["id"] for part in parts if part["first"] <= number <= part["last"]), None)
               for slug, number in numbers.items()}
    for path in sorted((CONTENT / "_parts").glob("phases-*.json")):
        loaded = json.loads(path.read_text())
        for phase in loaded if isinstance(loaded, list) else [loaded]:
            chapter = phase.get("chapter")
            if chapter not in part_of:
                err(f"{path.relative_to(ROOT)}: phase {phase.get('id')} names no chapter ({chapter})")
            elif phase.get("part") != part_of[chapter]:
                err(f"{path.relative_to(ROOT)}: phase {phase.get('id')} has part {phase.get('part')!r}, "
                    f"but its chapter is in {part_of[chapter]!r}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()

    parsed = json.loads((CONTENT / "references.json").read_text())
    references_list = parsed if isinstance(parsed, list) else parsed.get("references", [])
    # Chapter drafts keep their new references in content/_parts until they are merged.
    for part in sorted((CONTENT / "_parts").glob("refs-*.json")):
        try:
            extra = json.loads(part.read_text())
        except json.JSONDecodeError as error:
            err(f"{part.relative_to(ROOT)}: not valid JSON: {error}")
            continue
        extra = extra if isinstance(extra, list) else extra.get("references", [])
        for entry in extra:
            if not isinstance(entry, dict) or not entry.get("key"):
                err(f"{part.relative_to(ROOT)}: entry without a key: {str(entry)[:80]}")
        references_list = references_list + [e for e in extra if isinstance(e, dict) and e.get("key")]
    references = {str(entry["key"]) for entry in references_list}
    # The merged file and the parts repeat entries; warn once per key.
    for entry in {str(e["key"]): e for e in references_list}.values():
        for field in ("title", "authors", "venue"):
            if DASH.search(undash(str(entry.get(field, "")))):
                warn(f"references.json: {entry['key']}.{field} contains a dash (kept as published)")

    glossary = load_glossary()
    used: set[str] = set()
    numbers: dict[int, str] = {}
    pages: dict[str, str] = {}
    slug_numbers: dict[str, int] = {}
    for file in sorted((CONTENT / "chapters").glob("*.md")):
        meta, _, _ = front_matter(file.read_text())
        where = str(file.relative_to(ROOT))
        for key in ("number", "slug", "title", "summary"):
            if not meta.get(key):
                err(f"{where}: front matter has no {key}")
        try:
            number = int(meta.get("number") or file.stem[:2])
        except ValueError:
            err(f"{where}: number is not an integer")
            continue
        if number in numbers:
            err(f"{where}: chapter number {number} is also used by {numbers[number]}")
        numbers[number] = where
        slug = meta.get("slug", "")
        if file.stem != f"{number:02d}-{slug}":
            err(f"{where}: file name should be {number:02d}-{slug}.md")
        if SLUGS.get(number) and slug != SLUGS[number]:
            err(f"{where}: slug {slug!r} differs from the spec's {SLUGS[number]!r}")
        check_markdown(file, references, glossary, used)
        pages[slug] = file.read_text()
        slug_numbers[slug] = number
    if (CONTENT / "landing.md").is_file():
        check_markdown(CONTENT / "landing.md", references, glossary, used)
        pages["landing"] = (CONTENT / "landing.md").read_text()
    else:
        err("content/landing.md is missing")
    check_links(pages, slug_numbers)
    check_parts(slug_numbers)
    if not NAMES:
        warn("[[links]] were not checked against the Lean tree: run tooling/collect_links.py, or set BOOK_NAMES")
    for key in sorted(set(glossary) - used):
        warn(f"{glossary[key]['file']}: glossary entry {key} is not used by any page")

    for gif in sorted(ASSETS.glob("*.gif")):
        size = gif.stat().st_size
        if size > GIF_LIMIT:
            err(f"assets/{gif.name}: {size / 1e6:.2f} MB, over the 1.5 MB limit")
        if not gif.with_suffix(".png").is_file():
            warn(f"assets/{gif.name}: no PNG still {gif.stem}.png")
    for script in sorted((ASSETS / "figures").glob("ch*_*.py")):
        text = script.read_text()
        check_dashes(str(script.relative_to(ROOT)), text)
        if not re.match(r'^(#![^\n]*\n)?\s*("""|\'\'\')', text):
            warn(f"{script.relative_to(ROOT)}: no module docstring naming the equation or declaration")
    total = sum(path.stat().st_size for path in ASSETS.rglob("*") if path.is_file())
    if total > 200_000_000:
        err(f"content/assets holds {total / 1e6:.0f} MB, over the 200 MB budget")

    for message in warnings:
        print(f"warning: {message}")
    for message in errors:
        print(f"error: {message}")
    print(f"check_chapters: {len(numbers)} chapters, {len(errors)} errors, {len(warnings)} warnings")
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps({"errors": errors, "warnings": warnings}, indent=2) + "\n")
    if errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
