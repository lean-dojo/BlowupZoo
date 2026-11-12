"""Read Lean 4 import headers, including module-system visibility and phase flags.

Only ordinary comments are whitespace: declaration/module doc comments end the header. This
reader does not scan later commands, strings or proofs, and does not validate the remaining file.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Import:
    module: str
    public: bool = False
    meta: bool = False
    all: bool = False


@dataclass(frozen=True)
class Header:
    is_module: bool
    imports: tuple[Import, ...]


def _first(c: str) -> bool:
    """Lean 4.35's identifier alphabet (Init.Meta.Defs.isIdFirst)."""
    n = ord(c)
    return (c == "_" or "A" <= c <= "Z" or "a" <= c <= "z" or
            0x3B1 <= n <= 0x3C9 and n != 0x3BB or
            0x391 <= n <= 0x3A9 and n not in (0x3A0, 0x3A3) or
            any(lo <= n <= hi for lo, hi in ((0x3CA, 0x3FB), (0x1F00, 0x1FFE),
                (0x2100, 0x214F), (0x1D49C, 0x1D59F), (0x100, 0x17F))) or
            0xC0 <= n <= 0xFF and n not in (0xD7, 0xF7))


def _rest(c: str) -> bool:
    n = ord(c)
    return (_first(c) or "0" <= c <= "9" or c in "'!?" or n == 0x2C7C or
            any(lo <= n <= hi for lo, hi in ((0x2080, 0x2089), (0x2090, 0x209C),
                                           (0x1D62, 0x1D6A))))


class _Tokens:
    def __init__(self, text: str):
        self.text, self.pos = text, 0

    def next(self) -> tuple[str, bool]:
        """Return an identifier and whether it is an unquoted keyword spelling."""
        s = self.text
        while self.pos < len(s):
            i = self.pos
            if s[i] in "\t\r":
                raise ValueError("Tabs/carriage returns are invalid in a Lean header")
            if s[i] in " \n":
                self.pos += 1
            elif s.startswith("--", i):
                end = s.find("\n", i)
                self.pos = len(s) if end < 0 else end + 1
            elif s.startswith("/-", i) and not s.startswith(("/--", "/-!"), i):
                self.pos += 2
                depth = 1
                while self.pos < len(s) and depth:
                    if s.startswith("/-", self.pos):
                        depth += 1
                        self.pos += 2
                    elif s.startswith("-/", self.pos):
                        depth -= 1
                        self.pos += 2
                    else:
                        self.pos += 1
                if depth:
                    raise ValueError("Unclosed comment in a Lean header")
            else:
                break
        start, parts = self.pos, []
        while self.pos < len(s):
            i = self.pos
            if s[i] == "«":
                end = s.find("»", i + 1)
                if end < 0:
                    raise ValueError("Unclosed quoted identifier in a Lean header")
                part = s[i + 1:end]
                parts.append(part if part and _first(part[0]) and all(map(_rest, part[1:]))
                             else "«" + part + "»")
                self.pos = end + 1
            elif _first(s[i]):
                self.pos += 1
                while self.pos < len(s) and _rest(s[self.pos]):
                    self.pos += 1
                parts.append(s[i:self.pos])
            else:
                if parts:
                    raise ValueError("Missing identifier after a module-name dot")
                return "", False
            if self.pos == len(s) or s[self.pos] != ".":
                break
            self.pos += 1
            if self.pos == len(s):
                raise ValueError("Trailing dot in a module name")
        value = ".".join(parts)
        return value, bool(value) and s[start:self.pos] == value


def parse_header(text: str) -> Header:
    """Read `[module] [prelude] ([public] [meta] import [all] Name)*`.

    `import all` requests private data; `private import` is not Lean 4.35 header syntax.
    Import order and duplicates are retained. Malformed recognized imports fail closed.
    """
    tokens = _Tokens(text)
    word, bare = tokens.next()
    modern = bare and word == "module"
    if modern:
        word, bare = tokens.next()
    if bare and word == "prelude":
        word, bare = tokens.next()
    imports = []
    while word:
        public = bare and word == "public"
        if public:
            word, bare = tokens.next()
        meta = bare and word == "meta"
        if meta:
            word, bare = tokens.next()
        if not bare or word != "import":
            break
        word, bare = tokens.next()
        private_data = bare and word == "all"
        if private_data:
            word, bare = tokens.next()
        if not word or bare and word in {"module", "prelude", "public", "meta", "import",
                                        "all", "private", "def", "theorem", "by"}:
            raise ValueError("Missing module name after import")
        if (public or meta or private_data) and not modern:
            raise ValueError("Import flags require a module header")
        if public and private_data:
            raise ValueError("Lean forbids public import all; use two separate imports")
        imports.append(Import(word, public, meta, private_data))
        word, bare = tokens.next()
    return Header(modern, tuple(imports))


def header_imports(path: Path) -> list[str]:
    """Return the ordered module names imported by a source file's header."""
    return [entry.module for entry in parse_header(path.read_bytes().decode("utf-8")).imports]
