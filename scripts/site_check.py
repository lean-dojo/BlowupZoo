#!/usr/bin/env python3
"""Site check: is docs/ complete and self-contained on a static host?

  python3 scripts/site_check.py --repo .                 check docs/ and its source links
  python3 scripts/site_check.py --repo . --fragments     also check the #id targets
  python3 scripts/site_check.py --docs DIR               check another copy, links by form only
  python3 scripts/site_check.py --repo . --json OUT      also write the whole result as JSON

GitHub Pages serves docs/ as it stands. Nothing is built on the host, so every file a page needs
must be in the folder, and every source link must point at something that exists. The script
reads the files and reports what a static host would get wrong. It runs no page code and needs no
network. The exit status is 1 if a check fails.

The checks:

* local references. Every relative `href`, `src`, `srcset`, `poster` and `data-*` path of the
  HTML and SVG files, every `url(...)` and `@import` of the style sheets, and every asset path
  that a page script or a JSON data file names, resolves to a file inside docs/. A path that
  starts with `/` or climbs out of docs/ fails, because the site is served from a subfolder. In
  a script, a module path (`import ... from "./x.js"`, `new URL("./x", import.meta.url)`) is
  relative to the script. Any other path is relative to the page, as for `fetch`, so it is tried
  against each page that loads the script. A string of a script or of a data file counts as a
  path only if its first step exists; a figure with `data-proof-map="x"` and no `data-graph`
  needs assets/proof-maps/x.json. With --fragments, `page.html#id` and `#id` name an `id` that
  exists;
* resources from other hosts. A script, style sheet, image or font loaded from another host
  fails. Plain links to other hosts are fine, and the hosts are listed;
* machine traces. No file names an absolute path of a build machine (a build or network mount, a
  home directory), `localhost`, `127.0.0.1` or a `file:` URL. The streams of a PDF and the
  members of a zip archive are read too;
* recorded digests. A JSON entry with `file` and `sha256` matches the file it names, and a
  top-level `contentDigestSha256` matches its own file;
* source links. Every link to one of the source repositories is the bare repository URL, or a
  `blob/main` or `tree/main` link. With the checkouts (--repo, --leanpde, --symlean) the linked
  path exists and a line anchor lies inside the file. A link that a script builds from a
  revision field is noted (the module maps have such a fallback for a node without its own
  link); --strict-template-links makes it a failure.

A folder that holds its own licence file (LICENSE, COPYING) is taken for third-party code. Its
files must exist where they are referenced, but they are not searched for machine traces or
asset paths.

--leanpde and --symlean default to .lake/packages/LeanPDE and .lake/packages/SymLean under
--repo, when those exist. Where docs/ is tracked by git only its tracked files count, since only
those reach the host; a reference to an untracked file fails. --unreferenced lists the files that
nothing in the site refers to.

The script cannot run the page scripts, so it cannot see a path that a script computes at view
time from parts, and it does not load any page in a browser.
"""

import argparse
import hashlib
import json
import os
import posixpath
import re
import subprocess
import sys
import zipfile
import zlib
from collections import Counter, defaultdict
from html.parser import HTMLParser
from urllib.parse import unquote

BRANCH = "main"

# Repositories the site links into: slug -> name of the command line option.
SOURCE_REPOSITORIES = {
    "Robertboy18/BlowupZoo": "repo",
    "Robertboy18/PDEAtlas": "leanpde",
    "Robertboy18/SymLean": "symlean",
}
# Former names that must no longer be linked.
FORMER_REPOSITORIES = {"Robertboy18/fluid-blowup": "Robertboy18/BlowupZoo"}

TEXT_SUFFIXES = (".html", ".htm", ".css", ".js", ".mjs", ".json", ".svg", ".txt", ".md",
                 ".xml", ".csv", ".map", ".webmanifest")
ASSET_SUFFIXES = TEXT_SUFFIXES + (".png", ".gif", ".webp", ".jpg", ".jpeg", ".ico", ".pdf",
                                  ".woff", ".woff2", ".ttf", ".otf", ".zip", ".wasm")

MACHINE_TRACES = (
    # mounts and home directories; the names are split so that this file does not match itself
    ("machine path", re.compile(r"(?<![\w.~-])/(?:" + "mnt" + r"/build|" + "e" + r"fs)(?![\w-])"
                                r"|(?<![\w.~-])/(?:home|Users)/[\w.-]+")),
    ("local host", re.compile(r"\blocalhost\b|\b127\.0\.0\.1\b")),
    ("file URL", re.compile(r"\bfile:/")),
)

GITHUB_LINK = re.compile(
    r"(?:https?:)?//(?:www\.)?(?P<host>github\.com|raw\.githubusercontent\.com|"
    r"codeload\.github\.com)/(?P<slug>"
    + "|".join(re.escape(slug) for slug in sorted(
        list(SOURCE_REPOSITORIES) + list(FORMER_REPOSITORIES), key=len, reverse=True))
    + r")(?:\.git\b)?(?![A-Za-z0-9_-])(?!\.[A-Za-z0-9])"
    r"(?P<tail>(?:/[^\s\"'<>()\\#?`]*)?)(?:\?[^\s\"'<>()\\#`]*)?(?P<fragment>#[^\s\"'<>()\\`]*)?")
LINE_ANCHOR = re.compile(r"#L(\d+)(?:C\d+)?(?:-L(\d+)(?:C\d+)?)?$")
ANY_URL = re.compile(r"https?://([A-Za-z0-9.-]+\.[A-Za-z]{2,})(?::\d+)?")
CSS_URL = re.compile(r"url\(\s*(['\"]?)([^'\")]*)\1\s*\)|@import\s+(['\"])([^'\"]+)\3")
SCRIPT_LITERAL = re.compile(r"(['\"`])((?:\.{1,2}/)*[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*/?)\1")
PATH_VALUE = re.compile(r"(?:\.{1,2}/)*[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*/?$")
SCHEME = re.compile(r"[A-Za-z][A-Za-z0-9+.-]*:")
# Paths a module resolves against its own location, not against the page.
MODULE_PATH = re.compile(
    r"(?:\bfrom|\bimport)\s*\(?\s*(['\"])(\.{1,2}/[^'\"]+)\1"
    r"|new\s+URL\(\s*(['\"])(\.{1,2}/[^'\"]+)\3\s*,\s*import\.meta\.url")

LOADING_TAGS = {"script", "img", "iframe", "source", "video", "audio", "embed", "object",
                "image", "use", "track", "input"}
LOADING_RELATIONS = {"stylesheet", "icon", "preload", "modulepreload", "manifest", "prefetch",
                     "apple-touch-icon", "mask-icon"}


def git_files(directory):
    """Tracked files below `directory`, or None when it is not tracked by git."""
    try:
        proc = subprocess.run(("git", "-C", directory, "ls-files", "-z"), stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL,
                              env=dict(os.environ, GIT_OPTIONAL_LOCKS="0"))
    except OSError:
        return None
    if proc.returncode != 0:
        return None
    names = [n for n in proc.stdout.decode("utf-8", "surrogateescape").split("\0") if n]
    return names or None


def disk_files(directory):
    names = []
    for base, dirs, files in os.walk(directory):
        dirs[:] = sorted(d for d in dirs if d not in (".git", ".lake"))
        for name in sorted(files):
            names.append(os.path.relpath(os.path.join(base, name), directory).replace(os.sep, "/"))
    return names


def line_count(data):
    """Lines as the repository host numbers them."""
    return data.count(b"\n") + (1 if data and not data.endswith(b"\n") else 0)


class Checkout:
    """The files of one source repository."""

    def __init__(self, root):
        self.root = os.path.abspath(root)
        tracked = git_files(self.root)
        names = tracked if tracked is not None else disk_files(self.root)
        self.listing = "tracked files" if tracked is not None else "files on disk"
        self.files = set(n for n in names if os.path.isfile(os.path.join(self.root, n)))
        self.dirs = set()
        for name in self.files:
            parts = name.split("/")
            for i in range(1, len(parts)):
                self.dirs.add("/".join(parts[:i]))
        self._lines = {}

    def lines(self, path):
        if path not in self._lines:
            with open(os.path.join(self.root, path), "rb") as handle:
                self._lines[path] = line_count(handle.read())
        return self._lines[path]


class Markup(HTMLParser):
    """Collect the references, ids and inline styles of an HTML or SVG file."""

    def __init__(self):
        HTMLParser.__init__(self, convert_charrefs=True)
        self.references = []   # (line, tag, attribute, value, loads)
        self.ids = set()
        self.styles = []       # (line, text)
        self.proof_maps = []   # (line, name) of figures that rely on the default data path
        self.base = None
        self._style = False

    def handle_starttag(self, tag, attrs):
        line = self.getpos()[0]
        values = dict((name, value or "") for name, value in attrs)
        if "id" in values:
            self.ids.add(values["id"])
        if tag == "a" and "name" in values:
            self.ids.add(values["name"])
        if tag == "style":
            self._style = True
        if tag == "base" and "href" in values:
            self.base = values["href"]
        if "data-proof-map" in values and not values.get("data-graph"):
            self.proof_maps.append((line, values["data-proof-map"]))
        relations = set(values.get("rel", "").lower().split())
        for name, value in values.items():
            value = value.strip()
            if not value:
                continue
            if name in ("href", "src", "poster", "xlink:href") or (name == "data" and tag == "object"):
                loads = tag in LOADING_TAGS or (tag == "link" and bool(relations & LOADING_RELATIONS))
                self.references.append((line, tag, name, value, loads))
            elif name == "srcset":
                for part in value.split(","):
                    if part.strip():
                        self.references.append((line, tag, name, part.split()[0], True))
            elif name == "style":
                self.styles.append((line, value))
            elif name.startswith("data-") and PATH_VALUE.match(value) and "/" in value.strip("/"):
                self.references.append((line, tag, name, value, None))

    def handle_startendtag(self, tag, attrs):
        self.handle_starttag(tag, attrs)

    def handle_endtag(self, tag):
        if tag == "style":
            self._style = False

    def handle_data(self, data):
        if self._style:
            self.styles.append((self.getpos()[0], data))


class Site:
    def __init__(self, docs, checkouts, options):
        self.root = os.path.abspath(docs)
        self.checkouts = checkouts
        self.options = options
        tracked = git_files(self.root)
        on_disk = set(disk_files(self.root))
        if tracked is not None:
            self.listing = "tracked files"
            self.files = set(n for n in tracked if n in on_disk)
            self.untracked = on_disk - set(tracked)
        else:
            self.listing = "files on disk"
            self.files = on_disk
            self.untracked = set()
        self.dirs = {""}
        for name in self.files:
            parts = name.split("/")
            for i in range(1, len(parts)):
                self.dirs.add("/".join(parts[:i]))
        # A folder with its own licence file holds third-party code: its internals
        # are not searched for machine traces or asset paths.
        self.vendored = sorted(set(
            posixpath.dirname(name) + "/" for name in self.files
            if posixpath.dirname(name) and re.match(r"(LICEN[CS]E|COPYING)([.-].*)?$",
                                                     posixpath.basename(name), re.I)))
        self.failures = defaultdict(list)
        self.hosts = defaultdict(Counter)
        self.referenced = set()
        self.ids = {}
        self.fragments = []       # (source, line, target page, id)
        self.page_scripts = defaultdict(set)   # script -> pages that load it
        self.counts = Counter()
        self._data = {}

    # -- helpers -------------------------------------------------------

    def read(self, name):
        if name not in self._data:
            with open(os.path.join(self.root, name), "rb") as handle:
                self._data[name] = handle.read()
        return self._data[name]

    def text(self, name):
        return self.read(name).decode("utf-8", "replace")

    def fail(self, section, message):
        self.failures[section].append(message)

    def is_vendored(self, name):
        return any(name.startswith(folder) for folder in self.vendored)

    def exists(self, path):
        """The file a relative URL path stands for, or None."""
        if path in self.files:
            return path
        if path in self.dirs:
            index = posixpath.join(path, "index.html") if path else "index.html"
            return index if index in self.files else None
        return None

    def reference(self, source, line, value, what, loads=False, base=None, folder_ok=False):
        """Check one reference found in `source`; return the file it resolves to.

        `base` is the folder the path is relative to (default: the folder of
        `source`).  With `folder_ok` the path may name a folder of the site,
        as a script does when it builds file names below it.
        """
        where = "%s:%s" % (source, line) if line else source
        value = value.strip()
        if not value or value.startswith("#"):
            if value.startswith("#") and len(value) > 1 and source.endswith((".html", ".htm")):
                self.fragments.append((source, line, source, unquote(value[1:])))
            return None
        if value.startswith("//") or SCHEME.match(value):
            scheme = "https" if value.startswith("//") else value.split(":", 1)[0].lower()
            if scheme in ("http", "https"):
                host = ANY_URL.match(("https:" + value) if value.startswith("//") else value)
                if host:
                    self.hosts[host.group(1).lower()]["loaded" if loads else "linked"] += 1
                    if loads:
                        self.fail("resources from other hosts",
                                  "%s: %s loads %s" % (where, what, value[:120]))
            elif scheme == "file":
                self.fail("machine traces", "%s: file URL %s" % (where, value[:120]))
            return None
        self.counts["local references"] += 1
        path, _, fragment = value.partition("#")
        path = unquote(path.partition("?")[0])
        if path.startswith("/"):
            self.fail("local references", "%s: %s %r starts at the host root, outside the site"
                      % (where, what, value))
            return None
        folder = posixpath.dirname(source) if base is None else base
        target = posixpath.normpath(posixpath.join(folder, path)) if path else source
        if target == ".":
            target = ""
        if target.startswith(".."):
            self.fail("local references", "%s: %s %r points outside docs/" % (where, what, value))
            return None
        found = self.exists(target)
        if found is None and folder_ok and target in self.dirs:
            self.referenced.update(n for n in self.files if n.startswith(target + "/"))
            return target
        if found is None:
            reason = "is not tracked by git" if (
                target in self.untracked or any(u.startswith(target + "/") for u in self.untracked)
            ) else "does not exist"
            self.fail("local references", "%s: %s %r %s" % (where, what, value, reason))
            return None
        self.referenced.add(found)
        if target in self.dirs and target not in self.files:
            self.referenced.update(n for n in self.files if n.startswith(target + "/"))
        if fragment and found.endswith((".html", ".htm")):
            self.fragments.append((source, line, found, unquote(fragment)))
        return found

    def half_resolves(self, folder, value):
        """Does the first step of a relative path exist?  Then it is meant as a local path."""
        base = [p for p in folder.split("/") if p]
        parts = [p for p in value.split("/") if p not in ("", ".")]
        while parts and parts[0] == "..":
            if not base:
                return False
            base.pop()
            parts.pop(0)
        if not parts:
            return False
        first = "/".join(base + parts[:1])
        return first in self.dirs or first in self.files

    # -- checks --------------------------------------------------------

    def check_markup(self, name):
        parser = Markup()
        parser.feed(self.text(name))
        parser.close()
        self.ids[name] = parser.ids
        page = name.endswith((".html", ".htm"))
        if parser.base:
            self.fail("local references", "%s: <base href=%r> changes how every path resolves; "
                      "not supported by this check" % (name, parser.base))
        for line, tag, attribute, value, loads in parser.references:
            what = "<%s %s>" % (tag, attribute)
            if loads is None and not self.half_resolves(posixpath.dirname(name), value):
                continue        # a data-* value that does not start like a local path
            found = self.reference(name, line, value, what, loads=bool(loads))
            if found and tag == "script" and page:
                self.page_scripts[found].add(name)
        for line, css in parser.styles:
            self.check_css(name, css, line)
        for line, key in parser.proof_maps:
            self.reference(name, line, "assets/proof-maps/%s.json" % key,
                           "data-proof-map (default data path)")

    def check_css(self, name, css, line=None):
        for match in CSS_URL.finditer(css):
            value = match.group(2) if match.group(2) is not None else match.group(4)
            if value and not value.startswith("data:"):
                self.reference(name, line, value, "css url", loads=True)

    def check_script(self, name):
        """Asset paths in a script.  Returns the scripts it imports.

        A module path (``import ... from "./x.js"``, ``new URL("./x", import.meta.url)``)
        is relative to the script.  Any other path literal is relative to the
        page, as for ``fetch``, so it is tried against every page that loads the
        script; it counts as a path only if its first step exists there.
        """
        if self.is_vendored(name):
            return []
        pages = sorted(self.page_scripts.get(name, ()))
        text = self.text(name)
        for match in ANY_URL.finditer(text):
            if not match.group(0).startswith("http://www.w3.org/"):
                self.hosts[match.group(1).lower()]["named in a script"] += 1
        imported, module_spans = [], set()
        for match in MODULE_PATH.finditer(text):
            value = match.group(2) or match.group(4)
            module_spans.add(match.start(2) if match.group(2) else match.start(4))
            line = text.count("\n", 0, match.start()) + 1
            found = self.reference(name, line, value, "module path", folder_ok=True)
            if found and found.endswith((".js", ".mjs")):
                imported.append(found)
        for match in SCRIPT_LITERAL.finditer(text):
            value = match.group(2)
            if match.start(2) in module_spans:
                continue
            if "/" not in value.strip("/") and not value.lower().endswith(ASSET_SUFFIXES):
                continue
            line = text.count("\n", 0, match.start()) + 1
            for page in pages:
                folder = posixpath.dirname(page)
                if self.half_resolves(folder, value):
                    self.reference(name, line, value, "script path (for %s)" % page, base=folder,
                                   folder_ok=True)
        return imported

    def check_json(self, name):
        try:
            data = json.loads(self.text(name))
        except ValueError as error:
            self.fail("local references", "%s: not valid JSON (%s)" % (name, error))
            return
        folder = posixpath.dirname(name)

        def walk(value):
            if isinstance(value, dict):
                digest = value.get("sha256")
                if isinstance(value.get("file"), str) and isinstance(digest, str) \
                        and re.match(r"[0-9a-f]{64}$", digest):
                    self.check_manifest_entry(name, folder, value)
                for item in value.values():
                    walk(item)
            elif isinstance(value, list):
                for item in value:
                    walk(item)
            elif isinstance(value, str):
                for match in ANY_URL.finditer(value):
                    self.hosts[match.group(1).lower()]["named in data"] += 1
                if PATH_VALUE.match(value) and "/" in value.strip("/"):
                    for base in (folder, ""):
                        if self.half_resolves(base, value):
                            self.reference(name, None, value, "data path", base=base,
                                           folder_ok=True)
                            break
                elif PATH_VALUE.match(value) and posixpath.join(folder, value) in self.files:
                    self.referenced.add(posixpath.join(folder, value))

        walk(data)
        if isinstance(data, dict) and isinstance(data.get("contentDigestSha256"), str):
            self.counts["recorded digests"] += 1
            rest = dict((k, v) for k, v in data.items() if k != "contentDigestSha256")
            digests = [hashlib.sha256(json.dumps(rest, sort_keys=True, separators=(",", ":"),
                                                 ensure_ascii=flag).encode("utf-8")).hexdigest()
                       for flag in (True, False)]
            if data["contentDigestSha256"] not in digests:
                self.fail("recorded digests", "%s: contentDigestSha256 does not match the file"
                          % name)

    def check_manifest_entry(self, name, folder, entry):
        self.counts["recorded digests"] += 1
        target = None
        for base in (folder, ""):
            candidate = posixpath.normpath(posixpath.join(base, entry["file"]))
            if candidate in self.files:
                target = candidate
                break
        if target is None:
            self.fail("recorded digests", "%s: listed file %r is not in docs/" % (name, entry["file"]))
            return
        self.referenced.add(target)
        data = self.read(target)
        if hashlib.sha256(data).hexdigest() != entry["sha256"]:
            self.fail("recorded digests", "%s: sha256 of %s differs from the recorded one"
                      % (name, target))
        elif isinstance(entry.get("bytes"), int) and entry["bytes"] != len(data):
            self.fail("recorded digests", "%s: size of %s differs from the recorded one"
                      % (name, target))

    def chunks(self, name):
        """The readable text of a file: itself, the streams of a PDF, the members of a zip."""
        suffix = posixpath.splitext(name)[1].lower()
        data = self.read(name)
        if suffix in TEXT_SUFFIXES:
            yield name, data.decode("utf-8", "replace")
        elif suffix == ".pdf":
            yield name, data.decode("latin-1")
            for match in re.finditer(rb"(?<!end)stream\r?\n", data):
                end = match.end()
                for _attempt in range(8):
                    end = data.find(b"endstream", end)
                    if end < 0:
                        break
                    try:
                        inflated = zlib.decompress(data[match.end():end])
                    except zlib.error:
                        end += len(b"endstream")
                        continue
                    yield name + " (compressed stream)", inflated.decode("latin-1")
                    break
        elif suffix == ".zip":
            try:
                with zipfile.ZipFile(os.path.join(self.root, name)) as archive:
                    for member in archive.infolist():
                        yield "%s!%s" % (name, member.filename), \
                            archive.read(member).decode("utf-8", "replace")
            except zipfile.BadZipFile:
                self.fail("local references", "%s: not a readable zip archive" % name)

    def check_traces(self, where, text):
        for title, pattern in MACHINE_TRACES:
            found = pattern.findall(text)
            if found:
                first = pattern.search(text)
                context = " ".join(text[max(0, first.start() - 30):first.end() + 30].split())
                self.fail("machine traces", "%s: %s, %d time(s), first: ...%s..."
                          % (where, title, len(found), context))

    def check_source_links(self, where, text):
        for match in GITHUB_LINK.finditer(text):
            slug = match.group("slug")
            if slug in FORMER_REPOSITORIES:
                self.counts["source links"] += 1
                self.fail("source links", "%s: %s names the former repository %s (now %s)"
                          % (where, match.group(0)[:140], slug, FORMER_REPOSITORIES[slug]))
                continue
            if slug not in SOURCE_REPOSITORIES:
                continue
            self.counts["source links"] += 1
            url = match.group(0).rstrip(".,;:!")
            tail = match.group("tail") or ""
            fragment = match.group("fragment") or ""
            cut = len(match.group(0)) - len(url)
            if cut and fragment:
                fragment = fragment[:len(fragment) - cut]
            elif cut:
                tail = tail[:len(tail) - cut]
            parts = [p for p in tail.split("/") if p]
            if match.group("host") != "github.com" or not url.startswith("https://"):
                self.fail("source links", "%s: %s is not an https://github.com link"
                          % (where, url[:140]))
                continue
            if not parts:
                self.counts["bare repository links"] += 1
                continue
            if "${" in tail:
                if len(parts) > 1 and parts[0] in ("blob", "tree") and parts[1] == BRANCH:
                    self.counts["script-built links on %s" % BRANCH] += 1
                else:
                    self.counts["script-built links from a revision field"] += 1
                    message = "%s: %s is built by the script from a revision field, not %s" % (
                        where, url[:140], BRANCH)
                    if self.options.strict_template_links:
                        self.fail("source links", message)
                    else:
                        self.failures["notes"].append(message)
                continue
            if parts[0] not in ("blob", "tree") or len(parts) < 2 or parts[1] != BRANCH:
                self.fail("source links", "%s: %s is not a blob/%s or tree/%s link"
                          % (where, url[:140], BRANCH, BRANCH))
                continue
            self.counts["links on %s" % BRANCH] += 1
            checkout = self.checkouts.get(slug)
            if checkout is None:
                self.counts["links not checked against a checkout"] += 1
                continue
            path = unquote("/".join(parts[2:]))
            if parts[0] == "tree":
                good = path == "" or path in checkout.dirs or path in checkout.files
            else:
                good = path in checkout.files
            if not good:
                self.fail("source links", "%s: %s: no such path in %s" % (where, url[:160], slug))
                continue
            self.counts["links whose path exists"] += 1
            anchor = LINE_ANCHOR.match(fragment) if parts[0] == "blob" else None
            if anchor:
                first = int(anchor.group(1))
                last = int(anchor.group(2)) if anchor.group(2) else first
                total = checkout.lines(path)
                if not 1 <= first <= last <= total:
                    self.fail("source links", "%s: %s: the file has %d lines"
                              % (where, url[:160], total))
                else:
                    self.counts["line anchors inside the file"] += 1

    def check_fragments(self):
        for source, line, page, fragment in self.fragments:
            if page not in self.ids:
                continue
            self.counts["fragments"] += 1
            if fragment not in self.ids[page] and fragment != "top":
                where = "%s:%s" % (source, line) if line else source
                target = "" if page == source else page
                self.fail("fragments", "%s: no id %r in %s" % (where, fragment, target or "the page"))

    def run(self):
        names = sorted(self.files)
        pages = [n for n in names if n.endswith((".html", ".htm"))]
        self.counts["files"] = len(names)
        self.counts["pages"] = len(pages)
        self.referenced.update(pages)
        for name in names:
            if any(part.startswith(("_", ".")) for part in name.split("/")) \
                    and ".nojekyll" not in self.files:
                self.fail("local references", "%s: a name that starts with _ or . is skipped by the "
                          "host unless docs/.nojekyll exists" % name)
        for name in pages:
            self.check_markup(name)
        for name in names:
            suffix = posixpath.splitext(name)[1].lower()
            if suffix == ".svg":
                self.check_markup(name)
            elif suffix == ".css":
                self.check_css(name, self.text(name))
            elif suffix == ".json":
                self.check_json(name)
        queue, done = sorted(self.page_scripts), set()
        while queue:
            name = queue.pop(0)
            if name in done:
                continue
            done.add(name)
            for imported in self.check_script(name):
                self.page_scripts[imported].update(self.page_scripts[name])
                queue.append(imported)
        self.counts["scripts read for asset paths"] = len(done)
        for name in names:
            suffix = posixpath.splitext(name)[1].lower()
            for where, text in self.chunks(name):
                if self.is_vendored(name):
                    self.counts["third-party files not searched for machine traces"] += 1
                else:
                    self.check_traces(where, text)
                self.check_source_links(where, text)
                if suffix == ".pdf":
                    for match in re.finditer(r"/URI\s*\((https?://[^)\s]+)\)", text):
                        host = ANY_URL.match(match.group(1))
                        if host:
                            self.hosts[host.group(1).lower()]["linked from a PDF"] += 1
                elif suffix in (".txt", ".md") and not self.is_vendored(name):
                    for match in ANY_URL.finditer(text):
                        self.hosts[match.group(1).lower()]["named in text"] += 1
        if self.options.fragments:
            self.check_fragments()

    def unreferenced(self):
        """Files that no page, style sheet, script path or data file names."""
        used = [folder for folder in self.vendored
                if any(name.startswith(folder) for name in self.referenced)]
        return sorted(name for name in self.files - self.referenced
                      if not any(name.startswith(folder) for folder in used))


def parse_args(argv):
    parser = argparse.ArgumentParser(
        description="Check that the static site in docs/ is complete and self-contained.")
    parser.add_argument("--docs", metavar="DIR",
                        help="the site folder (default: docs under --repo, else ./docs)")
    parser.add_argument("--repo", metavar="DIR",
                        help="checkout of this repository, to check source links")
    parser.add_argument("--leanpde", metavar="DIR", help="checkout of LeanPDE "
                        "(default: .lake/packages/LeanPDE under --repo)")
    parser.add_argument("--symlean", metavar="DIR", help="checkout of SymLean "
                        "(default: .lake/packages/SymLean under --repo)")
    parser.add_argument("--fragments", action="store_true",
                        help="also check that #id targets exist in the pages")
    parser.add_argument("--strict-template-links", action="store_true",
                        help="a source link that a script builds from a revision field "
                        "fails (default: it is noted)")
    parser.add_argument("--allow-template-links", action="store_true",
                        help="accepted for older command lines; this is the default")
    parser.add_argument("--unreferenced", action="store_true",
                        help="list files that nothing in the site refers to")
    parser.add_argument("--max", type=int, default=20, metavar="N",
                        help="lines shown per failed check (default 20)")
    parser.add_argument("--json", metavar="FILE", help="also write the full result as JSON")
    return parser.parse_args(argv)


def main(argv=None):
    args = parse_args(sys.argv[1:] if argv is None else argv)
    docs = args.docs or (os.path.join(args.repo, "docs") if args.repo else "docs")
    if not os.path.isdir(docs):
        sys.stderr.write("site_check: no such folder: %s\n" % docs)
        return 2
    locations = {"repo": args.repo, "leanpde": args.leanpde, "symlean": args.symlean}
    if args.repo:
        for option, package in (("leanpde", "LeanPDE"), ("symlean", "SymLean")):
            default = os.path.join(args.repo, ".lake", "packages", package)
            if not locations[option] and os.path.isdir(default):
                locations[option] = default
    checkouts = {}
    for slug, option in SOURCE_REPOSITORIES.items():
        if locations[option]:
            if not os.path.isdir(locations[option]):
                sys.stderr.write("site_check: no such folder: %s\n" % locations[option])
                return 2
            checkouts[slug] = Checkout(locations[option])
    site = Site(docs, checkouts, args)
    site.run()

    out = sys.stdout.write
    out("site: %s (%s: %d, pages: %d)\n" % (docs, site.listing, site.counts["files"],
                                             site.counts["pages"]))
    for slug in SOURCE_REPOSITORIES:
        out("source links to %s: %s\n" % (slug, "checked against %s (%s)" % (
            checkouts[slug].root, checkouts[slug].listing) if slug in checkouts
            else "form only (no checkout given)"))
    for key in sorted(site.counts):
        if key not in ("files", "pages"):
            out("  %-44s %6d\n" % (key, site.counts[key]))
    if site.vendored:
        out("third-party folders (own licence file): %s\n" % ", ".join(
            folder.rstrip("/") for folder in site.vendored))
    out("external hosts (%d):\n" % len(site.hosts))
    for host in sorted(site.hosts):
        out("  %-34s %s\n" % (host, ", ".join(
            "%s %d" % item for item in sorted(site.hosts[host].items()))))
    notes = site.failures.pop("notes", [])
    for note in notes:
        out("note: %s\n" % note)
    extra = site.unreferenced() if args.unreferenced else None
    if extra is not None:
        out("files nothing refers to (%d):\n" % len(extra))
        for name in extra:
            out("  %s\n" % name)
    failed = sum(len(messages) for messages in site.failures.values())
    for section in sorted(site.failures):
        messages = site.failures[section]
        out("FAILED %s (%d):\n" % (section, len(messages)))
        for message in messages[:args.max]:
            out("  %s\n" % message)
        if len(messages) > args.max:
            out("  ... and %d more\n" % (len(messages) - args.max))
    if args.json:
        with open(args.json, "w", encoding="utf-8") as handle:
            json.dump({"docs": os.path.abspath(docs), "listing": site.listing,
                       "counts": dict(sorted(site.counts.items())),
                       "hosts": dict((h, dict(c)) for h, c in sorted(site.hosts.items())),
                       "failures": dict((s, m) for s, m in sorted(site.failures.items())),
                       "notes": notes, "unreferenced": extra},
                      handle, indent=1, ensure_ascii=False, sort_keys=True)
            handle.write("\n")
    out("site check: %s\n" % ("FAILED, %d problem(s)" % failed if failed else "ok"))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
