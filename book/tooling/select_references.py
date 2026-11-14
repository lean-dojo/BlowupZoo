#!/usr/bin/env python3
"""Write content/references.json with exactly the pool entries cited as [@key] in the book.

The chapters' own entries in content/_parts/refs-*.json are added afterwards by
tooling/merge_parts.py. A cited key that is in neither place is reported (check_chapters.py fails
on it).
Usage: python3 tooling/select_references.py [--list]   (--list prints every available key)
"""

import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from references_pool import POOL  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
CONTENT = ROOT / "content"
FIELDS = ("key", "authors", "title", "venue", "year", "url")


def main() -> None:
    pool = {entry[0]: dict(zip(FIELDS, entry)) for entry in POOL}
    assert len(pool) == len(POOL), "duplicate key in references_pool.py"
    if "--list" in sys.argv:
        for key, entry in pool.items():
            print(f"{key:20} {entry['authors']}, {entry['title']} ({entry['year']})")
        return
    files = [CONTENT / "landing.md", *sorted((CONTENT / "chapters").glob("*.md"))]
    cited: list[str] = []
    for file in files:
        if file.is_file():
            for key in re.findall(r"\[@([A-Za-z0-9_:.-]+)\]", file.read_text()):
                if key not in cited:
                    cited.append(key)
    parts = set()
    for part in sorted((CONTENT / "_parts").glob("refs-*.json")):
        extra = json.loads(part.read_text())
        parts |= {str(entry.get("key")) for entry in (extra if isinstance(extra, list) else extra.get("references", []))}
    unknown = [key for key in cited if key not in pool and key not in parts]
    chosen = [pool[key] for key in pool if key in cited]
    for entry in chosen:
        if not entry["url"]:
            del entry["url"]
    (CONTENT / "references.json").write_text(json.dumps(chosen, indent=2, ensure_ascii=False) + "\n")
    print(f"references: {len(chosen)} cited of {len(pool)} available"
          + (f"; unknown keys: {', '.join(unknown)}" if unknown else ""))


if __name__ == "__main__":
    main()
