#!/usr/bin/env python3
"""Serve the built book from local build storage.

The reader is a single-page app with hash routes, so any path that is not a real file redirects
to index.html, and responses carry no-cache headers because the build renames asset files on
every run.

Usage: python3 serve.py [--port 4717] [--bind 127.0.0.1] [--dir <book>/_out]
"""

import argparse
import functools
import http.server
import os
import sys


class Handler(http.server.SimpleHTTPRequestHandler):
    def end_headers(self):
        self.send_header("Cache-Control", "no-cache, must-revalidate")
        super().end_headers()

    def send_head(self):
        path = self.translate_path(self.path)
        if not os.path.exists(path):
            self.send_response(302)
            self.send_header("Location", "/")
            self.end_headers()
            return None
        return super().send_head()

    def log_message(self, fmt, *args):
        sys.stderr.write("%s %s\n" % (self.address_string(), fmt % args))


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--port", type=int, default=4717)
    parser.add_argument("--bind", default="127.0.0.1")
    root = os.path.dirname(os.path.abspath(__file__))
    parser.add_argument("--dir", default=os.environ.get("OUT_DIR") or os.path.join(root, "_out"))
    args = parser.parse_args()
    if not os.path.isfile(os.path.join(args.dir, "index.html")):
        sys.exit(f"serve: no index.html under {args.dir}; run build.sh first")
    handler = functools.partial(Handler, directory=args.dir)
    with http.server.ThreadingHTTPServer((args.bind, args.port), handler) as server:
        print(f"serving {args.dir} at http://{args.bind}:{args.port}/", flush=True)
        server.serve_forever()


if __name__ == "__main__":
    main()
