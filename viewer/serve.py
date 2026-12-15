"""Robust static server for the viewer (HTTP/1.1, threaded).

python -m http.server on Windows closes connections in a way Chromium's
fetch sometimes reports as mid-stream failures; this sets HTTP/1.1 and
proper content lengths.
"""
import sys
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer


class Handler(SimpleHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *args):
        pass


if __name__ == "__main__":
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 8766
    server = ThreadingHTTPServer(("127.0.0.1", port), Handler)
    print(f"serving on http://127.0.0.1:{port}", flush=True)
    server.serve_forever()
