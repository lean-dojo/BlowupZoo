"""Keep generated finite certificates on the configurable CEGA interface."""

from functools import wraps
import re


def certificate_source(text: str) -> str:
    """Use CEGA for closed computation while preserving statements and data."""
    text = text.replace("decide +kernel", "cega [fast]")
    text = re.sub(r"(?m)^([ \t]+)native_decide[ \t]*$", r"\1cega [fast]", text)
    if "cega [fast]" not in text:
        return text
    text = re.sub(r"(?m)^set_option linter\.style\.native false in\n", "", text)
    for old, new in (("kernel-checked", "exactly checked"),
                     ("kernel replay", "finite replay"),
                     ("kernel checking", "finite checking"),
                     ("kernel checks", "finite checks"),
                     ("kernel checked", "exactly checked")):
        text = text.replace(old, new)
    existing = set(re.findall(r"(?m)^public meta import ([^\s]+)$", text))
    imports = re.findall(r"(?m)^public import ([^\s]+)$", text)
    additions = [f"public meta import {name}" for name in imports
                 if name != "CAS.CEGA" and name not in existing]
    if "CAS.CEGA" not in imports:
        additions.insert(0, "public import CAS.CEGA")
    if additions:
        import_lines = list(re.finditer(r"(?m)^public (?:meta )?import [^\n]+\n", text))
        if not import_lines:
            raise ValueError("finite certificate source has no public import block")
        position = import_lines[-1].end()
        text = text[:position] + "\n".join(additions) + "\n" + text[position:]
    return text


def certificate_outputs(outputs):
    """Normalize source outputs without changing numerical artifacts."""
    return {path: certificate_source(text) if str(path).endswith(".lean") else text
            for path, text in outputs.items()}


def certificate_generator(function):
    """Apply the frontend to mapping and iterator-based emitters."""
    @wraps(function)
    def generate(*args, **kwargs):
        result = function(*args, **kwargs)
        if isinstance(result, dict):
            return certificate_outputs(result)
        return ((path, certificate_source(text)) for path, text in result)
    return generate
