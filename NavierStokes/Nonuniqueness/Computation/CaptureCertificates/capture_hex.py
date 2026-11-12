"""The compact hexadecimal row format read by `hex_rows%` and `hex_lower_rows%`
(PDE/Numerics/Certificates/CompactRows.lean): every signed entry is its length L in hexadecimal
digits (one digit 1 to f, or the digit 0 and three digits for longer entries) followed by the L
digits of its zigzag code (2x for x >= 0, -2x - 1 for x < 0); one line per row. `lower=True` writes the entries i, ..., q - 1 of row i only."""


def zigzag_hex(x):
    z = 2 * x if x >= 0 else -2 * x - 1
    h = format(z, 'x')
    if len(h) <= 15:
        return format(len(h), 'x') + h
    assert len(h) < 4096, x
    return '0' + format(len(h), '03x') + h


def write_rows(path, rows, lower=False):
    with open(path, 'w') as f:
        for i, row in enumerate(rows):
            vals = row[i:] if lower else row
            f.write(''.join(zigzag_hex(int(x)) for x in vals) + '\n')
