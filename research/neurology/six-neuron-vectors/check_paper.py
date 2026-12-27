"""Read the typeset source back into data, then check every numerical model."""

import re
from verify_bounds import read, ROOT
from verify import check_point, need


def check(paper):
    codes = read("bounds.json")
    drawings = read("inputs.json")
    by_case = {d["case"]: d for d in drawings if d["kind"] != "closed"}
    # The opening matrix of pairs uses row-major appendix order.
    mat = re.findall(r"at \(\d+,-\d+\) \{\$([23]|\\infty)/([23]|\\infty)\$\}", paper)

    def dim(d):
        return r"\infty" if d is None else str(d)

    need(mat == [(dim(q["odim"]), dim(q["cdim"])) for q in codes], "summary differs")
    # Atlas headers, word sets, row indices, coefficients and open/closed convention.
    parts = paper.split(r"\begin{minipage}{\linewidth}\raggedright")[1:]
    for block, spec in zip(parts, codes, strict=True):
        s = block.split(r"\end{minipage}")[0]
        name = spec["case"]
        vals = ",".join(dim(spec[k]) for k in ["odim", "cdim", "nddim"])
        need(name + r"\quad \color{teal}$(" + vals + ")$" in s, "incorrect atlas heading")
        line = s.splitlines()[2].split("$")[1].replace(r"\varnothing", "∅")
        need(re.split(r"\\enspace |\\;", line) == spec["words"], "atlas words")
        if spec["odim"] is None:
            need("No finite drawing exists" in s, "missing obstruction")
            continue
        model = by_case[name]
        labels = re.findall(r"\\texttt\{([A-Z]+)\}", s)
        pairs = re.findall(r"\\textbf\{([A-Z])\}\}\}\\kern1pt \$\(([-\d,]+)\)\$", s)
        pool = {k: list(map(int, v.split(","))) for k, v in pairs}
        need(len(pool) == len(pairs) and len(labels) == 6, "missing region")
        g = [[pool[x] for x in w] for w in labels]
        need(g == model["regions"], "wrong matrix at " + name)
        need(
            ("joint, $d=" if model["kind"] == "both" else "open only, $d=")
            + str(model["dimension"])
            + "$"
            in s,
            "drawing mode",
        )
    # The planar table has three regions on each of two consecutive lines.
    tab = paper.split("Case & Regions & First")[1].split(r"\bottomrule")[0]
    lines = [u for u in tab.splitlines()[1:] if " & " in u]
    it = iter(lines)
    for q in drawings:
        if q["kind"] != "closed":
            continue
        f, g = next(it), next(it)
        need(f.startswith(q["case"] + " & 1--3") and g.startswith(" & 4--6"), "hull order")
        vertices = []
        for col in re.findall(r"\$([(),\d/-]+)\$", f + g):
            vertices.append([pair.split(",") for pair in re.findall(r"\(([^()]+)\)", col)])
        need(vertices == q["hulls"], "incorrect vertices")
    need(next(it, None) is None, "extra hull")
    # Work out the 16 stated witnesses without relying on the generated table.
    a = by_case["A.3 (7)"]
    pairs = re.findall(r"\$([1-6]+|\\varnothing)\$&\$\(([\d,/-]+)\)\$", paper)
    need(len(pairs) == len(a["words"]), "witness count")
    need(
        {x.replace(r"\varnothing", "∅") for x, _ in pairs} == set(a["words"]), "witness words"
    )
    for w, coord in pairs:
        m = sum(1 << (int(c) - 1) for c in w if c.isdigit())
        check_point(a["regions"], "strict", m, coord.replace(",", " "))
    print(
        "Read back all 50 vectors and word lists, 48 half-space drawings, 10 hull drawings and 16 strict witnesses."
    )


if __name__ == "__main__":
    check((ROOT / "dimension-vectors.tex").read_text(encoding="utf-8"))
