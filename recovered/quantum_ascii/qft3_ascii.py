def qft3_ascii():
    return "\n".join([
        "     ┌───┐      ┌────────┐",
        "q0: ─┤ H ├──■───┤ R(π/2) ├────────",
        "     └───┘ │    └────────┘        ",
        "q1: ───────■─────┐  ┌───┐         ",
        "                └──┤ H ├──■────── ",
        "                   └───┘  │       ",
        "q2: ──────────────────────■──┌───┐",
        "                            └┤ H ├",
        "                              └───┘",
        "",
        "note: R(π/2), R(π/4) shown conceptually; final swaps omitted for brevity."
    ])

if __name__ == "__main__":
    print(qft3_ascii())
