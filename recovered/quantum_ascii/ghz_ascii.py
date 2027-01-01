def ghz_ascii():
    return "\n".join([
        "     ┌───┐        ",
        "q0: ─┤ H ├──■──■──",
        "     └───┘  │  │  ",
        "q1: ────────X──│──",
        "              │   ",
        "q2: ──────────X───",
        "",
        "measure: m0 <- q0, m1 <- q1, m2 <- q2"
    ])

if __name__ == "__main__":
    print(ghz_ascii())
