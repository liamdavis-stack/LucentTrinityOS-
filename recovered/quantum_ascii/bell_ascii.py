def bell_ascii():
    return "\n".join([
        "     ┌───┐     ",
        "q0: ─┤ H ├──■──",
        "     └───┘  │  ",
        "q1: ────────X──",
        "",
        "measure: m0 <- q0, m1 <- q1"
    ])

if __name__ == "__main__":
    print(bell_ascii())
