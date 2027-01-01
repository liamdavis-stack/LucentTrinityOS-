def axiom_1(): return 1
def axiom_2(a2: int):
    if not (1 <= a2 <= 24): raise ValueError("A2 must be in [1,24]")
    return a2
def axiom_4(a2: int): return -a2
def axiom_5(): return False
def axiom_3(a2: int): return a2 <= 12
def axiom_8(a2: int): return abs(a2) + abs(-a2)  # 2*a2
def axiom_9(a8: int): return -a8
def axiom_10(a2: int, a8: int): return (a2 + a8) >= 24
def axiom_11(a2: int, a8: int): return (a2 + a8) <= 24
def axiom_12(a2: int):
    a4 = axiom_4(a2); a8 = axiom_8(a2)
    return {
        "A2_plus_A8": float(a2 + a8),
        "A2_plus_A4": float(a2 + a4),
        "A8_minus_A2": float(a8 - a2),
        "A8_div_A2": float(a8 / a2),
    }
def axiom_13(a2: int):
    a4 = axiom_4(a2); a8 = axiom_8(a2); a9 = axiom_9(a8)
    return abs(a2 + a4 + a8 + a9)
def axiom_6(a2: int, hint=None):
    # True, >5, aims to be < A2 when feasible; mobile-fast resolution
    if a2 > 6: val = a2 - 1.0
    elif a2 == 6: val = 5.6
    else: val = 6.0
    if hint is not None and hint > 5 and hint < max(a2, 7): val = float(hint)
    return float(val)
def axiom_7(a6: float, hint=None):
    return float(hint) if (hint is not None and hint > a6) else (a6 + 1.0)
