from src.axiom_engine.injection import judge


def certify(operator, before, after):
    """Return {axiom id: passed} for every enforced axiom governing this operator."""
    return judge(operator, before, after)
