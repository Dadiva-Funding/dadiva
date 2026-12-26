"""Massa critica: compara os teoremas com todos os equilibrios puros, enumerados pela definicao.

n pessoas; cada uma apoia (paga d) ou nao. Com m apoiadores o projeto junta Phi(m) (sem contrapartida m*d; quadratico m*m*d)
e acontece se Phi(m) >= K. Se acontece, i ganha b_i, apoiando ou nao. Se nao, quem apoiou recebe o dinheiro de volta e um bonus e.
"""
import random, sys
from fractions import Fraction as F
from itertools import product

REGRAS = {"sem contrapartida": lambda m, d: m * d, "dobro": lambda m, d: 2 * m * d, "quadratico": lambda m, d: m * m * d}


def ganho(s, i, b, d, K, e, phi):
    acontece = phi(sum(s), d) >= K
    return (b[i] - (d if s[i] else 0)) if acontece else (e if s[i] else 0)


def equilibrios(b, d, K, e, phi):
    n = len(b)
    for s in product((0, 1), repeat=n):
        if all(ganho(s[:i] + (1 - s[i],) + s[i + 1:], i, b, d, K, e, phi) <= ganho(s, i, b, d, K, e, phi) for i in range(n)): yield s


def main(casos=6000):
    r = random.Random(4); erros = {k: 0 for k in ("possivel", "zero", "garantido", "tamanho")}; empates = 0
    for _ in range(casos):
        n = r.randrange(1, 7); d = F(r.randrange(1, 5)); b = [F(r.randrange(0, 9)) for _ in range(n)]; K = F(r.randrange(1, 60)); phi = r.choice(list(REGRAS.values()))
        M = next(m for m in range(1, 200) if phi(m, d) >= K); quer, topa = sum(x > d for x in b), sum(x >= d for x in b); empates += quer != topa
        feito = lambda s: phi(sum(s), d) >= K
        E0, E1 = list(equilibrios(b, d, K, F(0), phi)), list(equilibrios(b, d, K, F(1, r.randrange(1, 50)), phi))
        erros["possivel"] += any(map(feito, E0)) != (M <= topa) or any(map(feito, E1)) != (M <= topa)
        erros["zero"] += ((0,) * n in E0) != (M >= 2 or b == [] or max(b) <= d)
        erros["garantido"] += (bool(E1) and all(map(feito, E1))) != (M <= quer) or all(map(feito, E1)) != (M <= quer)
        erros["tamanho"] += any(feito(s) and sum(s) != M for s in E0 + E1)
    print(f"{casos} casos ({empates} com empates), {sum(erros.values())} divergencias {erros}"); return sum(erros.values())


if __name__ == "__main__": sys.exit(1 if main() else 0)
