"""Rodada do Dadiva: confere por forca bruta, pela definicao, o que Rodada.lean prova.

Varios projetos ao mesmo tempo. Cada pessoa escolhe QUALQUER conjunto de projetos para apoiar (custo c por projeto).
"""
import random, sys
from fractions import Fraction as F
from itertools import product


def ganho(S, i, b, c, e, M):
    t = F(0)
    for j, Mj in enumerate(M):
        n = sum(S[k][j] for k in range(len(S))); t += (b[j][i] - (c if S[i][j] else 0)) if n >= Mj else (e if S[i][j] else 0)
    return t


def main(casos=700):
    r = random.Random(9); err = dict(garantia=0, certificado=0, solvencia=0, admissao=0, topo=0, limiar=0); neq = 0
    for _ in range(casos):
        n, p = r.choice([(2, 2), (3, 2), (2, 3), (4, 2), (3, 1)]); c = F(r.randrange(1, 4)); e = F(1, r.randrange(1, 9)); M = [r.randrange(1, n + 2) for _ in range(p)]
        b = [[F(r.randrange(0, 7)) for _ in range(n)] for _ in range(p)]; acoes = list(product((0, 1), repeat=p))
        eqs = [S for S in product(acoes, repeat=n) if all(ganho(S[:i] + (a,) + S[i + 1:], i, b, c, e, M) <= ganho(S, i, b, c, e, M) for i in range(n) for a in acoes)]; neq += len(eqs)
        feito = lambda S, j: sum(s[j] for s in S) >= M[j]
        err["garantia"] += (not eqs) or all(feito(S, j) for S in eqs for j in range(p)) != all(M[j] <= sum(x > c for x in b[j]) for j in range(p))
        err["certificado"] += any(feito(S, j) and sum(b[j]) < M[j] * c for S in eqs for j in range(p))
        K = [F(r.randrange(1, 60)) for _ in range(p)]; Mq = [next(m for m in range(1, 99) if m * m * c >= k) for k in K]; R = [max(k - m * c, (m - 1) * e, 0) for k, m in zip(K, Mq)]
        for m in product(range(n + 1), repeat=p): err["solvencia"] += sum(max(k - x * c, 0) if x >= q else x * e for k, x, q in zip(K, m, Mq)) > sum(R)
        B = F(r.randrange(0, 90)); adm = [j for j in range(p) if sum(x for x in R if x <= R[j]) <= B]; err["admissao"] += sum(R[j] for j in adm) > B
        m = sorted((r.randrange(0, 30) for _ in range(6)), reverse=True); q = sum(x * x for x in m)
        err["topo"] += any(sum(m[:k]) * q > sum(x * x for x in m[:k]) * sum(m) for k in range(7))
        if m[0]: err["limiar"] += any((F(x * x, q) < F(x, sum(m))) != (x * sum(m) < q) for x in m if x)
    print(f"{casos} rodadas, {neq} equilibrios, {sum(err.values())} divergencias {err}"); return sum(err.values())


if __name__ == "__main__": sys.exit(1 if main() else 0)
