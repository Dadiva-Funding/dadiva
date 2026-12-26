# O mecanismo do Dádiva

**Projetos pequenos de valor público caem num buraco: ninguém quer ser o primeiro a apoiar, o crédito é caro e o edital favorece quem já é grande.** O Dádiva procura uma regra de financiamento que tire esses projetos de lá, com garantias provadas antes de haver dinheiro de alguém dentro.

Esta pasta tem o desenho e as provas. Ainda não há contrato nem pagamento aqui: é uma especificação.

## O desenho

| Fase do projeto | Peça | Problema que ataca | Situação |
|---|---|---|---|
| Nascer | Meta com reembolso e um pequeno bônus se não for atingida | Ninguém quer ser o primeiro | Provado no modelo |
| Escolher | Apoio de muitas pessoas, com contrapartida quadrática | Quem tem mais dinheiro decide sozinho | Provado no modelo |
| Dividir o fundo | Reservar o que cada projeto precisa, a menor reserva primeiro | O grande expulsa o pequeno | Provado no modelo |
| Viver | Empréstimo comunitário ou divisão da receita, com regras fixas | Falta de crédito | Ideia |
| Pagar | Pix para quem apoia, regras públicas e auditáveis | Taxas e carteiras digitais afastam gente | Ideia |

## O que está provado

Um projeto custa `K`. Cada apoiador entra com `d`. Seja `w` o número de pessoas que valorizam o projeto em mais do que pagam.

| Garantia | Teorema em `lean/` |
|---|---|
| Sem bônus, "ninguém apoia" é um equilíbrio sempre que um apoiador só não basta | `empty_isEq_iff` |
| Com qualquer bônus, todo equilíbrio financia o projeto se e só se `K <= w² d` (sem contrapartida, `K <= w d`) | `forall_funded_quadratic_iff`, `forall_funded_plain_iff` |
| Dividir um fundo fixo pelo quadrático favorece os projetos com mais apoiadores | `top_share`, `loses_iff` |
| Numa rodada com reserva, todo equilíbrio financia todos os admitidos se e só se cada um tem apoiadores suficientes | `round_guarantee` |
| O fundo nunca deve mais do que reservou, façam o que fizerem os participantes | `solvent` |
| Com a menor reserva primeiro, um projeto maior não expulsa um menor | `admitted_congr` |
| O apoio só comprova valor até o dinheiro próprio de quem apoia | `certified_value`, `certificate_tight` |

As provas são do **modelo**, não de um código que move dinheiro.

## Onde isso pode quebrar

- **Contas falsas.** O fundo não quebra, mas identidades inventadas podem liberar a reserva de um projeto (`sybil_gain`). É preciso verificar identidade.
- **Campanhas feitas para fracassar**, só para receber o bônus.
- **Fatiar.** Menor reserva primeiro convida a dividir um projeto grande em vários pequenos.
- **Quem paga.** Com muitos apoios pequenos, quase todo o dinheiro vem do fundo. O mecanismo escolhe; não cria dinheiro.
- **Hipóteses fortes.** Todos conhecem os valores uns dos outros, o aporte é fixo, o custo é tudo ou nada e apoiar um projeto não atrapalha outro. Em laboratório, com vários projetos as pessoas se coordenam pior.
- **Evidência contrária.** Uma simulação com doações da Lei Rouanet achou distribuição mais desigual com o quadrático (ENAP, 2022).
- **Lei.** Prometer retorno a quem apoia pode ser oferta de valor mobiliário (CVM). Precisa de orientação jurídica antes de qualquer teste com dinheiro.

## Conferir

```bash
python3 mecanismo/testes/teste_massa_critica.py
```

```bash
python3 mecanismo/testes/teste_rodada.py
```

```bash
cd mecanismo/lean && lake exe cache get && ./scripts/check.sh
```

Os testes em Python enumeram todos os equilíbrios de jogos pequenos pela definição e comparam com os teoremas.

## De onde vêm as ideias

- Financiamento quadrático: [Buterin, Hitzig e Weyl (2019)](https://arxiv.org/abs/1809.06421), que já sugerem juntar uma garantia para a partida a frio.
- Reembolso com bônus: [Tabarrok (1998)](https://link.springer.com/article/10.1023/A:1004957109535) e [Zubrickas (2014)](https://www.sciencedirect.com/science/article/pii/S0047272714002205). Uma condição parecida, sem contrapartida: [Li e coautores (2023)](https://onlinelibrary.wiley.com/doi/10.1111/jpet.12616). A combinação já foi [proposta no fórum do Gitcoin](https://gov.gitcoin.co/t/proposed-mechanism-secure-quadratic-assurance-sqa-by-aryan/19661), sem análise de equilíbrio.
- Fundo limitado: [Pasquini (2022)](https://arxiv.org/abs/2010.01193).
- Muitos projetos ao mesmo tempo: [Corazzini, Cotton e Valbonesi (2015)](https://www.sciencedirect.com/science/article/pii/S0047272715001000).
- Brasil: [Ogava, Galvão e Adamczyk (ENAP, 2022)](https://repositorio.enap.gov.br/items/e65189ba-6767-4cae-a706-b4aaa4c0ce14).
- Títulos comunitários: [Tapestry](https://tapestrycapital.ca/raise-capital/community-bonds). Regras fixas e divisão da receita: [Juicebox](https://juicebox.money/) e [Revnets](https://revnet.money/learn).

A busca por trabalhos anteriores não foi sistemática.
