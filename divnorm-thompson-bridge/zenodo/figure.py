#!/usr/bin/env python3
"""Draws fig.pdf (needs numpy and matplotlib)."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({"font.size": 9, "font.family": "serif", "mathtext.fontset": "cm",
                     "axes.spines.top": False, "axes.spines.right": False, "pdf.fonttype": 42})
BLUE, ORANGE, GREY = "#2a5c9a", "#c8551b", "#777777"
fig, (a, b) = plt.subplots(1, 2, figsize=(6.6, 2.6))

p = np.linspace(1.15, 6, 400)
k = p ** p / (p - 1) ** (p + 1)
a.semilogy(p, k, color=BLUE, lw=1.8)
a.semilogy(p, 1 / (p - 1), color=GREY, lw=1.4, ls="--")
a.fill_between(p, 1e-2, k, color=BLUE, alpha=0.10, lw=0)
a.plot([2], [4], "o", color=BLUE, ms=4)
a.annotate(r"$\kappa_{\rm c}(2)=4$", (2, 4), (2.35, 7), color=BLUE)
a.text(4.0, 1.35, r"$p^p/(p-1)^{p+1}$", color=BLUE)
a.text(1.35, 0.33, r"$1/(p-1)$", color=GREY)
a.text(3.0, 0.14, "global convergence", color=BLUE)
a.set(xlabel=r"exponent $p$", ylabel=r"$\rho(W)$", xlim=(1, 6), ylim=(0.1, 60))

V = np.array([[1 / 50, 2 / 5], [8, 16 / 25]])
d = np.array([23 / 8, 319 / 25])
F = lambda x: d / (1 + V @ x ** 2)
x0 = np.array([0.05, 0.1])
it = [x0]
for _ in range(12):
    it.append(F(it[-1]))
b.plot(range(13), [z[0] for z in it], "o-", color=ORANGE, ms=3.5, lw=0.8)
h, x, tr = 0.001, x0.copy(), [x0[0]]
G = lambda x: -x + F(x)
for _ in range(12000):
    k1 = G(x); k2 = G(x + h / 2 * k1); k3 = G(x + h / 2 * k2); k4 = G(x + h * k3)
    x = x + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    tr.append(x[0])
b.plot(np.arange(12001) * h, tr, color=BLUE, lw=1.8)
b.axhline(2.5, color=GREY, lw=0.8, ls=":")
b.text(12.15, 2.44, r"$x_1^*$", color=GREY)
b.text(3.75, 1.72, r"$\dot x=-x+F(x)$", color=BLUE, bbox=dict(fc="white", ec="none", pad=1))
b.text(6.3, 0.9, r"$x\mapsto F(x)$", color=ORANGE, bbox=dict(fc="white", ec="none", pad=1))
b.set(xlabel=r"time $t$, or number of iterations", ylabel=r"$x_1$", xlim=(0, 12), ylim=(0, 3.1))
print("end of ODE solution:", x)
fig.tight_layout()
fig.savefig("fig.pdf")
fig.savefig("fig.png", dpi=150)
