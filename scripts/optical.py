"""Deterministic audit of the spin and current normalizations in a regular K sector.

No Monte Carlo or large-volume extrapolation.  Reproduce with one BLAS thread.
The comparisons use the spin basis, with no fermionic boundary input.
For L=5, also build the imaginary part of j|0> directly from all 20
single-boson hopping channels and compare every signed matrix element.
"""
from math import pi, sin
import platform

import numpy as np


def close(x, y, tol=3e-10):
    if not np.allclose(x, y, rtol=tol, atol=tol):
        raise AssertionError((x, y, np.max(np.abs(x-y))))


def ring(n):
    words = np.arange(2**n)
    bits = np.arange(n)[:, None]
    flips = words ^ (1 << bits)
    z = 2*((words >> bits) & 1)-1
    H = np.diag(-np.sum(z*np.roll(z, -1, axis=0), axis=0).astype(float))
    H[words, flips] = -1
    evals, U = np.linalg.eigh(H)
    assert evals[1]-evals[0] >= 1/n
    close(evals[0], -2/sin(pi/(2*n)))
    v = np.abs(U[:, 0])
    close(H@v, evals[0]*v)
    assert v.min() > 0 and (v[flips]/v).max() < 5
    zz = z*v
    zx = z*v[flips]
    for k in range(1, n):
        def determinant(offset):
            m = np.arange(k)
            return np.linalg.det(1/(n*np.sin(pi*(m-m[:, None]+offset)/n)))

        close(zz[0]@zz[k], determinant(0.5))
        close(zx[0]@zx[k], determinant(-1.5))
    print(f"ring L={n} E0={evals[0]:.9f} gap={evals[1]-evals[0]:.9f} "
          f"checked {2*(n-1)} determinants")
    return evals-evals[0], U, z, flips


def fourfold(v):
    x = np.outer(v, v).ravel()
    return np.outer(x, x).ravel()


def direct_current(u, z):
    # All four spin words on one line. For each row y, the neighboring column
    # x differs in exactly one bit. K_yx=-1, j_yx=i(P_y-P_x), T_yx=1.
    n = len(z)
    dim = len(u)
    assert n == 5
    v = fourfold(u[:, 0])
    pol = np.zeros_like(v, dtype=np.int8)
    for row in z:
        pol += ((1 + fourfold(row))//2).astype(np.int8)
    y = np.arange(len(v))
    velocity = np.zeros_like(v)
    contact = 0.
    for bit in range(4*n):
        x = y ^ (1 << bit)
        step = pol-pol[x]
        assert np.all(np.abs(step) == 1)
        velocity += step*v[x]
        contact += v@v[x]
    tensor = velocity.reshape((dim,)*4)
    for axis in range(4):
        tensor = np.moveaxis(np.tensordot(u.T, tensor, axes=(1, axis)), 0, axis)
    return contact/n, tensor.ravel()


def spectral_ground(e, u, z, nu):
    # All states of the four independent chains on a single line.
    a = (z*u[:, 0])@u
    amp = sum(fourfold(row) for row in a)
    pair = np.add.outer(e, e).ravel()
    delta = np.add.outer(pair, pair).ravel()
    dR = amp**2 * delta / (2*len(z))
    contact, velocity = direct_current(u, z)
    close(velocity, delta*amp/2)
    close(np.sum(dR), contact)
    F_j = contact - 2/len(z)*np.sum(delta*velocity**2/(delta**2+nu**2))
    F_p = np.sum(dR*(nu**2/(nu**2+delta**2)))
    close(F_j, F_p)
    print(f"direct hops={4*len(z)*len(delta)} signed elements={len(delta)} "
          f"contact={contact:.9f} F_direct={F_j:.9f}")
    return np.sum(dR), F_p


def thermal(e, u, z, flips, beta, m, nodes):
    # G_ij and its two time derivatives in one chain, with the full thermal trace.
    n = len(z)
    M = np.stack([(u.T*row)@u for row in z])
    M = M.reshape(n, -1)
    w = np.exp(-beta*e)
    Z = w.sum()
    contact = 4*sum(np.sum(u*u[f]*w) for f in flips)/(n*Z)
    diff = (e[:, None]-e).ravel()

    def correlations(tau):
        p = np.exp(-((beta-tau)*e[:, None]+tau*e)).ravel()/Z
        g, gp, gpp = [(M*(p*diff**k))@M.T for k in (0, 1, 2)]
        # Connected polarization, its derivative, and the physical current correlator.
        return np.array([np.sum(g**4)/4, np.sum(g**3*gp),
                         np.sum(3*g**2*gp**2+g**3*gpp)])/n

    close(-2*correlations(0)[1], contact)
    nu = m*2*pi/beta
    xs, ws = np.polynomial.legendre.leggauss(nodes)
    ys = beta*(1+xs)/2
    pp, _, jj = beta/2*((ws*np.cos(nu*ys))@np.stack([correlations(y) for y in ys]))
    F = contact-jj
    close(nu**2*pp, F)
    assert 0 < F < contact
    print(f"four-chain L={n} beta={beta:g} m={m} nodes={nodes} "
          f"contact={contact:.9f} F_JJ={F:.9f} F_PP={nu**2*pp:.9f}")
    return nu, contact, F


def main():
    print(f"Python={platform.python_version()} NumPy={np.__version__} float64, no random draws")
    for n in (5, 6, 7, 8):
        e, u, z, flips = ring(n)
        if n <= 6:
            for m in (1, 3):
                thermal(e, u, z, flips, beta=2.5, m=m, nodes=96)
        if n == 5:
            nu, contact, F = thermal(e, u, z, flips, beta=n**3, m=3, nodes=384)
            sum_rule, spectral = spectral_ground(e, u, z, nu)
            close(sum_rule, contact)
            close(F, spectral)
            print(f"four-chain ground terms={len(e)**4} sum_rule={sum_rule:.9f} "
                  f"F_spectral={spectral:.9f}")
    print("optical audit ok")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
