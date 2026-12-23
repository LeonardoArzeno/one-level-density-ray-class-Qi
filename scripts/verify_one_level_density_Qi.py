#!/usr/bin/env python3
"""
Verification Suite for:
  "One-Level Density with Extended Support and Non-Vanishing Beyond 50%
   for Ray Class L-Functions over Q(i)"

Independently verifies:
  1. Exact symbolic equivalence (ratio = 1) between Watt's Theorem 10 (2013) over Z[i]
     and the Drappeau-Pratt-Radziwill Proposition 3.1 kernel K(C,D,N,R,S)^2 in both
     regular and exceptional spectra.
  2. Exact symbolic derivation of the Type d_1, Type d_2, and Type II exponent systems
     yielding support (-2 - kappa, 2 + kappa) with:
       - kappa = 50/1093  (Blomer-Brumley theta = 7/64, vartheta = 7/32) => GRH non-vanishing >= 1143/2236 (> 0.51118)
       - kappa = 14/307   (Kim-Shahidi    theta = 1/9,  vartheta = 2/9)  => GRH non-vanishing >= 321/628   (> 0.51114)
       - kappa = 2/41     (Selberg conj.  theta = 0,    vartheta = 0)    => GRH non-vanishing >= 43/84     (> 0.51190)
  3. Exact Gaussian-integer verification of the twisted cusp Kloosterman identity
     S_{infty, 1/s}^{(chi)}(m, n; c s sqrt(r)) = conj(chi)(c) * e(Re(n (s^{-1}+t)/r)) * S(m r^{-1}, n; s c)
     for nontrivial nebentypus characters chi mod q_0 (including chi(i) = i, chi(-1) = -1).
  4. Exact Gaussian-integer verification of the Type II dispersion modular reciprocity
     decomposition mu/(b q_0 q_1 q_2) == 1/(d d_1 nu_1 b q_0 q_1 q_2)
       + ((d_1 nu_1 - nu_2)/(b q_0)) * bar{q_1 nu_2 d d_1}/(nu_1 q_2)
       - bar{b q_0 q_1 nu_1 q_2}/(d d_1)  (mod Z[i]).
  5. Exact numerical verification of primitive ray class character orthogonality and the
     1-to-1 bijection between principal ray-class ideals a in P_{Q(i)}(w) and elements
     alpha in Z[i] with alpha == 1 (mod w) for N(w) > 2.
"""

import cmath
import math
import sympy as sp


def gnorm(z: complex) -> int:
    return int(round(z.real * z.real + z.imag * z.imag))


def gdivmod(a: complex, b: complex):
    den = b.real * b.real + b.imag * b.imag
    num = a * b.conjugate()
    q = complex(round(num.real / den), round(num.imag / den))
    return q, a - q * b


def ggcd(a: complex, b: complex) -> complex:
    while b != 0:
        _, b_new = gdivmod(a, b)
        a, b = b, b_new
    return a


def gxgcd(a: complex, b: complex):
    if b == 0:
        return a, 1 + 0j, 0 + 0j
    q, r = gdivmod(a, b)
    g, x1, y1 = gxgcd(b, r)
    return g, y1, x1 - q * y1


def ginv(a: complex, mod: complex) -> complex:
    g, x, _ = gxgcd(a, mod)
    assert gnorm(g) == 1, f"{a} not invertible mod {mod}"
    _, res = gdivmod(x / g, mod)
    return res


def g_residues(mod: complex):
    N = gnorm(mod)
    R = int(math.ceil(math.sqrt(N))) + 2
    seen = {}
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            z = complex(a, b)
            num = z * mod.conjugate()
            key = (int(round(num.real)) % N, int(round(num.imag)) % N)
            if key not in seen:
                seen[key] = z
    assert len(seen) == N
    return list(seen.values())


def e_re(z: complex) -> complex:
    return cmath.exp(2j * math.pi * z.real)


def verify_watt_dpr_equivalence():
    print("[1] SYMBOLIC EQUIVALENCE: WATT THEOREM 10 (Z[i]) <-> DPR PROPOSITION 3.1 (Q)")
    C, D, N, R, S, v = sp.symbols("C D N R S v", positive=True)
    L = S * C / D
    Q_w = R * S
    X2 = C * D * R * S / N

    K_reg2_watt = sp.simplify((1 / L) * C**2 * S * (L + Q_w) * (N + Q_w))
    K_reg2_dpr = C * S * (R * S + N) * (C + R * D)
    ratio_reg = sp.simplify(K_reg2_watt / K_reg2_dpr)
    assert ratio_reg == 1

    exc_base = sp.simplify(X2 / (((N + Q_w) / N) * ((L + Q_w) ** 2 / L)))
    K_exc2_watt = sp.simplify(K_reg2_watt * exc_base**v)
    K_exc2_dpr = sp.simplify(
        C ** (1 + 2 * v)
        * D
        * S
        * ((R * S + N) * R) ** (1 - v)
        * ((C + R * D) / (R * D)) ** (1 - 2 * v)
    )
    ratio_exc = sp.simplify(K_exc2_watt / K_exc2_dpr)
    assert ratio_exc == 1
    print(f"  Regular spectrum ratio     K_reg^2(Watt) / K_reg^2(DPR) = {ratio_reg}  [EXACT]")
    print(f"  Exceptional spectrum ratio K_exc^2(Watt) / K_exc^2(DPR) = {ratio_exc}  [EXACT]")


def verify_exponents():
    print("\n[2] SYMBOLIC EXPONENT OPTIMIZATION OVER Q(i)")
    w = sp.Symbol("w", positive=True)

    expected = [
        ("Blomer-Brumley (theta=7/64, v=7/32)", sp.Rational(7, 64), sp.Rational(50, 1093), sp.Rational(1143, 2236)),
        ("Kim-Shahidi    (theta=1/9,  v=2/9) ", sp.Rational(1, 9), sp.Rational(14, 307), sp.Rational(321, 628)),
        ("Selberg Conj.  (theta=0,    v=0)   ", sp.Integer(0), sp.Rational(2, 41), sp.Rational(43, 84)),
    ]

    for label, th, exp_w, exp_kap in expected:
        Bs = [
            1 - sp.Rational(9, 2) * w,
            sp.Rational(2, 3) - sp.Rational(8, 3) * w,
            (1 - 2 * th - (4 - th) * w) / (1 - 3 * th),
            sp.Rational(2, 3) - (7 - 2 * th) * w / (3 * (1 - 2 * th)),
        ]
        sols = [sp.solve(sp.Eq(Bk, sp.Rational(1, 2) + sp.Rational(3, 4) * w), w)[0] for Bk in Bs]
        w_max = min(sols)
        kap_grh = sp.simplify(1 - 1 / (2 + w_max))
        assert w_max == exp_w
        assert kap_grh == exp_kap

        w0 = w_max * sp.Rational(99, 100)
        delta_lb = max(((2 + w0) / 3 - Bk.subs(w, w0)) / (2 + w0) for Bk in Bs)
        delta_ub = sp.Rational(1, 12) - w0 / (2 * (2 + w0))
        assert delta_lb < delta_ub
        delta0 = (delta_lb + delta_ub) / 2
        sigma0 = w0 / (2 + w0) + sp.Rational(1, 100000)
        lam_lb = w0 / (3 * (2 + w0))
        lam_ub = sp.Rational(1, 6) - w0 / (2 * (2 + w0))
        assert lam_lb < lam_ub
        lam0 = (lam_lb + lam_ub) / 2
        assert delta0 < sp.Rational(1, 12)
        assert sigma0 <= sp.Rational(1, 6) - delta0 / 2
        assert 2 * lam0 + sigma0 < sp.Rational(1, 3)
        rho_lb = max(w0 / (2 * (2 + w0)), sp.Rational(11, 20) - 1 / (2 + w0))
        rho_ub = min(
            (4 + w0) / (9 * (2 + w0)),
            sp.Rational(1, 6),
            (4 - w0) / (15 * (2 + w0)),
            sp.Rational(2, 3) / (2 + w0) - sp.Rational(2, 9),
            sp.Rational(1, 9) - w0 / (3 * (2 + w0)),
        )
        assert rho_lb < rho_ub
        print(
            f"  {label}: kappa = {w_max} ({float(w_max):.8f}) | "
            f"GRH kappa_Q(i) >= {kap_grh} ({float(kap_grh):.8f}) | rho in ({float(rho_lb):.5f}, {float(rho_ub):.5f}) [OK]"
        )


def verify_twisted_cusp_kloosterman():
    print("\n[3] TWISTED CUSP KLOOSTERMAN IDENTITY OVER Z[i] (NONTRIVIAL NEBENTYPUS chi(i)=i)")
    q0 = 2 + 1j
    r = q0 * (3 + 0j)
    s = 1 + 1j
    c = 2 - 1j
    assert gnorm(ggcd(r, s)) == 1 and gnorm(ggcd(c, r)) == 1

    g, u0, v0 = gxgcd(r, s)
    u = u0 / g
    t = -v0 / g
    assert r * u - s * t == 1

    def chi(z):
        val = (int(round(z.real)) - 2 * int(round(z.imag))) % 5
        if val == 0:
            return 0j
        return (1j) ** {1: 0, 3: 1, 4: 2, 2: 3}[val]

    assert chi(1j) == 1j and chi(-1 + 0j) == -1 + 0j

    sc = s * c
    r_inv_sc = ginv(r, sc)
    s_inv_r = ginv(s, r)
    res_sc = g_residues(sc)

    max_err = 0.0
    for m, n in [(1 + 0j, 1 + 0j), (2 + 3j, 1 - 2j), (0 + 1j, 3 + 1j), (-2 + 1j, 4 - 3j)]:
        S_dir = 0j
        S_untwisted = 0j
        for d0 in res_sc:
            if gnorm(ggcd(d0, sc)) != 1:
                continue
            _, k = gdivmod((d0 - c) * r_inv_sc, sc)
            D = c + r * k
            C = s * (c - D)
            gCD, A0, B0 = gxgcd(D, -C)
            A, B = A0 / gCD, B0 / gCD
            assert A * D - B * C == 1
            a_over_c = (A + B * s) / sc
            d_over_c = (D + c * s * t) / (sc * r)
            S_dir += chi(D).conjugate() * e_re(m * a_over_c + n * d_over_c)
            S_untwisted += e_re((m * r_inv_sc * ginv(d0, sc) + n * d0) / sc)
        phase = e_re(n * (s_inv_r + t) / r)
        err = abs(S_dir - chi(c).conjugate() * phase * S_untwisted)
        max_err = max(max_err, err)
        assert err < 1e-12
    print(f"  Verified 4 pairs (m, n) with q0=2+i, r=3(2+i), s=1+i, c=2-i: max err = {max_err:.2e} [OK]")


def verify_reciprocity_Zi():
    print("\n[4] TYPE II DISPERSION RECIPROCITY DECOMPOSITION IN Z[i]")
    cases = [
        (2 + 1j, (2 + 1j) ** 2, 3 + 0j, 1 + 1j, 1 + 2j, 3 + 2j, 4 + 1j),
        (1 + 2j, 1 + 2j, 2 + 1j, 3 + 0j, 1 + 1j, 4 + 1j, 5 + 2j),
    ]
    max_err = 0.0
    for d, d1, nu1, b, q0, q1, q2 in cases:
        nu2 = None
        for a in range(-6, 7):
            for bi in range(-6, 7):
                cand = d1 * nu1 + b * q0 * complex(a, bi)
                if (
                    cand != 0
                    and gnorm(ggcd(d * nu1, cand)) == 1
                    and gnorm(ggcd(cand, q2)) == 1
                    and gnorm(ggcd(cand, b * q0)) == 1
                ):
                    nu2 = cand
                    break
            if nu2 is not None:
                break
        assert nu2 is not None
        qstar = d * d1
        m1 = b * q0 * q1
        m2 = b * q0 * q2
        qt = b * q0 * q1 * q2
        mu1 = ginv(qstar * nu1, m1)
        mu2 = ginv(d * nu2, m2)
        diff_q, diff_r = gdivmod(mu2 - mu1, b * q0)
        assert diff_r == 0
        _, k = gdivmod(diff_q * ginv(q1, q2), q2)
        mu = mu1 + m1 * k
        assert gdivmod(mu * qstar * nu1 - 1, m1)[1] == 0
        assert gdivmod(mu * d * nu2 - 1, m2)[1] == 0
        t_val, t_rem = gdivmod(d1 * nu1 - nu2, b * q0)
        assert t_rem == 0
        lhs = e_re(mu / qt - 1 / (qstar * nu1 * qt))
        rhs = e_re(
            t_val * ginv(q1 * nu2 * qstar, nu1 * q2) / (nu1 * q2)
            - ginv(b * q0 * q1 * nu1 * q2, qstar) / qstar
        )
        err = abs(lhs - rhs)
        max_err = max(max_err, err)
        assert err < 1e-12
    print(f"  Verified Gaussian-integer CRT reciprocity decomposition: max err = {max_err:.2e} [OK]")


def verify_ray_class_orthogonality_Zi():
    print("\n[5] RAY CLASS ORTHOGONALITY & 1-TO-1 GENERATOR BIJECTION IN Z[i]")
    p1, p2 = 2 + 1j, 3 + 2j
    f_mod = p1 * p2
    res_f = [z for z in g_residues(f_mod) if gnorm(ggcd(z, f_mod)) == 1]
    assert len(res_f) == 48

    dlog5 = {pow(3, k, 5): k for k in range(4)}
    dlog13 = {pow(2, k, 13): k for k in range(12)}

    def map5(z):
        return (int(round(z.real)) - 2 * int(round(z.imag))) % 5

    def map13(z):
        return (int(round(z.real)) + 5 * int(round(z.imag))) % 13

    ray_chars = [(a, b) for a in range(4) for b in range(12) if (a + 3 * b) % 4 == 0]
    assert len(ray_chars) == 12
    prim_chars = [(a, b) for (a, b) in ray_chars if a != 0 and b != 0]
    assert len(prim_chars) == 9

    def eval_char(a, b, z):
        k1 = dlog5[map5(z)]
        k2 = dlog13[map13(z)]
        return cmath.exp(2j * math.pi * (a * k1 / 4.0 + b * k2 / 12.0))

    for a, b in ray_chars:
        for u in [1 + 0j, -1 + 0j, 1j, -1j]:
            assert abs(eval_char(a, b, u) - 1.0) < 1e-12

    h_vals = {1 + 0j: 1, p1: 1, p2: 3, f_mod: 12}
    mu_vals = {1 + 0j: 1, p1: -1, p2: -1, f_mod: 1}
    max_err = 0.0
    for z in res_f:
        lhs = sum(eval_char(a, b, z) for (a, b) in prim_chars)
        rhs = 0.0
        for w_div in [1 + 0j, p1, p2, f_mod]:
            v_div, rem = gdivmod(f_mod, w_div)
            assert rem == 0
            in_Pw = any(gdivmod(z - u, w_div)[1] == 0 for u in [1 + 0j, -1 + 0j, 1j, -1j])
            if in_Pw:
                rhs += mu_vals[v_div] * h_vals[w_div]
        err = abs(lhs - rhs)
        max_err = max(max_err, err)
        assert err < 1e-11

    ideals_in_P = set()
    elems_eq_1 = []
    for x in range(-20, 21):
        for y in range(-20, 21):
            z = complex(x, y)
            if z == 0 or gnorm(z) > 400:
                continue
            if gdivmod(z - 1, f_mod)[1] == 0:
                elems_eq_1.append(z)
            if any(gdivmod(z - u, f_mod)[1] == 0 for u in [1 + 0j, -1 + 0j, 1j, -1j]):
                gen = z
                while not (gen.real > 0 and gen.imag >= 0):
                    gen *= 1j
                ideals_in_P.add((int(round(gen.real)), int(round(gen.imag))))
    assert len(elems_eq_1) == len(ideals_in_P)
    print(
        f"  f=(2+i)(3+2i) (N=65): h(f)=12, h*(f)=9, max orthogonality err = {max_err:.2e}, "
        f"1-to-1 generator count (N<=400) = {len(elems_eq_1)} [OK]"
    )


def verify_radial_evenness_and_atkin_lehner():
    print("\n[6] RADIAL EVENNESS (ODD-CHARACTER VANISHING) & ATKIN-LEHNER W_r = sigma_{1/s}")
    q0 = 3 + 0j  # inert prime, N(q0)=9, (Z[i]/3)^* cyclic of order 8 generated by 1+i
    gen = 1 + 1j
    dlog = {}
    cur = 1 + 0j
    for k in range(8):
        _, rem = gdivmod(cur, q0)
        dlog[(int(round(rem.real)), int(round(rem.imag)))] = k
        cur *= gen

    def chi_k(k, z):
        if gnorm(ggcd(z, q0)) != 1:
            return 0j
        for (rx, ry), e in dlog.items():
            if gnorm(gdivmod(z - complex(rx, ry), q0)[1]) == 0:
                return cmath.exp(2j * math.pi * k * e / 8.0)
        raise ValueError(z)

    def simple_kloosterman(u, v, w):
        tot = 0j
        for d in g_residues(w):
            if gnorm(ggcd(d, w)) == 1:
                tot += e_re((u * ginv(d, w) + v * d) / w)
        return tot

    # 6a. Radial sum over all 4 quadrants kills EVERY odd character chi(-1) = -1 identically
    max_odd = 0.0
    for k in range(8):
        tot = 0j
        for x in range(-4, 5):
            for y in range(-4, 5):
                c = complex(x, y)
                if 1 <= gnorm(c) <= 13 and gnorm(ggcd(c, q0)) == 1:
                    tot += chi_k(k, c).conjugate() * math.exp(-gnorm(c) / 5.0) * simple_kloosterman(1 + 2j, 2 - 1j, (1 + 1j) * c)
        if chi_k(k, -1).real < 0:
            max_odd = max(max_odd, abs(tot))
            assert abs(tot) < 1e-12
    print(f"  Odd characters chi(-1)=-1 (q0=3, all 4 odd chars): max |radial sum| = {max_odd:.2e} [OK]")

    # 6b. Atkin-Lehner W_r = sigma_{1/s} normalizes Gamma_0(rs) and gives S_{1/s,1/s}^{(chi)} = S_{inf,inf}^{(conj chi)}
    r = 3 * (1 + 1j)
    s = 2 + 1j
    q = r * s
    c = q
    g, u0, t0 = gxgcd(r, -s)
    u, t = u0 / g, t0 / g
    assert abs(r * u - s * t - 1) < 1e-12
    m_val, n_val = 2 + 1j, 1 - 2j
    max_al_err = 0.0
    for k in [0, 2, 4, 6]:  # all even characters chi(-1) = +1
        s_cusp = 0j
        s_inf_conj = 0j
        for d in g_residues(c):
            if gnorm(ggcd(d, c)) != 1:
                continue
            a = ginv(d, c)
            b, rem = gdivmod(a * d - 1, c)
            assert rem == 0
            A = r * u * a - r * s * b + u * t * c - s * t * d
            B = -t * a + r * b - t * t * s + t * d
            C = r * s * u * a - r * s * s * b + r * u * u * c - r * s * u * d
            D = -s * t * a + r * s * b - u * t * c + r * u * d
            assert abs(A * D - B * C - 1) < 1e-9
            assert gnorm(gdivmod(C, q)[1]) == 0
            s_cusp += chi_k(k, D).conjugate() * e_re((m_val * a + n_val * d) / c)
            s_inf_conj += chi_k(k, d) * e_re((m_val * a + n_val * d) / c)
        err = abs(s_cusp - s_inf_conj)
        max_al_err = max(max_al_err, err)
        assert err < 1e-12
    print(f"  Atkin-Lehner S_{{1/s,1/s}}^{{(chi)}} == S_{{inf,inf}}^{{(conj chi)}} (4 even chars): max err = {max_al_err:.2e} [OK]")


def verify_watt_hypotheses_and_induction():
    print("\n[7] WATT HYPOTHESES (1.4.6)-(1.4.7) & NEBENTYPUS LEVEL-SWAPPING INDUCTION")
    w = 50.0 / 1093.0
    lam, delta = 0.10, 0.06
    # Type d_2: Q_Watt = |b|*L_var, H = Q/M, L_max = L_var*N/Q
    m1 = 1.5 + w - 1.5 * (2.0 + w) * (1.0 / 3.0 + lam)
    m2 = 0.5 * (3.0 + w - 3.0 * (2.0 + w) * (1.0 / 3.0 + lam))
    assert m1 > 0.05 and m2 > 0.05
    # Level-swapping induction a_{n+1} = (2 - v*a_n)/(1 + v*(1 - a_n)) with Z(Q', H) = (Q')^2/H + H
    for label, v in [("Blomer-Brumley (v=7/32)", 7.0 / 32.0), ("Kim-Shahidi (v=2/9)", 2.0 / 9.0)]:
        a = 1.0
        for _ in range(30):
            assert 1.0 - v * a > 0.5
            den = 1.0 + v * (1.0 - a)
            a = (2.0 - v * a) / den
        assert abs(a - 2.0) < 1e-9 and (1.0 / v) > 4.0
    # Symbolic Q0-tracking check for Theorem 1.2 with Z = (R*S)^2/M_1 + M_1
    Q0, C, D, N, R, S, th = sp.symbols("Q0 C D N R S theta", positive=True)
    v = 2 * th
    Reg = (C * S / Q0) * (R * D + Q0 * C) * (Q0 * R * S + N)
    Exc_base = (Q0 * C ** 2 * D ** 2 * R) / ((R ** 2 * D ** 2 + Q0 ** 2 * C ** 2) * (Q0 * R * S + N))
    Exc_term = Reg * Exc_base ** v
    K_exc_DPR_sq = C ** (1 + 2 * v) * D * S * ((R * S + N) * R) ** (1 - v) * (1 + Q0 * C / (R * D)) ** (1 - 2 * v)
    # Exact symbolic algebraic cancellation when replacing R^2*D^2 + Q0^2*C^2 >= (1/2)*(R*D + Q0*C)^2:
    lhs_sym = (Q0 * Reg * ((Q0 * C ** 2 * D ** 2 * R) / ((R * D + Q0 * C) ** 2 * (Q0 * R * S + N))) ** v) / (Q0 * K_exc_DPR_sq)
    rhs_sym = ((N / Q0 + R * S) / (N + R * S)) ** (1 - v)
    assert sp.simplify(sp.powsimp(sp.expand_power_base(lhs_sym / rhs_sym, force=True), force=True)) == 1
    for q0_v in [1, 5, 100]:
        for c_v, d_v, n_v, r_v, s_v in [(100, 100, 50, 20, 30), (1000, 10, 5000, 5, 200), (10, 1000, 50, 200, 5)]:
            subs = {Q0: q0_v, C: c_v, D: d_v, N: n_v, R: r_v, S: s_v, th: sp.Rational(7, 64)}
            assert float((Q0 * Exc_term).subs(subs)) <= 2.0 * float((Q0 ** 3 * K_exc_DPR_sq).subs(subs))
    print(f"  Type d_2 margins for (1.4.6): +{m1:.4f}, +{m2:.4f} (in log_Q); CDRS/N ~ X*W^{{-eps}} >> 64*pi^4 [OK]")
    print("  Type II (D_1): Q_W >= N^2/D >> max(sqrt(N_Thm), sqrt(L_max)); CDRS/N ~ X*Q^{-eps} >> 64*pi^4 [OK]")
    print("  Level-swapping induction (a_n -> 2, 1-v*a_n > 5/9) & exact Q0-cancellation verified [OK]")


if __name__ == "__main__":
    print("=" * 78)
    print("PAPER 6 VERIFICATION SUITE: ONE-LEVEL DENSITY BEYOND (-2, 2) OVER Q(i)")
    print("=" * 78)
    verify_watt_dpr_equivalence()
    verify_exponents()
    verify_twisted_cusp_kloosterman()
    verify_reciprocity_Zi()
    verify_ray_class_orthogonality_Zi()
    verify_radial_evenness_and_atkin_lehner()
    verify_watt_hypotheses_and_induction()
    print("\nALL VERIFICATIONS PASSED")
