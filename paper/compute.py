#!/usr/bin/env python3
"""Hermetic pure-stdlib exact rational finite-example checks for Draft 1 of
'Four Affine Diameters at a Minkowski Center and Five Near It'.

Uses pure Python stdlib only (zero third-party imports; zero reads of manuscript
or manifest files) to run finite illustrative calculations from first principles:
1. Exact rational d-simplices Delta_d for d in {2, 3, 4, 5}: barycenter p,
   exact Minkowski asymmetry ratio r = d, exact count m = d + 1 of maximizing
   radial directions, and exact affine-diameter count N(p) = 2^d - 1.
2. Exact rational triangular bipyramid P = conv{(2,0,0), (-1,2,0), (-1,-2,0),
   (0,0,1), (0,0,-1)}: exact facets of P and difference body D = P - P,
   exact Minkowski center p = (0,0,0) with r = 2 and m = 3, exact finite
   example counts N(q) = 4 across 5 tested axial points (including p = (0,0,0)),
   exact finite example counts N(q) = 5 across 33 tested off-axis rational
   probes (including the 24 lattice points at spacing 1/20, the 8 plotted
   equatorial probes, and (-1/4,0,0)), and the exact Barany-Hug-Schneider
   volume mean N_a(P) = 5. These are finite computational illustrations rather
   than a universal sharpness proof over all of int P.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction
import itertools

# First Party
from ouropen_emit import Emitter


def _sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def _add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def _scale(s, a):
    return tuple(s * x for x in a)


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def _cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def _tet_vol6(a, b, c, d):
    """Exact 6 * volume of tetrahedron conv{a, b, c, d}."""
    val = _dot(_sub(b, a), _cross(_sub(c, a), _sub(d, a)))
    return -val if val < 0 else val


def _polytope_facets_3d(pts):
    """Exact outward-normal facet list [(n, rhs, idx_tuple)] for a 3-polytope."""
    zero = (Fraction(0), Fraction(0), Fraction(0))
    facets = []
    for idxs in itertools.combinations(range(len(pts)), 3):
        a, b, c = pts[idxs[0]], pts[idxs[1]], pts[idxs[2]]
        n = _cross(_sub(b, a), _sub(c, a))
        if n == zero:
            continue
        rhs = _dot(n, a)
        vals = [_dot(n, p) - rhs for p in pts]
        if all(v <= 0 for v in vals):
            pass
        elif all(v >= 0 for v in vals):
            n = tuple(-x for x in n)
            rhs = -rhs
        else:
            continue
        if not any(
            _cross(n, m) == zero and _dot(n, m) > 0 for m, _, _ in facets
        ):
            on_face = tuple(i for i, p in enumerate(pts) if _dot(n, p) == rhs)
            facets.append((n, rhs, on_face))
    return facets


def _solve_chord_3d(verts_f, verts_g, q):
    """Exact rational chord [a, b] with a in conv(F), b in conv(G), q in (a, b)."""
    verts = list(verts_f) + list(verts_g)
    k = len(verts)
    nf = len(verts_f)
    mat = [[verts[r][row] for r in range(k)] + [q[row]] for row in range(3)]
    mat.append([Fraction(1)] * k + [Fraction(1)])
    pivots = []
    r0 = 0
    for col in range(k):
        piv = None
        for r in range(r0, 4):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[r0], mat[piv] = mat[piv], mat[r0]
        pv = mat[r0][col]
        mat[r0] = [x / pv for x in mat[r0]]
        for r in range(4):
            if r != r0 and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [mat[r][c] - fac * mat[r0][c] for c in range(k + 1)]
        pivots.append(col)
        r0 += 1
    if any(mat[r][k] != 0 for r in range(r0, 4)):
        return None
    if len(pivots) != k:
        raise AssertionError('Degenerate face-pair system in 3D witness')
    sol = [mat[i][k] for i in range(k)]
    if any(x < 0 for x in sol):
        return None
    t = sum(sol[:nf], Fraction(0))
    if t <= 0 or t >= 1:
        return None
    a = tuple(
        sum(sol[i] * verts_f[i][c] for i in range(nf)) / t for c in range(3)
    )
    b = tuple(
        sum(sol[nf + j] * verts_g[j][c] for j in range(len(verts_g)))
        / (Fraction(1) - t)
        for c in range(3)
    )
    return tuple(sorted([a, b]))


def _antipodal_pairs_3d(verts):
    """All antipodal face pairs (F, G) read from facets of D = P - P."""
    diff_pts = sorted({_sub(a, b) for a in verts for b in verts})
    diff_facets = _polytope_facets_3d(diff_pts)
    pairs = set()
    for n, rhs_d, _ in diff_facets:
        vals = [_dot(n, v) for v in verts]
        mx = max(vals)
        mn = min(vals)
        assert mx - mn == rhs_d
        f_max = tuple(i for i, v in enumerate(vals) if v == mx)
        f_min = tuple(i for i, v in enumerate(vals) if v == mn)
        pairs.add(tuple(sorted([f_max, f_min])))
    return diff_facets, sorted(pairs)


def _count_diameters_3d(verts, pairs, q):
    """Return {chord: {kind}} for all affine diameters through interior point q."""
    chords = {}
    for f_idx, g_idx in pairs:
        ch = _solve_chord_3d(
            [verts[i] for i in f_idx],
            [verts[j] for j in g_idx],
            q,
        )
        if ch is not None:
            kind = 'vf' if (len(f_idx) == 1 or len(g_idx) == 1) else 'ee'
            chords.setdefault(ch, set()).add(kind)
    return chords


def box1_bipyramid_witness():
    verts = [
        (Fraction(2), Fraction(0), Fraction(0)),
        (Fraction(-1), Fraction(2), Fraction(0)),
        (Fraction(-1), Fraction(-2), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(0), Fraction(-1)),
    ]
    _, pairs = _antipodal_pairs_3d(verts)
    center = (Fraction(0), Fraction(0), Fraction(0))
    nearby = (Fraction(-1, 10), Fraction(0), Fraction(0))
    n_center = len(_count_diameters_3d(verts, pairs, center))
    n_nearby = len(_count_diameters_3d(verts, pairs, nearby))
    assert n_center == 4 and n_nearby == 5
    return n_center, n_nearby


def _verify_simplices(em: Emitter):
    """Verify exact rational d-simplices Delta_d for d = 2, 3, 4, 5."""
    rows = []
    diam_by_d = {}
    for d in (2, 3, 4, 5):
        verts = [tuple(Fraction(0) for _ in range(d))] + [
            tuple(Fraction(1 if j == i else 0) for j in range(d))
            for i in range(d)
        ]
        inv = Fraction(1, d + 1)
        p = tuple(inv for _ in range(d))
        r = Fraction(d)
        max_rays = 0
        for i, v in enumerate(verts):
            y = _sub(p, _scale(Fraction(1) / r, _sub(v, p)))
            bary = [Fraction(1) - sum(y, Fraction(0))] + list(y)
            em.check(
                f'simplex_d{d}_ray_{i}',
                all(c >= 0 for c in bary) and bary[i] == 0,
                f'vertex {i} reflected onto opposite facet at r={d}',
            )
            max_rays += 1
        em.check(
            f'simplex_d{d}_max_rays',
            max_rays == d + 1,
            f'max_rays={max_rays}',
        )
        unoriented_chords = set()
        for mask in range(1, (1 << (d + 1)) - 1):
            s_idx = [i for i in range(d + 1) if (mask >> i) & 1]
            c_idx = [i for i in range(d + 1) if not ((mask >> i) & 1)]
            a = tuple(
                sum(verts[i][k] for i in s_idx) / Fraction(len(s_idx))
                for k in range(d)
            )
            b = tuple(
                sum(verts[i][k] for i in c_idx) / Fraction(len(c_idx))
                for k in range(d)
            )
            lam = Fraction(len(s_idx), d + 1)
            comb = _add(_scale(lam, a), _scale(Fraction(1) - lam, b))
            assert comb == p
            unoriented_chords.add(tuple(sorted([a, b])))
        n_diam = len(unoriented_chords)
        em.check(
            f'simplex_d{d}_diameters',
            n_diam == (1 << d) - 1,
            f'N(p)={n_diam}',
        )
        diam_by_d[d] = n_diam
        rows.append(
            f'${d}$ & ${d}$ & ${max_rays}$ & ${n_diam}$ & ${d + 1}$ \\\\'
        )
    return rows, diam_by_d


def _verify_bipyramid(em: Emitter):
    """Exact rational finite-example checks for the triangular bipyramid P."""
    verts = [
        (Fraction(2), Fraction(0), Fraction(0)),
        (Fraction(-1), Fraction(2), Fraction(0)),
        (Fraction(-1), Fraction(-2), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(0), Fraction(-1)),
    ]
    facets = _polytope_facets_3d(verts)
    diff_facets, pairs = _antipodal_pairs_3d(verts)
    vf_pairs = [p for p in pairs if len(p[0]) == 1 or len(p[1]) == 1]
    ee_pairs = [p for p in pairs if len(p[0]) == 2 and len(p[1]) == 2]
    em.check(
        'bipyramid_pair_partition',
        len(vf_pairs) + len(ee_pairs) == len(pairs),
        f'vf={len(vf_pairs)}, ee={len(ee_pairs)}, total={len(pairs)}',
    )

    r = Fraction(2)
    tight_verts = 0
    for idx, v in enumerate(verts):
        reflected = _scale(Fraction(-1) / r, v)
        slacks = [rhs - _dot(n, reflected) for n, rhs, _ in facets]
        em.check(
            f'bipyramid_minkowski_v{idx}',
            all(s >= 0 for s in slacks),
            f'vertex {idx} reflected at r=2 lies in P',
        )
        if any(s == 0 for s in slacks):
            tight_verts += 1
    em.check(
        'bipyramid_three_maximizers',
        tight_verts == 3,
        f'tight_verts={tight_verts}',
    )

    for idx, (n, rhs, _) in enumerate(facets):
        h_pos = max(_dot(n, v) for v in verts)
        h_neg = max(_dot(tuple(-c for c in n), v) for v in verts)
        em.check(
            f'bipyramid_support_facet_{idx}',
            h_pos <= r * h_neg,
            f'h(n)={h_pos} <= 2*h(-n)={r * h_neg}',
        )

    vol6_p = _tet_vol6(verts[0], verts[1], verts[2], verts[3]) + _tet_vol6(
        verts[0], verts[1], verts[2], verts[4]
    )
    sum_vol6 = Fraction(0)
    for f_idx, g_idx in pairs:
        pts4 = [verts[i] for i in f_idx] + [verts[j] for j in g_idx]
        assert len(pts4) == 4
        sum_vol6 += _tet_vol6(pts4[0], pts4[1], pts4[2], pts4[3])
    mean_n = sum_vol6 / vol6_p
    em.check(
        'bipyramid_bhs_mean_exact',
        mean_n == Fraction(5),
        f'N_a(P)={mean_n}',
    )

    named_probes = [
        (
            'Minkowski center',
            (Fraction(0), Fraction(0), Fraction(0)),
            '$(0, 0, 0)$',
        ),
        (
            'Symmetry axis',
            (Fraction(0), Fraction(0), Fraction(1, 10)),
            '$(0, 0, 1/10)$',
        ),
        (
            'Off-axis ($-x$)',
            (Fraction(-1, 10), Fraction(0), Fraction(0)),
            '$(-1/10, 0, 0)$',
        ),
        (
            'Off-axis ($+x$)',
            (Fraction(1, 10), Fraction(0), Fraction(0)),
            '$(1/10, 0, 0)$',
        ),
        (
            'Off-axis ($+y$)',
            (Fraction(0), Fraction(1, 10), Fraction(0)),
            '$(0, 1/10, 0)$',
        ),
        (
            'Generic interior',
            (Fraction(-1, 10), Fraction(1, 20), Fraction(1, 30)),
            '$(-1/10, 1/20, 1/30)$',
        ),
    ]
    probe_rows = []
    for idx, (label, q, coord_tex) in enumerate(named_probes):
        em.check(
            f'bipyramid_named_interior_{idx}',
            all(_dot(n, q) < rhs for n, rhs, _ in facets),
            label,
        )
        ch = _count_diameters_3d(verts, pairs, q)
        n_tot = len(ch)
        n_vf = sum(1 for kinds in ch.values() if 'vf' in kinds)
        n_ee = sum(
            1 for kinds in ch.values() if 'ee' in kinds and 'vf' not in kinds
        )
        probe_rows.append(
            f'{label} & {coord_tex} & ${n_vf}$ & ${n_ee}$ & ${n_tot}$ \\\\'
        )

    axial_z = [
        Fraction(-2, 5),
        Fraction(-1, 10),
        Fraction(0),
        Fraction(1, 10),
        Fraction(2, 5),
    ]
    for idx, z in enumerate(axial_z):
        q = (Fraction(0), Fraction(0), z)
        ok_int = all(_dot(n, q) < rhs for n, rhs, _ in facets)
        n_val = len(_count_diameters_3d(verts, pairs, q))
        em.check(
            f'bipyramid_axial_{idx}',
            ok_int and n_val == 4,
            f'z={z}, N={n_val}',
        )

    off_axis_pts = []
    for sx in (-1, 0, 1):
        for sy in (-1, 0, 1):
            if sx == 0 and sy == 0:
                continue
            for sz in (-1, 0, 1):
                off_axis_pts.append(
                    (Fraction(sx, 20), Fraction(sy, 20), Fraction(sz, 20))
                )
    # Include all 8 plotted Figure 2A equatorial probes and Hero Panel B point (-1/4, 0, 0)
    figure_off_axis_pts = [
        (Fraction(-1, 10), Fraction(0), Fraction(0)),
        (Fraction(1, 10), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1, 10), Fraction(0)),
        (Fraction(0), Fraction(-1, 10), Fraction(0)),
        (Fraction(1, 10), Fraction(1, 20), Fraction(0)),
        (Fraction(1, 10), Fraction(-1, 20), Fraction(0)),
        (Fraction(-1, 10), Fraction(1, 20), Fraction(0)),
        (Fraction(-1, 10), Fraction(-1, 20), Fraction(0)),
        (Fraction(-1, 4), Fraction(0), Fraction(0)),
    ]
    for q in figure_off_axis_pts:
        if q not in off_axis_pts:
            off_axis_pts.append(q)
    for idx, q in enumerate(off_axis_pts):
        ok_int = all(_dot(n, q) < rhs for n, rhs, _ in facets)
        n_val = len(_count_diameters_3d(verts, pairs, q))
        em.check(
            f'bipyramid_off_axis_{idx}',
            ok_int and n_val == 5,
            f'q={q}, N={n_val}',
        )

    n_c, n_n = box1_bipyramid_witness()
    em.check(
        'box1_witness_replay',
        n_c == 4 and n_n == 5,
        f'center={n_c}, nearby={n_n}',
    )

    return {
        'facets': len(facets),
        'diff_facets': len(diff_facets),
        'pairs': len(pairs),
        'vf_pairs': len(vf_pairs),
        'ee_pairs': len(ee_pairs),
        'mean_n': mean_n.numerator,
        'axial_count': len(axial_z),
        'off_axis_count': len(off_axis_pts),
        'probe_rows': probe_rows,
    }


def main():
    em = Emitter()
    simplex_rows, diam_by_d = _verify_simplices(em)
    bip = _verify_bipyramid(em)
    total_checks = len(em.checks)

    em.emit('bipyramidFacets', bip['facets'], note='facets of triangular bipyramid P')
    em.emit('bipyramidDiffFacets', bip['diff_facets'], note='facets of difference body D = P - P')
    em.emit('bipyramidAntipodalPairs', bip['pairs'], note='antipodal face pairs of P')
    em.emit('bipyramidVertexFacetPairs', bip['vf_pairs'], note='vertex-facet antipodal pairs of P')
    em.emit('bipyramidEdgeEdgePairs', bip['ee_pairs'], note='opposite slant-edge antipodal pairs of P')
    em.emit('bipyramidMeanN', bip['mean_n'], note='exact Barany-Hug-Schneider mean N_a(P)')
    em.emit('bipyramidAxialVerified', bip['axial_count'], note='axial probes verified at N = 4')
    em.emit('bipyramidOffAxisVerified', bip['off_axis_count'], note='off-axis interior probes verified at N = 5')
    em.emit('simplexThreeDiameters', diam_by_d[3], note='exact N(p) = 2^3 - 1 = 7 for 3-simplex')
    em.emit('simplexFourDiameters', diam_by_d[4], note='exact N(p) = 2^4 - 1 = 15 for 4-simplex')
    em.emit('simplexFiveDiameters', diam_by_d[5], note='exact N(p) = 2^5 - 1 = 31 for 5-simplex')
    em.emit('totalChecks', total_checks, note='total exact rational checks passed in compute.py')
    em.emit_table('simplexRows', '\n'.join(simplex_rows))
    em.emit_table('bipyramidRows', '\n'.join(bip['probe_rows']))
    em.save()


if __name__ == '__main__':
    main()
