"""Numerical cross-check of PackingRoots.lean at three fixed diameters.

Use the original, unscaled pressure from the independent energy derivative.
These are sampled roots, not validated uncertainty limits.
"""
import mpmath as mp
from check_isobars import prepare, table

BRACKETS = [
    ("0.115", "0.1158"),
    ("0.3424", "0.3436"),
    ("0.534", "0.535"),
    ("0.7902", "0.7908"),
    ("0.9788", "0.9812"),
    ("0.999479", "0.999481"),
]


def main():
    rows = []
    for case, diameter in [("lower", mp.mpf("4.436006988880")),
                           ("integrated", None),
                           ("upper", mp.mpf("4.436008988880"))]:
        d, pressure = prepare("n-octane", 100, diameter)
        scale = mp.pi * mp.mpf("2.6253") * d**3 * mp.mpf("6.02214076e-7") / 6
        for i, (a, b) in enumerate(BRACKETS, 1):
            l, h = mp.mpf(a), mp.mpf(b)
            pl, ph = pressure(l, "full"), pressure(h, "full")
            direction = (-1)**(i+1)
            assert pl*direction < 0 < ph*direction
            while h-l > mp.mpf("1e-16"):
                z = (l+h)/2
                if pressure(z, "full")*direction > 0:
                    h = z
                else:
                    l = z
            z = (l+h)/2
            rows.append([case, mp.nstr(d, 18), i, a, b, mp.nstr(z, 15),
                         mp.nstr(z/scale, 14), mp.nstr(pl, 9), mp.nstr(ph, 9)])
    table("packing_roots.csv",
          "case d_A root eta_lo eta_hi eta_numeric c_mol_m3 residual_lo_Pa residual_hi_Pa",
          rows)


if __name__ == "__main__":
    main()
