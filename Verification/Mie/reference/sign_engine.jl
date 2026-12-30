# Optional external check against the IsmailThermoEngine GL10 implementation.
# Each line prints sigma, lambda_r, epsilon/k_B, T, cutoff, diameter, and
# the exact binary64 rationals for the last two outputs.
import SoftSAFTBackend as E

for (sigma, r, e, T) in [(3.7412, 12.65, 153.36, 150.0), (4.4696, 17.378, 369.18, 400.0)]
    C = E.mie_prefactor(r, 6.0)
    b = E.saftvrmie_lower_integral_limit_feos(6.0, r, C * e / T)
    d = E.saftvrmie_hs_diameter_bh(sigma, e, r, 6.0, C, T; feos_lower_limit=true)
    println((sigma, r, e, T, b, d, Rational(b), Rational(d)))
end
