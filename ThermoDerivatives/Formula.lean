module

public import LeanSAFT.Scalar

/-!
# TH-02 working equations

The algebraic right-hand sides use the same scalar interface as the EOS terms.
The derivative identities in this library concern their real interpretation.

Here `c = n/V`, `a = A/(nRT)` and `r` is the residual part of `a`.
Lower-case suffixes denote partials in (T,c). In the response formulas
`pT` and `pV` are partials in (T,V) at fixed amounts.
-/

@[expose] public section

namespace LeanSAFT.TH02.Formula

variable {α : Type*} [RationalLike α]

def z (c rc : α) := 1 + c*rc
def p (R T c rc : α) := c*R*T*z c rc
def pt (R T c rc rtc : α) := c*R*(z c rc + c*T*rtc)
def pc (R T c rc rcc : α) := R*T*(1 + 2*c*rc + c*c*rcc)
def s (n R T a at' : α) := -(n*R*(a + T*at'))
def u (n R T at' : α) := -(n*R*T*T*at')
def h (n R T at' Z : α) := n*R*T*(-(T*at') + Z)
def g (n R T a Z : α) := n*R*T*(a + Z)
def cv (n R T at' att : α) := -(n*R*T*(2*at' + T*att))

def isobarSlope (pT pV : α) := -pT / pV
def bulkT (V pV : α) := -V*pV
def heatP (T cv pT pV : α) := cv - T*pT*pT/pV
def bulkS (kt cp cv : α) := kt*cp/cv
def jouleThomson (T V slope cp : α) := (T*slope - V)/cp
def soundSq (V ks mass : α) := ks*V/mass

end LeanSAFT.TH02.Formula
