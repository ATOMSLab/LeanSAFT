import Verification.Mie.Refined

namespace MieCheck.Examples

def showSat (name : String) (f : Fluid) (s q : Proposal) : IO Unit := do
  let b := band f
  let v := s.v.bounds f b
  let l := s.l.bounds f b
  let packet := [f.bh.T, f.bh.d₂, b.lo, b.hi, s.p.lo,s.p.hi,s.v.x.lo,s.v.x.hi,
    s.l.x.lo,s.l.x.hi,s.p.width,s.v.x.width,s.l.x.width,
    q.p.lo,q.p.hi,q.v.x.lo,q.v.x.hi,q.l.x.lo,q.l.x.hi,
    s.p.error q.p,s.v.x.error q.v.x,s.l.x.error q.l.x]
  let csv := String.intercalate "," (packet.map fun r => s!"{r.num}/{r.den}")
  IO.println s!"SAT,{name},{s.check f b && tighter s q f},{csv},{⌊v.slope.lo⌋},{⌊l.slope.lo⌋}"

#eval showSat "n-butane" n_butane butaneSat butaneGL
#eval showSat "ethanol" ethanol ethanolSat ethanolGL
#print axioms Fluid.along
#print axioms Phase.certify
#print axioms Proposal.certified
#print axioms finish
#print axioms refine_error
#print axioms butane_error
#print axioms ethanol_error
end MieCheck.Examples
