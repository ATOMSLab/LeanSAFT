using SoftSAFTBackend, JSON3, SHA
const E=SoftSAFTBackend
const project=dirname(dirname(pathof(E)))
const db=joinpath(project,"refs","feos","parameters","saftvrmie","lafitte2013.json")
const snapshot=JSON3.read(read(joinpath(@__DIR__,"julia.json"),String))
@assert bytes2hex(sha256(read(db))) == snapshot.db_sha256
@assert bytes2hex(sha256(read(joinpath(project,"src","core","saftvrmie.jl")))) == snapshot.source_sha256

# Independent density and diameter directions, temperature is fixed.
function evaluate(model,T,c,d)
    const2(x)=E.hyperdual2_constant(Float64,x,2)
    seed(x,i)=E.hyperdual2_seed(Float64,x,i,2)
    temp=const2(T)
    state=E.saftvrmie_state(model,temp,seed(c,1),[const2(1.0)])
    state.diameter_A[1]=seed(d,2)
    t=E.saftvrmie_terms(state,temp)
    as=E.saftvrmie_association_term(model,state,temp)
    a=t.hard_sphere+t.hard_chain+t.dispersion+as.a
    p=c*E.R_J_MOL_K*T*(1+c*a.gradient[1])
    pd=c^2*E.R_J_MOL_K*T*a.hessian[1,2]
    hs=c^2*E.R_J_MOL_K*T*t.hard_sphere.gradient[1]
    eta=t.packing_fraction.value
    expected_hs=c*E.R_J_MOL_K*T*state.m[1].value*(4eta-2eta^2)/(1-eta)^3
    @assert isapprox(hs,expected_hs;rtol=1e-9,atol=1e-5)
    return (;d,p,pd,hs,eta=t.packing_fraction.value,assoc=as.a.value)
end

function one(v,target)
    model=E.feos_saftvrmie_model(db,[String(v.name)])
    T=v.T
    ref=E.saftvrmie_state(model,T,1.0,[1.0])
    m=ref.m[1]
    d=ref.diameter_A[1]
    @assert d==v.d
    lines=readlines(joinpath(@__DIR__,"benchmark.csv"))
    column=only(findall(==("d_reference_A"),split(lines[1],',')))
    record=only(filter(x->startswith(x,v.name*",") && occursin(",feos,",x),lines))
    d_reference=parse(Float64,split(record,',')[column])
    c=round(target/(pi/6*E.NA/1e30*m*d^3))
    refpoint=evaluate(model,T,c,d_reference)
    baseline=E.pressure(model,T,c,[1.0])
    z=evaluate(model,T,c,d)
    @assert isapprox(z.p,baseline;rtol=1e-9,atol=1e-3)
    @assert isapprox(pi/6*E.NA/1e30*m*c*d^3,z.eta;rtol=1e-13)
    probes=[evaluate(model,T,c,d+j*1e-6) for j in -10:10]
    fd=(last(probes).p-first(probes).p)/2e-5
    @assert isapprox(fd,z.pd;rtol=1e-5,atol=1e-3)
    max_dp=max(abs(first(probes).p-z.p),abs(last(probes).p-z.p))
    println((v.name,T,c,z.eta,baseline,max_dp,refpoint.p-z.p))
    (;name=v.name,T,c,m,target,baseline,z,refpoint,probes,fd,max_dp)
end

rows=[one(v,t) for v in snapshot.results if v.feos for t in (0.01,0.40)]
open(joinpath(@__DIR__,"sensitivity.json"),"w") do io
    JSON3.pretty(io,rows)
end
