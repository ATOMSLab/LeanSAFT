using SoftSAFTBackend, JSON3, SHA, Printf
const E=SoftSAFTBackend
const base=dirname(dirname(pathof(E)))
const db=joinpath(base,"refs","feos","parameters","saftvrmie","lafitte2013.json")
const s=JSON3.read(read(joinpath(@__DIR__,"julia.json"),String))
@assert bytes2hex(sha256(read(db))) == s.db_sha256
@assert bytes2hex(sha256(read(joinpath(base,"src","core","saftvrmie.jl")))) ==
    "b2f62da9041adbd484d763928844a0d3b79ac04aff8572522ffa236a6ffd4d46"

function measure(name,T,c,d)
    model=E.feos_saftvrmie_model(db,[name])
    state=E.saftvrmie_state(model,T,c,[one(T)])
    state.diameter_A[1]=d
    t=E.saftvrmie_terms(state,T)
    (t.packing_fraction,t.hard_chain,t.dispersion,t.hard_sphere)
end
setprecision(BigFloat,256) do
    open(ARGS[2],"w") do out
        println(out,"fluid,c,eta,chain,dispersion,spheres")
        for line in readlines(ARGS[1])[2:end]
            name,T,c,d=split(line,",")
            values=measure(name,parse(BigFloat,T),parse(BigFloat,c),parse(BigFloat,d))
            println(out,join((name,c,map(x->@sprintf("%.20g",x),values)...),","))
        end
    end
end
