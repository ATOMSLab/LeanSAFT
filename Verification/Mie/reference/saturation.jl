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
    pc=E.R_J_MOL_K*T*(1+2c*a.gradient[1]+c^2*a.hessian[1,1])
    g=log(c)+a.value+p/(E.R_J_MOL_K*T*c)
    return (;c,p,pc,pd,g,ad=a.gradient[2])
end


# Solve the two equalities independently of the native saturation driver.
function solve(model,T,d,v,l)
    RT=E.R_J_MOL_K*T
    for i=1:24
        a,b=evaluate(model,T,v,d),evaluate(model,T,l,d)
        x=b.p-a.p
        y=(b.g-a.g)*RT
        @assert b.pc>0 && a.pc>0 && 0<v<l
        if abs(x)<2e-4 && abs(y)<1e-7
            return (;d,p=a.p,v,l,vapor=a,liquid=b)
        end
        dp=(y-x/l)/(1/v-1/l)
        v+=dp/a.pc
        l+=(dp-x)/b.pc
    end
    error("Newton iteration failed")
end
function one(name,T,v,l)
    model=E.feos_saftvrmie_model(db,[name])
    d=E.saftvrmie_state(model,T,1.0,[1.0]).diameter_A[1]
    lines=readlines(joinpath(@__DIR__,"benchmark.csv"))
    idx=only(findall(==("d_reference_A"),split(lines[1],',')))
    ref=parse(Float64,split(only(filter(x->startswith(x,name*",") && occursin(",feos,",x),lines)),',')[idx])
    base=solve(model,T,d,v,l)
    reference=solve(model,T,ref,base.v,base.l)
    println(name,base,reference)
    flush(stdout)
    sat=E.saturation_pure(model,T;guess=(rhoV=base.v,rhoL=base.l,p=base.p),density_tol=1e-10,
        global_hull_fallback=false,pressure_min=base.p*0.97,pressure_max=base.p*1.03,
        pressure_grid_points=9,density_grid_points=180,density_upper_packing_fraction=0.49)
    println(name," ",sat.status," ",sat.p_Pa," ",sat.rhoV," ",sat.rhoL)
    (;name,T,base,reference,native=(;status=string(sat.status),p=sat.p_Pa,v=sat.rhoV,l=sat.rhoL))
end
rows=[one("n-butane",320.,190.,9500.),one("ethanol",310.5,6.,16700.)]
open(joinpath(@__DIR__,"saturation.json"),"w") do io
    JSON3.pretty(io,rows)
end
