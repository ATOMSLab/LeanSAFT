using SoftSAFTBackend, JSON3, SHA, Printf
const E=SoftSAFTBackend
const project=dirname(dirname(pathof(E)))
const db=joinpath(project,"refs","feos","parameters","saftvrmie","lafitte2013.json")
const snapshot=JSON3.read(read(joinpath(@__DIR__,"julia.json"),String))
@assert bytes2hex(sha256(read(db))) == snapshot.db_sha256
@assert bytes2hex(sha256(read(joinpath(project,"src","core","saftvrmie.jl")))) == snapshot.source_sha256

# Independent density and diameter directions, temperature is fixed.
function evaluate(model,T,c,d)
    const2(x)=E.hyperdual2_constant(BigFloat,BigFloat(x),2)
    seed(x,i)=E.hyperdual2_seed(BigFloat,BigFloat(x),i,2)
    temp=const2(T)
    state=E.saftvrmie_state(model,temp,seed(c,1),[const2(1.0)])
    state.diameter_A[1]=seed(d,2)
    t=E.saftvrmie_terms(state,temp)
    as=E.saftvrmie_association_term(model,state,temp)
    a=t.hard_sphere+t.hard_chain+t.dispersion+as.a
    p=c*E.R_J_MOL_K*T*(1+c*a.gradient[1])
    pc=BigFloat(E.R_J_MOL_K)*T*(1+2*c*a.gradient[1]+c^2*a.hessian[1,1])
    hs=c^2*E.R_J_MOL_K*T*t.hard_sphere.gradient[1]
    eta=t.packing_fraction.value
    expected_hs=c*E.R_J_MOL_K*T*state.m[1].value*(4eta-2eta^2)/(1-eta)^3
    @assert isapprox(hs,expected_hs;rtol=1e-9,atol=1e-5)
    return (;c,p,pc,eta,a=a.value,hs=t.hard_sphere.value,chain=t.hard_chain.value,disp=t.dispersion.value)
end

# The standard solver used binary64. Near the extra root even one ulp
# of density is far too large for a useful pressure residual.
function check(row, label, d)
    name=String(row.name)
    model=E.feos_saftvrmie_model(db,[name])
    T=BigFloat(row.T)
    RT=BigFloat(E.R_J_MOL_K)*T
    v,l=BigFloat(row.base.v),BigFloat(row.base.l)
    F(a,q)=log(a.c)+a.a+q/(RT*a.c)
    for _ in 1:8
        a,b=evaluate(model,T,v,d),evaluate(model,T,l,d)
        x=b.p-a.p
        y=(F(b,b.p)-F(a,a.p))*RT
        dp=(y-x/l)/(1/v-1/l)
        v+=dp/a.pc
        l+=(dp-x)/b.pc
    end
    a,b=evaluate(model,T,v,d),evaluate(model,T,l,d)
    q=a.p
    @assert 0<v<l && a.pc>0 && b.pc>0
    @assert abs(b.p-q)<big"1e-20" && abs(F(a,q)-F(b,q))<big"1e-20"
    lo,hi,cap=name=="n-butane" ? (25300,25424,14000) : (38000,38800,22500)
    @assert l<cap<lo
    lo,hi=BigFloat(lo),BigFloat(hi)
    @assert evaluate(model,T,lo,d).p<q<evaluate(model,T,hi,d).p
    for _ in 1:196
        m=(lo+hi)/2
        if evaluate(model,T,m,d).p>q
            hi=m
        else
            lo=m
        end
    end
    x=evaluate(model,T,(lo+hi)/2,d)
    @assert 0<x.eta<1 && x.pc>0 && abs(x.p-q)<big"1e-10"
    @assert F(x,q)<F(a,q)
    # Grid is only a numerical diagnostic. Lean handles the continuum.
    grid=[evaluate(model,T,BigFloat(i)*cap/256,d) for i in 1:256]
    margin=minimum(F(z,q)-F(a,q) for z in grid)
    @assert margin>=0
    upper=E.density_scan_upper(model,Float64(T),[1.0],0.95)
    println(name," ",label," ",Float64(q)," ",Float64(x.c)," ",Float64(F(x,q)))
    flush(stdout)
    (name,label,T,d,q,v,l,F(a,q),cap,upper,margin,x.c,x.eta,x.p-q,x.pc,F(x,q),x.chain,x.hs,x.disp)
end

function run(output)
    rows=JSON3.read(read(joinpath(@__DIR__,"saturation.json"),String))
    data=[]
    for row in rows
        d=BigFloat(row.base.d)
        for (label,y) in [("recorded",d),("reference",BigFloat(row.reference.d)),
                          ("low",d-big"1e-6"),("high",d+big"1e-6")]
            push!(data,check(row,label,y))
        end
    end
    open(output,"w") do io
        println(io,"fluid,diameter_case,T_K,d_A,p_Pa,vapor_mol_m3,liquid_mol_m3,G_phase_RT,cap_mol_m3,scan095_mol_m3,min_grid_gap_RT,extra_mol_m3,extra_eta,extra_pressure_residual_Pa,extra_dpdc,extra_G_RT,extra_chain,extra_hs,extra_disp")
        for r in data
            # Preserve input diameter and root density for high-precision replay.
            fields=[y isa BigFloat && !(i in (4,12)) ? @sprintf("%.18g",y) : string(y)
                    for (i,y) in enumerate(r)]
            println(io,join(fields,","))
        end
    end
end
setprecision(BigFloat,256) do
    run(only(ARGS))
end
