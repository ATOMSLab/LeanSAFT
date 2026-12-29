# Optional reference regeneration with IsmailThermoEngine (SoftSAFTBackend 0.3.0-dev.4).
# Lean builds and tests use the fixed inputs and values in Execution/Pure.lean.
using SoftSAFTBackend, JSON3
const E=SoftSAFTBackend
const refs=joinpath(dirname(dirname(pathof(E))),"refs","feos","parameters")
function row(family,name,model,T,c)
    x=[1.0]
    z=E.residual_helmholtz_trho_hyperdual2(model,T,c,x)
    p=E.pressure(model,T,c,x)
    @assert isfinite(p) && isfinite(z.alpha)
    println(join((family,name,T,c,z.alpha,p),","))
    flush(stdout)
end
println("family,fluid,T_K,c_mol_m3,alpha_res,p_Pa")
soft=E.EosOptions{Float64}(eos_model="soft_saft",chain_cavity="blas_vega",crossover_mode="off")
for (name,m,s,e,mw,T,c) in [
    ("propane",2.002,4.019,246.03,44.0956,300.,1000.),
    ("n-butane",2.134,3.871,237.7,58.1222,320.,10200.),
    ("n-pentane",2.497,3.901,246.6,72.1488,360.,8800.),
    ("ethanol",1.74,3.635,234.8,46.0684,310.5,16940.722639184314)]
    comp=name=="ethanol" ? E.database_component("ethanol") :
        Component{Float64}(name=name,m=m,sigma_A=s,epsilon_K=e,molecular_weight_g_mol=mw)
    for rho in (5.,c)
        row("soft",name,make_model([comp];options=soft),T,rho)
    end
end
opt=E.EosOptions{Float64}(eos_model="pc_saft",crossover_mode="off")
for (name,T,c) in [("methane",150.,24500.),("ethane",240.,17000.),("propane",290.,13000.),
                    ("butane",320.,10200.),("pentane",360.,8800.),("hexane",390.,7600.),("ethanol",310.5,16700.)]
    db=joinpath(refs,"pcsaft",name=="ethanol" ? "gross2002.json" : "gross2001.json")
    comp=E.feos_pcsaft_component(E.feos_pcsaft_record(db,name))
    for rho in (5.,c)
        row("pc",name,make_model([comp];options=opt),T,rho)
    end
end
for (name,T,c) in [("methane",150.,24500.),("propane",300.,12000.),("n-butane",320.,9500.),
                    ("ethanol",310.5,16000.),("decane",400.,4400.)]
    model=E.feos_saftvrmie_model(joinpath(refs,"saftvrmie","lafitte2013.json"),[name])
    for rho in (5.,c)
        row("mie",name,model,T,rho)
    end
end
