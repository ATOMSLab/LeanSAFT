import Clapeyron as C
using Printf
# Match only the diameter. Retain Clapeyron's own contact and chain routines.
function chain(name,T,c,d)
    model=C.SAFTVRMie([name])
    z=[1.0]
    V=1/c
    raw=C.data(model,V,T,z)
    ds=[d*1e-10]
    m=raw[end]
    e=C.ζ0123(model,V,T,z,ds)
    y,s3=C.ζ_X_σ3(model,V,T,z,ds,m)
    matched=(ds,raw[2],e,y,raw[5],s3,m)
    x=model.params.sigma.values[1,1]/ds[1]
    g=C.g_HS(model,V,T,z,x,y)
    (y,g,C.a_chain(model,V,T,z,matched),raw[1][1]*1e10,C.a_chain(model,V,T,z,raw))
end
open(ARGS[2],"w") do out
    println(out,"fluid,c,eta,g0,chain,default_d,default_chain")
    for line in readlines(ARGS[1])[2:end]
        name,T,c,d=split(line,",")
        values=chain(name,parse(Float64,T),parse(Float64,c),parse(Float64,d))
        println(out,join((name,c,values...),","))
    end
end
