# julia --startup-file=no --project=@v1.12 Execution/Reference/original.jl
using Clapeyron
@assert pkgversion(Clapeyron) == v"0.6.26"
println("fluid,diameter,T_K,d_A,p_Pa,v_mol_m3,l_mol_m3,dp_v_Pa,dp_l_Pa,alpha5,p5_Pa,alpha9500,p9500_Pa")
function check(name,T)
    for mode in ("ogSAFT","Chapman1990")
        model = ogSAFT([name])
        m = only(model.params.segment.values)
        t = T / only(model.params.epsilon.values)
        b = 1 + 0.33163t + 0.0010477t^2
        if mode == "Chapman1990"
            # At fixed T for a pure fluid, sigma only enters through d.
            # Change sigma locally to impose Eq. (3) with the original parameters.
            model.params.sigma.values[1,1] *= b / (b + 0.025337*(m-1)/m*t^2)
        end
        d = only(Clapeyron.d(model,1.0,T,[1.0])) * 1e10
        p,vl,vv = saturation_pressure(model,T)
        direct(c) = (Clapeyron.a_res(model,1/c,T,[1.0]),pressure(model,1/c,T))
        println(join((name,mode,T,d,p,1/vv,1/vl,pressure(model,vv,T)-p,pressure(model,vl,T)-p,
                      direct(5.0)...,direct(9500.0)...),","))
    end
end
check("butane",320.0)
check("ethanol",310.5)
