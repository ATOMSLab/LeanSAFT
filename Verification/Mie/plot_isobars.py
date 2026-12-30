"""Plot actual roots. No line segment joins samples across a pole."""
import csv
import gzip
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import numpy as np
from bifurcation import HERE, PARAM, EOS, MASK

plt.rcParams.update({"font.size":10,"axes.spines.top":False,"axes.spines.right":False,
                     "axes.edgecolor":"#bbc5cb","text.color":"#142e42",
                     "axes.labelcolor":"#142e42","xtick.color":"#375569","ytick.color":"#375569"})
blue,red,grey,gold = "#00577a","#cd4423","#90999f","#ecb128"
with gzip.open(HERE/"isobars.csv.gz","rt") as f:
    points = list(csv.DictReader(f))
with (HERE/"turns.csv").open() as f:
    folds = list(csv.DictReader(f))

def series(fluid,mode):
    return np.array([[float(t[k]) for k in ("Tr","Vr","eta","slope_sign")]
        for t in points if t["fluid"]==fluid and t["mask"]==mode]).T

def style(ax):
    ax.grid(color="#e5ebef",lw=.65)
    ax.set_axisbelow(True)
    ax.set_xlabel("Reduced temperature   T / T$_c$")
    ax.set_ylabel("Reduced volume   V / V$_c$")
    ax.set_xlim(.045,3.02)

def dots(ax,fluid,zoom):
    x,y,z,s = series(fluid,"full")
    for group,col in [(z>=1,grey),((z<1)&(s>0),blue),((z<1)&(s<0),red)]:
        ax.scatter(x[group],y[group],s=7 if zoom else 3.8,color=col,linewidths=0,zorder=3)
    for p in folds:
        if p["fluid"]==fluid:
            ax.scatter(float(p["Tr"]),float(p["Vr"]),s=54,color=gold,edgecolor="#252b2e",zorder=4)

def overview():
    fig,grid = plt.subplots(2,2,figsize=(12.2,9.7),gridspec_kw={"height_ratios":[1.3,1]})
    fig.subplots_adjust(left=.085,right=.974,bottom=.125,top=.85,hspace=.4,wspace=.21)
    fig.text(.06,.954,"SAFT-VR Mie pressure roots at 1 atm",size=20,weight="bold")
    fig.text(.06,.919,"Independent calculation with Alsaifi et al. (2019) Table 1 parameters  •  numerical Barker–Henderson integrals",size=11)
    for i,fluid in enumerate(PARAM):
        a,b=grid[:,i]
        a.set_title(["a    Methane","b    n-Octane"][i],loc="left",weight="bold")
        style(a)
        a.set_yscale("log")
        a.set_ylim(.024,800)
        dots(a,fluid,False)
        style(b)
        dots(b,fluid,True)
        if i==0:
            b.set_title("c    Methane  /  high-density detail",loc="left",weight="bold")
            b.set_xlim(.42,.9)
            b.set_ylim(.146,.159)
            b.axvline(120/190.6,ls="--",lw=1,color="#718d99")
            b.text(.64,.1579,"120 K",fontsize=9)
        else:
            b.set_title("d    n-Octane  /  low-temperature folds",loc="left",weight="bold")
            b.set_xlim(.05,.365)
            b.set_ylim(.05,1.44)
            b.axvline(100/568.9,ls="--",lw=1,color="#718d99")
            b.text(.181,1.338,"100 K",fontsize=9)
            b.annotate("59.8 K",(.105,.283),(.071,.52),arrowprops=dict(arrowstyle="-",lw=.8))
            b.annotate("166.4 K",(.2926,.789),(.305,1.015),arrowprops=dict(arrowstyle="-",lw=.8))
    items=[Line2D([],[],marker="o",color=c,linestyle="none",label=t) for c,t in
           [(blue,"Positive pressure slope"),(red,"Negative pressure slope"),(grey,"Extension beyond η = 1"),(gold,"Selected turning points")]]
    fig.legend(handles=items,loc="upper center",bbox_to_anchor=(.5,.906),ncol=4,frameon=False)
    fig.text(.06,.046,"Slope refers to ∂P/∂c at fixed T. Grey points are algebraic continuations outside the packing domain.",size=10)
    fig.text(.06,.022,"Each point is a numerical root. Extra crossings close to unit packing are retained. Only selected density intervals have Lean proofs.",size=9)
    fig.savefig(HERE/"isobars.png",dpi=155)
    plt.close(fig)

def ablations():
    fig,grid=plt.subplots(2,2,figsize=(12.8,8.9),gridspec_kw={"height_ratios":[1,1]})
    fig.subplots_adjust(left=.12,right=.971,bottom=.12,top=.85,wspace=.25,hspace=.4)
    fig.text(.06,.95,"Which pressure roots survive deletion?",size=20,weight="bold")
    fig.text(.06,.91,"At 101,325 Pa, remove one Helmholtz contribution at a time. Keep segment count, contact moments and diameter fixed.",size=11)
    labels=["Full","− chain","− all dispersion","− first order","− second order","− third order","Hard spheres"]
    for j,(f,T) in enumerate(zip(PARAM,[120,100])):
        a,b=grid[:,j]
        eos=EOS(f,T)
        data=eos.scan()
        for ax in (a,b):
            ax.set_yticks(range(len(labels)),labels)
            ax.set_ylim(6.6,-.6)
            ax.grid(axis="y",color="#dce5e9")
            ax.set_axisbelow(True)
        a.set_xlim(-.025,1.02)
        a.set_xlabel("Packing fraction   η")
        a.set_title(["a    Methane at 120 K","b    n-Octane at 100 K"][j],loc="left",weight="bold")
        b.set_title(["c    Methane  /  beyond the packing pole","d    n-Octane  /  just below the packing pole"][j],loc="left",weight="bold")
        b.set_xlim((1.016,1.061) if not j else (.977,1.00045))
        b.set_xlabel("Packing fraction   η")
        b.tick_params(axis="x",labelsize=9)
        for ax in [a,b]:
            for key,z,s,err in data:
                if (ax==a and z>=1) or (j and z>=1): continue
                ax.scatter(z,list(MASK).index(key),color=blue if s>0 else red,
                           marker="o" if s>0 else "v",s=38 if ax==a else 52,edgecolor="white",lw=.45)
        a.axvline(1,color=grey,ls=":")
    fig.text(.06,.042,"Blue circles mark positive pressure slopes. Red triangles mark negative slopes. The lower panels magnify distinct numerical regimes.",size=10)
    fig.text(.06,.019,"Panel c is an algebraic extension. In panel d some roots are closer than the symbol width. See isobars.csv.gz for the numerical values.",size=9)
    fig.savefig(HERE/"ablations.png",dpi=155)
    plt.close(fig)

if __name__=="__main__":
    overview()
    ablations()
