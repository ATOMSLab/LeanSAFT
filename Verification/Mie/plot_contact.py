"""Illustrate the independent contact calculation at the recorded diameters."""
import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
with (HERE / "mechanism.csv").open() as file:
    roots = [r for r in csv.DictReader(file) if r["state"] == "extra_root"]


def scaled(z, x):
    s = 1-z
    return (-s**3*np.log(s) + z*(42-39*z+9*z**2-2*z**3)/6 +
            z*x*(z**3+6*z-12)/2 - 3*z**2*s*x**2/8 + z*x**3*(3+3*z-z**3)/6)


fig, (a,b) = plt.subplots(1,2,figsize=(10.5,4.05))
fig.subplots_adjust(left=.083, right=.978, bottom=.18, top=.83, wspace=.29)
for ax,title in [(a,"At the extra pressure roots"),(b,"Approach to the packing singularity")]:
    ax.set_title(title,loc="left",pad=12,fontsize=12,weight="bold")
    ax.spines[["top","right"]].set_visible(False)
    ax.axhline(0,color="#87939d",lw=.8)
    ax.set_xlabel("Segment packing fraction η",labelpad=7)
    ax.tick_params(labelsize=9)
    ax.grid(axis="y",color="#e0e7eb",lw=.55)
    ax.set_axisbelow(True)
for row,color,ls in zip(roots,["#075b89","#b64514"],["-","--"]):
    x,eta,L = map(float,[row["x"],row["eta"],row["log_g0"]])
    assert abs(scaled(eta,x)/(1-eta)**3-L) < 1e-9
    z = np.linspace(.5,.94,500)
    label = f'{row["fluid"]}   {row["T_K"]} K'
    a.plot(z,scaled(z,x)/(1-z)**3,ls,color=color,lw=2,label=label)
    a.scatter(eta,L,s=49,color=color,ec="white",lw=1,zorder=3)
    a.annotate(f"{L:.2f}",(eta,L),xytext=(-54,-5),textcoords="offset points",
               fontsize=10,color=color)
    z = np.linspace(.96,.999999,500)
    b.plot(z,1000*scaled(z,x),ls,color=color,lw=2)
    lim = 1000*5/6*(x-1)**2*(x+2)
    b.scatter(1,lim,s=45,fc="white",ec=color,lw=1.5,zorder=3)
    b.annotate(f"{lim:.2f}",(1,lim),xytext=(-40,0),textcoords="offset points",
               color=color,fontsize=10)
a.set(xlim=(.5,.95),ylim=(-82,9),ylabel=r"$L = \ln g_0$")
b.set(xlim=(.96,1.002),ylim=(-19,11),ylabel=r"$10^3\,(1-\eta)^3 L$")
b.set_xticks([.96,.97,.98,.99,1])
a.legend(loc="lower left",frameon=False,fontsize=9)
fig.savefig(HERE / "contact.png",dpi=160)
