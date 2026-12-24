# EVIDENCE ONLY
import sys; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from margin_evidence import *
al=mpf('0.1'); be=mpf(997)/3000
v=M(al,be); print("M(0.1,997/3000) =", [float(x) for x in v])
print("d1,d2 =", float(d1(al,be)), float(d2(be)), " Lean bounds 23/40=0.575, 7/5000=0.0014")
mD = 2*f0(mpf('4.99')) - quad(lambda t: F0(mpf('4.99')-10*t)/t,[al,be]) - mpf(6)/5*F0(mpf('2.994'))*(mpf(23)/80+mpf(7)/5000)
print("m_D (2w units, Lean density bounds) =", float(mD))
# subtraction route: G(g)= int_{0.1}^{g} F0((0.499-t)/0.1)/t dt  (2w-units count of B)
G=lambda g: quad(lambda t: F0((mpf('0.499')-t)/al)/t,[al,g])
for g in ['0.101','0.102','0.103','0.104','0.105','0.106','0.11']:
    g=mpf(g); print(f"gamma={float(g)}  int={float(G(g)):.5f}  (1/3)log(10g)={float(log(10*g)/3):.5f}")
# largest gamma: int < m_D (actual), and int < 1/100 (proved)
print("gamma*(actual m_D) =", float(findroot(lambda g: G(g)-mD, mpf('0.105'))))
print("gamma*(proved 1/100) =", float(findroot(lambda g: G(g)-mpf(1)/100, mpf('0.103'))))
print("gamma*(proved 1/100, F0<=1/3) =", float(mpf('0.1')*mp.e**(mpf(3)/100)))
print("F0(3.97)=",float(F0(mpf('3.97'))), " F0(3)=",float(F0(mpf(3))))
