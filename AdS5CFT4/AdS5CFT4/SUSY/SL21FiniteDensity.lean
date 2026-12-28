import AdS5CFT4.SUSY.SL21FiniteOneOdd
import AdS5CFT4.Perturbative.SL21DescendantProjection
/-! The literal harmonic two-site density on Z0,Z1,Ψ0,Ψ1
restricted to one odd letter and total derivative number≤1.
Ψ1 is the undivided first derivative, with free norm 2.
The canonical c₂-first angular signs must be removed to read
ordered physical Z/Ψ matrix words. Source B. Bellucci et al.
hep-th/0404066 Eq(2.16),(2.17), §3.3 gives the finite-color
spin-bit lift of this actual two-site density. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SL21Finite
open AdS5CFT4.Perturbative.HarmonicCut.SL21 (signCanon label coeffMatrix actualMatrix matrix_readout)
def sign(i:Fin 4):ℂ:=signCanon (label i).1
def physM:Matrix (Fin 4) (Fin 4) ℂ:=fun i j=>sign i*coeffMatrix i j*sign j
def PM:Matrix (Fin 4) (Fin 4) ℂ:=
 !![2,-1,-1,0;-1/2,3/2,-1/2,-1/2;-1/2,-1/2,3/2,-1/2;0,-1,-1,2]
-- Pair order in the actual angular basis s,t: (00,01,10,11)
def pair(i:Fin 4):Fin 4×Fin 4:=![(1,2),(0,3),(3,0),(2,1)] i
theorem actual_physical_density:physM=PM:=by
 unfold physM
 rw [matrix_readout]
 ext i j
 fin_cases i<;>fin_cases j<;>norm_num [physM,sign,signCanon,label,actualMatrix,PM]
def pairId(a b:Fin 4):Option (Fin 4):=
 if a=1∧b=2 then some 0 else if a=0∧b=3 then some 1 else
 if a=3∧b=0 then some 2 else if a=2∧b=1 then some 3 else none
def h(a b c d:Fin 4):ℂ:=
 match pairId a b,pairId c d with
 | some i,some j=>physM i j
 | _,_=>if (c=0∧d=1)∨(c=1∧d=0)∨(c=0∧d=2)∨(c=2∧d=0) then
   if a=c∧b=d then 1 else if a=d∧b=c then -1 else 0
  else 0
def spinSum{A:Type*}[AddCommMonoid A][Module ℂ A]
 (i j:Fin 4)(f:Fin 4→Fin 4→A):A:=
 ∑a:Fin 4,∑b:Fin 4,h a b i j • f a b
section
variable {A:Type*}[AddCommGroup A][Module ℂ A]
lemma ss00(f:Fin 4→Fin 4→A):spinSum 0 0 f=0:=by norm_num [spinSum,h,pairId,Fin.sum_univ_four]
lemma ss01(f:Fin 4→Fin 4→A):spinSum 0 1 f=f 0 1-f 1 0:=by norm_num [spinSum,h,pairId,Fin.sum_univ_four];abel
lemma ss10(f:Fin 4→Fin 4→A):spinSum 1 0 f=f 1 0-f 0 1:=by norm_num [spinSum,h,pairId,Fin.sum_univ_four];abel
lemma ss02(f:Fin 4→Fin 4→A):spinSum 0 2 f=f 0 2-f 2 0:=by norm_num [spinSum,h,pairId,Fin.sum_univ_four];abel
lemma ss20(f:Fin 4→Fin 4→A):spinSum 2 0 f=f 2 0-f 0 2:=by norm_num [spinSum,h,pairId,Fin.sum_univ_four];abel
lemma ss12(f:Fin 4→Fin 4→A):
 spinSum 1 2 f=(2:ℂ) • f 1 2-(1/2:ℂ) • (f 0 3+f 3 0):=by
 norm_num [spinSum,h,pairId,Fin.sum_univ_four,actual_physical_density,PM]
 module
lemma ss21(f:Fin 4→Fin 4→A):
 spinSum 2 1 f=(2:ℂ) • f 2 1-(1/2:ℂ) • (f 0 3+f 3 0):=by
 norm_num [spinSum,h,pairId,Fin.sum_univ_four,actual_physical_density,PM]
 module
lemma ss03(f:Fin 4→Fin 4→A):
 spinSum 0 3 f=(3/2:ℂ) • f 0 3-(1/2:ℂ) • f 3 0-f 1 2-f 2 1:=by
 norm_num [spinSum,h,pairId,Fin.sum_univ_four,actual_physical_density,PM]
 module
lemma ss30(f:Fin 4→Fin 4→A):
 spinSum 3 0 f=(3/2:ℂ) • f 3 0-(1/2:ℂ) • f 0 3-f 1 2-f 2 1:=by
 norm_num [spinSum,h,pairId,Fin.sum_univ_four,actual_physical_density,PM]
 module
end
theorem actual_flip(a b c d:Fin 4):h a b c d=h b a d c:=by
 fin_cases a<;>fin_cases b<;>fin_cases c<;>fin_cases d<;>norm_num [h,pairId,actual_physical_density,PM]
#print axioms actual_physical_density
#print axioms ss12
#print axioms ss03
#print axioms actual_flip
end AdS5CFT4.SUSY.SL21Finite
