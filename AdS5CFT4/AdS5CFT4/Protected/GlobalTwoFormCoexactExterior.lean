import AdS5CFT4.Protected.GlobalTwoFormCoexactHodge
import AdS5CFT4.Protected.GlobalTwoFormExterior
/-! True exterior derivative in the original round S³ coframe for
a general angular one-form Y with its actual first derivative
matrix. The old curl is minus the natural ordered-frame *d.
No constancy of the angular coefficients is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm.Coexact
open Finset Matrix Complex
open AdS5CFT4.Protected.GlobalTwoForm
open AdS5CFT4.Protected.KK.ThreeForm (Idx Slot Coeff)
open AdS4CFT3.OneLoop.Frame

def fullGeneral(f g h:ℂ)(Y:Fin 3→ℂ):Matrix Idx Idx ℂ:=
 !![0,0,f*Y 0,f*Y 1,f*Y 2;
    0,0,g*Y 0,g*Y 1,g*Y 2;
    -f*Y 0,-g*Y 0,0,h*Y 2,-h*Y 1;
    -f*Y 1,-g*Y 1,-h*Y 2,0,h*Y 0;
    -f*Y 2,-g*Y 2,h*Y 1,-h*Y 0,0]

def partialGeneral(f g h ft gt ht fr gr hr:ℂ)(Y:Fin 3→ℂ)(D:Fin 3→Fin 3→ℂ)(i:Idx):
 Matrix Idx Idx ℂ:=
 if i=0 then fullGeneral ft gt ht Y else if i=1 then fullGeneral fr gr hr Y else
 fullGeneral f g h (D (angularIndex i))

def extGeneral(f g h ft gt ht fr gr hr:ℂ)(Y:Fin 3→ℂ)(D:Fin 3→Fin 3→ℂ)(i j k:Idx):ℂ:=
 partialGeneral f g h ft gt ht fr gr hr Y D i j k
 -partialGeneral f g h ft gt ht fr gr hr Y D j i k
 +partialGeneral f g h ft gt ht fr gr hr Y D k i j
 -(∑a:Idx,comm i j a*fullGeneral f g h Y a k)
 +(∑a:Idx,comm i k a*fullGeneral f g h Y a j)
 -(∑a:Idx,comm j k a*fullGeneral f g h Y a i)

def tri:Fin 3→Fin 10:=![0,1,2]
def tsi:Fin 3→Fin 10:=![5,4,3]
def rsi:Fin 3→Fin 10:=![8,7,6]
lemma row_select_all(r:Fin 10)(i:Fin 3):
 (rowSlot r=trs i↔r=tri i)∧(rowSlot r=tss i↔r=tsi i)∧(rowSlot r=rss i↔r=rsi i):=by
 fin_cases r <;>fin_cases i <;>decide

set_option maxHeartbeats 500000 in
theorem actual_all_exterior_rows(f g h ft gt ht fr gr hr p:ℂ)(Y:Fin 3→ℂ)(D:Fin 3→Fin 3→ℂ)
 (C:∀i:Fin 3,cartCurl Y D i=p*Y i)(S:∑i:Fin 3,D i i=0)(r:Fin 10):
 extGeneral f g h ft gt ht fr gr hr Y D (rowTriple r).1 (rowTriple r).2.1 (rowTriple r).2.2=
 threeAll Y (gt-fr) (ht+p*f) (hr+p*g) (rowSlot r):=by
 have C0:=C 0;have C1:=C 1;have C2:=C 2
 norm_num [cartCurl] at C0 C1 C2
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at S
 change D 0 0+(D 1 1+D 2 2)=0 at S
 unfold threeAll threeAlong
 simp_rw [(row_select_all r _).1,(row_select_all r _).2.1,(row_select_all r _).2.2]
 fin_cases r <;>norm_num [extGeneral,comm,angularIndex,fullGeneral,partialGeneral,rowTriple,rowSlot,eps,
  tri,tsi,rsi,sg,Fin.sum_univ_five,Fin.sum_univ_succ] <;>
 first | (ring;done) | linear_combination f*C0 | linear_combination -f*C0
              | linear_combination f*C1 | linear_combination -f*C1
              | linear_combination f*C2 | linear_combination -f*C2
              | linear_combination g*C0 | linear_combination -g*C0
              | linear_combination g*C1 | linear_combination -g*C1
              | linear_combination g*C2 | linear_combination -g*C2
              | linear_combination h*S | linear_combination -h*S

#print axioms actual_all_exterior_rows
end AdS5CFT4.Protected.GlobalTwoForm.Coexact
