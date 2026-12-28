import AdS5CFT4.SUSY.ShortRecombineEvenMatrix
import AdS5CFT4.SUSY.ShortRecombineFullSNorm

/-! Exact bosonic conformal and compact highest conditions
of the actual recombination vectors, without taking a
Hilbert-space limit or dividing a null vector. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open BPS SharedGrading Matrix
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}(R:Rep side V)

structure EvenLaw:Prop where
 ks:∀i j,R.op (superBracket true true (sAll true i 1) (sAll false j 1))=
    superBracket true true (R.op (sAll true i 1)) (R.op (sAll false j 1))
 rq:∀i j:Fin 4,∀a,R.op (superBracket false true (upperR i j) (q side a))=
    superBracket false true (R.op (upperR i j)) (R.op (q side a))
 rl:∀i j:Fin 4,R.op (superBracket false false (upperR i j) (jm side))=
    superBracket false false (R.op (upperR i j)) (R.op (jm side))
 jq:∀a,R.op (superBracket false true (jp (!side)) (q side a))=
    superBracket false true (R.op (jp (!side))) (R.op (q side a))
 jl:R.op (superBracket false false (jp (!side)) (jm side))=
    superBracket false false (R.op (jp (!side))) (R.op (jm side))

def Kfull(i j:Fin 2):Module.End ℂ V:=R.op (Kgen i j)
def posR(i j:Fin 4):Module.End ℂ V:=R.op (upperR i j)
def otherJ:Module.End ℂ V:=R.op (jp (!side))

/-- The four conformal lowering roots, both compact Lorentz
raising roots and the six positive SU(4) roots. -/
structure FullEvenPrimary(w:V):Prop where
 special:∀i j,Kfull R i j w=0
 selectedSpin:J R w=0
 otherSpin:otherJ R w=0
 rpos:∀i j:Fin 4,i<j→posR R i j w=0

variable (E:EvenLaw R)
include E
lemma K_anticomm(i j:Fin 2)(w:V):
 Kfull R i j w = Sfull R true i 1 (Sfull R false j 1 w)+
   Sfull R false j 1 (Sfull R true i 1 w):=by
 have H:=congrArg (fun M:Module.End ℂ V=>M w) (E.ks i j)
 rw [k_from_s] at H
 simpa [Kfull,Sfull,superBracket,Module.End.mul_apply] using H

lemma posR_Q(i j:Fin 4)(h:i<j)(a:Fin 2)(w:V):
 posR R i j (Q R a w)=Q R a (posR R i j w):=by
 have H:=congrArg (fun M:Module.End ℂ V=>M w) (E.rq i j a)
 rw [upperR_q side i j h,map_zero,LinearMap.zero_apply] at H
 apply sub_eq_zero.mp
 simpa [posR,Q,superBracket,Module.End.mul_apply] using H.symm
lemma posR_L(i j:Fin 4)(w:V):
 posR R i j (L R w)=L R (posR R i j w):=by
 have H:=congrArg (fun M:Module.End ℂ V=>M w) (E.rl i j)
 rw [upperR_l,map_zero,LinearMap.zero_apply] at H
 apply sub_eq_zero.mp
 simpa [posR,L,superBracket,Module.End.mul_apply] using H.symm
lemma otherJ_Q(a:Fin 2)(w:V):
 otherJ R (Q R a w)=Q R a (otherJ R w):=by
 have H:=congrArg (fun M:Module.End ℂ V=>M w) (E.jq a)
 rw [opposite_jp_q,map_zero,LinearMap.zero_apply] at H
 apply sub_eq_zero.mp
 simpa [otherJ,Q,superBracket,Module.End.mul_apply] using H.symm
lemma otherJ_L(w:V):
 otherJ R (L R w)=L R (otherJ R w):=by
 have H:=congrArg (fun M:Module.End ℂ V=>M w) E.jl
 rw [opposite_jp_l,map_zero,LinearMap.zero_apply] at H
 apply sub_eq_zero.mp
 simpa [otherJ,L,superBracket,Module.End.mul_apply] using H.symm

omit E
lemma commute_low(CX:Module.End ℂ V)(qcomm:∀a w,CX (Q R a w)=Q R a (CX w))
 (lcomm:∀w,CX (L R w)=L R (CX w)){v:V}(hv:CX v=0)(j:ℝ):
 CX (lowDesc R v j)=0:=by
 unfold lowDesc
 rw [map_sub,map_smul,qcomm,qcomm,lcomm,hv,map_zero,map_zero,map_zero,smul_zero,sub_zero]
lemma commute_second(CX:Module.End ℂ V)(qcomm:∀a w,CX (Q R a w)=Q R a (CX w))
 {v:V}(hv:CX v=0):CX (secondDesc R v)=0:=by
 unfold secondDesc
 rw [qcomm,qcomm,hv,map_zero,map_zero]

variable {R E}{v:V}{k j:ℝ}(W:SpectatorLaw R)(p:FullOddPrimary R v)
include W p

lemma low_flavor_one(s:Bool)(i:Fin 2):
 Sfull R s i 1 (lowDesc R v j)=0:=by
 by_cases h:s=side
 · subst s;exact same_low_zero R W p i 1 j (flavor_one_not_extremal side)
 · have H:s= !side:=by cases side <;>cases s <;>simp_all
   rw [H];exact other_low_zero R W p i 1 j
lemma second_flavor_one(s:Bool)(i:Fin 2):
 Sfull R s i 1 (secondDesc R v)=0:=by
 by_cases h:s=side
 · subst s;exact same_second_zero R W p i 1 (flavor_one_not_extremal side)
 · have H:s= !side:=by cases side <;>cases s <;>simp_all
   rw [H];exact other_second_zero R W p i 1

include E
theorem low_full_even(p0:Primary R v k j)(ho:otherJ R v=0):
 FullEvenPrimary R (lowDesc R v j):=by
 constructor
 · intro i a
   rw [K_anticomm R E,low_flavor_one W p false a,low_flavor_one W p true i,map_zero,map_zero,add_zero]
 · exact low_highest p0
 · exact commute_low R _ (otherJ_Q R E) (otherJ_L R E) ho j
 · intro i a h
   exact commute_low R _ (posR_Q R E i a h) (posR_L R E i a) (p.rpos i a h) j

theorem second_full_even(p0:Primary R v k j)(ho:otherJ R v=0):
 FullEvenPrimary R (secondDesc R v):=by
 constructor
 · intro i a
   rw [K_anticomm R E,second_flavor_one W p false a,second_flavor_one W p true i,map_zero,map_zero,add_zero]
 · exact second_highest p0
 · exact commute_second R _ (otherJ_Q R E) ho
 · intro i a h
   exact commute_second R _ (posR_Q R E i a h) (p.rpos i a h)

omit W p E
theorem full_even_unitize{w:V}(h:FullEvenPrimary R w):FullEvenPrimary R (unitize w):=by
 constructor
 · intro i a;unfold unitize;rw [map_smul,h.special,smul_zero]
 · unfold unitize;rw [map_smul,h.selectedSpin,smul_zero]
 · unfold unitize;rw [map_smul,h.otherSpin,smul_zero]
 · intro i a ha;unfold unitize;rw [map_smul,h.rpos i a ha,smul_zero]

#print axioms K_anticomm
#print axioms low_full_even
#print axioms second_full_even
#print axioms full_even_unitize
end AdS5CFT4.SUSY.Super.Gap
