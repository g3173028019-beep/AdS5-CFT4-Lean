import AdS5CFT4.SUSY.ShortRecombineFullSMatrix
import AdS5CFT4.SUSY.ShortRecombineNorm

/-! All nonselected physical S actions on the actual chosen
low and second descendants. The full supplied highest state
is annihilated by all sixteen S operators and positive SU(4)
roots. Only the corresponding genuine matrix bracket laws
are additionally required of the same representation. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open BPS SharedGrading Matrix
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}(R:Rep side V)

structure SpectatorLaw:Prop where
 sq:∀s i f j,R.op (superBracket true true (sAll s i f) (q side j))=
    superBracket true true (R.op (sAll s i f)) (R.op (q side j))
 sl:∀s i f,R.op (superBracket true false (sAll s i f) (jm side))=
    superBracket true false (R.op (sAll s i f)) (R.op (jm side))
 rq:∀f j,R.op (superBracket false true (rRaise side f) (q side j))=
    superBracket false true (R.op (rRaise side f)) (R.op (q side j))
 rl:∀f,R.op (superBracket false false (rRaise side f) (jm side))=
    superBracket false false (R.op (rRaise side f)) (R.op (jm side))
def Sfull(s:Bool)(i:Fin 2)(f:Fin 4):Module.End ℂ V:=R.op (sAll s i f)
def raiseOp(f:Fin 4):Module.End ℂ V:=R.op (rRaise side f)
structure FullOddPrimary(v:V):Prop where
 lower:∀s i f,Sfull R s i f v=0
 rpos:∀i j:Fin 4,i<j→R.op (Matrix.single (.inr i) (.inr j) 1:SMat) v=0

lemma selected_op(i:Fin 2):Sfull R side i (extremalFlavor side)=S R i:=by
 unfold Sfull S;rw [selected_sAll]
lemma upper_on_primary{v:V}(p:FullOddPrimary R v)(f:Fin 4)(h:f≠extremalFlavor side):
 raiseOp R f v=0:=by
 obtain ⟨i,j,hij,E|E⟩:=rRaise_upper side f h
 · unfold raiseOp;rw [E];exact p.rpos i j hij
 · unfold raiseOp;rw [E,map_neg,LinearMap.neg_apply,p.rpos i j hij,neg_zero]

variable (W:SpectatorLaw R)
include W
lemma otherSQ(i:Fin 2)(f:Fin 4)(j:Fin 2)(v:V):
 Sfull R (!side) i f (Q R j v)+Q R j (Sfull R (!side) i f v)=0:=by
 have E:=congrArg (fun M:Module.End ℂ V=>M v) (W.sq (!side) i f j)
 rw [other_s_q,map_zero,LinearMap.zero_apply] at E
 simpa [Sfull,Q,superBracket,Module.End.mul_apply] using E.symm
lemma sameSQ(i:Fin 2)(f:Fin 4)(j:Fin 2)(h:f≠extremalFlavor side)(v:V):
 Sfull R side i f (Q R j v)+Q R j (Sfull R side i f v)=
 if i=j then raiseOp R f v else 0:=by
 have E:=congrArg (fun M:Module.End ℂ V=>M v) (W.sq side i f j)
 rw [same_s_q side i j f h] at E
 by_cases hij:i=j <;>simpa [hij,Sfull,Q,raiseOp,superBracket,Module.End.mul_apply] using E.symm

lemma otherSL(i:Fin 2)(f:Fin 4)(v:V):
 Sfull R (!side) i f (L R v)=L R (Sfull R (!side) i f v):=by
 have E:=congrArg (fun M:Module.End ℂ V=>M v) (W.sl (!side) i f)
 rw [other_s_l,map_zero,LinearMap.zero_apply] at E
 apply sub_eq_zero.mp
 simpa [Sfull,L,superBracket,Module.End.mul_apply] using E.symm
lemma sameSL(i:Fin 2)(f:Fin 4)(v:V):
 Sfull R side i f (L R v)-L R (Sfull R side i f v)=
 if i=1 then Sfull R side 0 f v else 0:=by
 have E:=congrArg (fun M:Module.End ℂ V=>M v) (W.sl side i f)
 rw [same_s_l] at E
 by_cases hi:i=1 <;>simpa [hi,Sfull,L,superBracket,Module.End.mul_apply] using E.symm
lemma raiseQ(f:Fin 4)(h:f≠extremalFlavor side)(j:Fin 2)(v:V):
 raiseOp R f (Q R j v)=Q R j (raiseOp R f v):=by
 have E:=congrArg (fun M:Module.End ℂ V=>M v) (W.rq f j)
 rw [rRaise_q side j f h,map_zero,LinearMap.zero_apply] at E
 apply sub_eq_zero.mp
 simpa [raiseOp,Q,superBracket,Module.End.mul_apply] using E.symm
lemma raiseL(f:Fin 4)(v:V):
 raiseOp R f (L R v)=L R (raiseOp R f v):=by
 have E:=congrArg (fun M:Module.End ℂ V=>M v) (W.rl f)
 rw [rRaise_l,map_zero,LinearMap.zero_apply] at E
 apply sub_eq_zero.mp
 simpa [raiseOp,L,superBracket,Module.End.mul_apply] using E.symm

lemma other_onQ(i:Fin 2)(f:Fin 4)(j:Fin 2)(v:V)
 (h:Sfull R (!side) i f v=0):Sfull R (!side) i f (Q R j v)=0:=by
 have E:=otherSQ R W i f j v
 simpa [h] using E
lemma same_onQ(i:Fin 2)(f:Fin 4)(j:Fin 2)(v:V)(hf:f≠extremalFlavor side)
 (h:Sfull R side i f v=0)(hr:raiseOp R f v=0):Sfull R side i f (Q R j v)=0:=by
 have E:=sameSQ R W i f j hf v
 simpa [h,hr] using E

variable {v:V}(p:FullOddPrimary R v)
include p
lemma other_onL(i:Fin 2)(f:Fin 4):Sfull R (!side) i f (L R v)=0:=by
 rw [otherSL R W,p.lower,map_zero]
lemma same_onL(i:Fin 2)(f:Fin 4):Sfull R side i f (L R v)=0:=by
 have E:=sameSL R W i f v
 simpa [p.lower] using E
lemma raise_onL(f:Fin 4)(h:f≠extremalFlavor side):raiseOp R f (L R v)=0:=by
 rw [raiseL R W,upper_on_primary R p f h,map_zero]
lemma raise_onQ(f:Fin 4)(h:f≠extremalFlavor side)(j:Fin 2):raiseOp R f (Q R j v)=0:=by
 rw [raiseQ R W f h j,upper_on_primary R p f h,map_zero]

theorem other_low_zero(i:Fin 2)(f:Fin 4)(j:ℝ):
 Sfull R (!side) i f (lowDesc R v j)=0:=by
 unfold lowDesc
 rw [map_sub,map_smul,other_onQ R W i f 1 v (p.lower _ _ _),
  other_onQ R W i f 0 (L R v) (other_onL R W p i f),smul_zero,sub_zero]
theorem same_low_zero(i:Fin 2)(f:Fin 4)(j:ℝ)(hf:f≠extremalFlavor side):
 Sfull R side i f (lowDesc R v j)=0:=by
 unfold lowDesc
 rw [map_sub,map_smul,same_onQ R W i f 1 v hf (p.lower _ _ _) (upper_on_primary R p f hf),
  same_onQ R W i f 0 (L R v) hf (same_onL R W p i f) (raise_onL R W p f hf),smul_zero,sub_zero]
theorem other_second_zero(i:Fin 2)(f:Fin 4):
 Sfull R (!side) i f (secondDesc R v)=0:=by
 unfold secondDesc
 exact other_onQ R W i f 0 (Q R 1 v) (other_onQ R W i f 1 v (p.lower _ _ _))
theorem same_second_zero(i:Fin 2)(f:Fin 4)(hf:f≠extremalFlavor side):
 Sfull R side i f (secondDesc R v)=0:=by
 unfold secondDesc
 exact same_onQ R W i f 0 (Q R 1 v) hf
  (same_onQ R W i f 1 v hf (p.lower _ _ _) (upper_on_primary R p f hf))
  (raise_onQ R W p f hf 1)

#print axioms upper_on_primary
#print axioms other_low_zero
#print axioms same_low_zero
#print axioms other_second_zero
#print axioms same_second_zero
end AdS5CFT4.SUSY.Super.Gap
