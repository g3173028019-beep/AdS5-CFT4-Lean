import AdS5CFT4.SUSY.LongGapMatrix
import Mathlib.Analysis.InnerProductSpace.Basic

/-! A unitary radial representation on a common invariant
pre-Hilbert domain is input. Its generator matrices and every
used bracket are fixed by LongGapMatrix. No higher-spin
null-state or unitary inequality is assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open SharedGrading
open scoped InnerProductSpace
inductive Gen
 | Q (i:Fin 2) | S (i:Fin 2) | H (i:Fin 2) | J | L
def grade:Gen→Bool
 | .Q _ | .S _=>true
 | _=>false
def mat(side:Bool):Gen→SMat
 | .Q i=>q side i
 | .S i=>s side i
 | .H i=>h side i
 | .J=>jp side
 | .L=>jm side

variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
structure Rep(side:Bool)(V:Type*)[NormedAddCommGroup V][InnerProductSpace ℂ V] where
 op:SMat→ₗ[ℂ]Module.End ℂ V
 law:∀a b:Gen,op (superBracket (grade a) (grade b) (mat side a) (mat side b))=
   superBracket (grade a) (grade b) (op (mat side a)) (op (mat side b))
 adjQ:∀i:Fin 2,∀v w:V,inner ℂ (op (q side i) v) w=inner ℂ v (op (s side i) w)
 adjL:∀v w:V,inner ℂ (op (jm side) v) w=inner ℂ v (op (jp side) w)

variable {side:Bool}(R:Rep side V)
def Q(i:Fin 2):Module.End ℂ V:=R.op (q side i)
def S(i:Fin 2):Module.End ℂ V:=R.op (s side i)
def HH(i:Fin 2):Module.End ℂ V:=R.op (h side i)
def J:Module.End ℂ V:=R.op (jp side)
def L:Module.End ℂ V:=R.op (jm side)

lemma evalLaw(a b:Gen)(v:V):
 R.op (superBracket (grade a) (grade b) (mat side a) (mat side b)) v=
 if grade a && grade b then
  R.op (mat side a) (R.op (mat side b) v)+R.op (mat side b) (R.op (mat side a) v)
 else R.op (mat side a) (R.op (mat side b) v)-R.op (mat side b) (R.op (mat side a) v):=by
 have E:=congrArg (fun A:Module.End ℂ V=>A v) (R.law a b)
 by_cases z:grade a && grade b <;>simpa [superBracket,z,Module.End.mul_apply] using E

lemma SQdiag(i:Fin 2)(v:V):S R i (Q R i v)+Q R i (S R i v)=HH R i v:=by
 have E:=evalLaw R (.S i) (.Q i) v
 simpa [grade,mat,sq_diag,S,Q,HH] using E.symm
lemma S0Q1(v:V):S R 0 (Q R 1 v)+Q R 1 (S R 0 v)=L R v:=by
 have E:=evalLaw R (.S 0) (.Q 1) v
 simpa [grade,mat,s0q1,S,Q,L] using E.symm
lemma S1Q0(v:V):S R 1 (Q R 0 v)+Q R 0 (S R 1 v)=J R v:=by
 have E:=evalLaw R (.S 1) (.Q 0) v
 simpa [grade,mat,s1q0,S,Q,J] using E.symm
lemma JL(v:V):J R (L R v)-L R (J R v)=HH R 0 v-HH R 1 v:=by
 have E:=evalLaw R .J .L v
 simpa [grade,mat,jp_jm,J,L,HH] using E.symm
lemma H0L(v:V):HH R 0 (L R v)-L R (HH R 0 v)= - L R v:=by
 have E:=evalLaw R (.H 0) .L v
 simpa [grade,mat,h0_jm,HH,L] using E.symm
lemma S0L(v:V):S R 0 (L R v)-L R (S R 0 v)=0:=by
 have E:=evalLaw R (.S 0) .L v
 simpa [grade,mat,s0_jm,S,L] using E.symm
lemma S1L(v:V):S R 1 (L R v)-L R (S R 1 v)=S R 0 v:=by
 have E:=evalLaw R (.S 1) .L v
 simpa [grade,mat,s1_jm,S,L] using E.symm
lemma H0Q1(v:V):HH R 0 (Q R 1 v)-Q R 1 (HH R 0 v)= - Q R 1 v:=by
 have E:=evalLaw R (.H 0) (.Q 1) v
 simpa [grade,mat,h0_q1,HH,Q] using E.symm
lemma JQ1(v:V):J R (Q R 1 v)-Q R 1 (J R v)=Q R 0 v:=by
 have E:=evalLaw R .J (.Q 1) v
 simpa [grade,mat,jp_q1,J,Q] using E.symm
lemma JQ0(v:V):J R (Q R 0 v)-Q R 0 (J R v)=0:=by
 have E:=evalLaw R .J (.Q 0) v
 simpa [grade,mat,jp_q0,J,Q] using E.symm

structure Primary(v:V)(k j:ℝ):Prop where
 s0:S R 0 v=0
 s1:S R 1 v=0
 highest:J R v=0
 h0:HH R 0 v=((k+j:ℝ):ℂ) • v
 h1:HH R 1 v=((k-j:ℝ):ℂ) • v

lemma primary_of_weights(v:V)(k j:ℝ)(a0:S R 0 v=0)(a1:S R 1 v=0)(top:J R v=0)
 (hk:R.op (kappa side) v=(k:ℂ) • v)(hj:R.op (spin side) v=(j:ℂ) • v):
 Primary R v k j:=by
 refine ⟨a0,a1,top,?_,?_⟩
 · unfold HH;rw [h0_mean,map_add,LinearMap.add_apply,hk,hj,←add_smul];push_cast;rfl
 · unfold HH;rw [h1_mean,map_sub,LinearMap.sub_apply,hk,hj,←sub_smul];push_cast;rfl

variable {R} {v:V}{k j:ℝ}(p:Primary R v k j)
include p
lemma JL_primary:J R (L R v)=((2*j:ℝ):ℂ) • v:=by
 have E:=JL R v
 rw [p.highest,map_zero,sub_zero,p.h0,p.h1,←sub_smul] at E
 rw [E];push_cast;congr 1;ring
lemma S0L_primary:S R 0 (L R v)=0:=by
 have E:=S0L R v
 simpa [p.s0] using E
lemma S1L_primary:S R 1 (L R v)=0:=by
 have E:=S1L R v
 simpa [p.s0,p.s1] using E
lemma H0L_primary:HH R 0 (L R v)=((k+j-1:ℝ):ℂ) • L R v:=by
 have E:=H0L R v
 rw [p.h0,map_smul] at E
 calc
  _=((k+j:ℝ):ℂ) • L R v-L R v:=by rw [sub_eq_iff_eq_add.mp E];abel
  _=_:=by push_cast;module
lemma H0Q1_primary:HH R 0 (Q R 1 v)=((k+j-1:ℝ):ℂ) • Q R 1 v:=by
 have E:=H0Q1 R v
 rw [p.h0,map_smul] at E
 calc
  _=((k+j:ℝ):ℂ) • Q R 1 v-Q R 1 v:=by rw [sub_eq_iff_eq_add.mp E];abel
  _=_:=by push_cast;module
lemma S1Q1_primary:S R 1 (Q R 1 v)=((k-j:ℝ):ℂ) • v:=by
 have E:=SQdiag R 1 v
 simpa [p.s1,p.h1] using E
lemma S0Q0_primary:S R 0 (Q R 0 v)=((k+j:ℝ):ℂ) • v:=by
 have E:=SQdiag R 0 v
 simpa [p.s0,p.h0] using E
lemma S0Q1_primary:S R 0 (Q R 1 v)=L R v:=by
 have E:=S0Q1 R v
 simpa [p.s0] using E
lemma S1Q0L_primary:S R 1 (Q R 0 (L R v))=((2*j:ℝ):ℂ) • v:=by
 have E:=S1Q0 R (L R v)
 rw [S1L_primary p,map_zero,add_zero,JL_primary p] at E
 exact E
lemma S0Q0L_primary:S R 0 (Q R 0 (L R v))=((k+j-1:ℝ):ℂ) • L R v:=by
 have E:=SQdiag R 0 (L R v)
 rw [S0L_primary p,map_zero,add_zero,H0L_primary p] at E
 exact E

#print axioms primary_of_weights
#print axioms S0Q0L_primary
#print axioms H0Q1_primary
end AdS5CFT4.SUSY.Super.Gap
