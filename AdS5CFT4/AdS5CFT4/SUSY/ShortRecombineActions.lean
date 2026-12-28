import AdS5CFT4.SUSY.ShortRecombineMatrix
import AdS5CFT4.SUSY.LongGapNorm

/-! Actual generator actions on the prospective null primary.
All bracket laws are those of the earlier true matrix corner.
The computation is valid even away from the wall and before
normalizing the candidate; it does not identify a zero vector
with a physical secondary representation. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open SharedGrading
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}(R:Rep side V)

lemma H0Q0(v:V):HH R 0 (Q R 0 v)=Q R 0 (HH R 0 v):=by
 apply sub_eq_zero.mp
 simpa [grade,mat,h0_q0,HH,Q] using (evalLaw R (.H 0) (.Q 0) v).symm
lemma H1Q1(v:V):HH R 1 (Q R 1 v)=Q R 1 (HH R 1 v):=by
 apply sub_eq_zero.mp
 simpa [grade,mat,h1_q1,HH,Q] using (evalLaw R (.H 1) (.Q 1) v).symm
lemma H1Q0(v:V):HH R 1 (Q R 0 v)-Q R 0 (HH R 1 v)= -Q R 0 v:=by
 simpa [grade,mat,h1_q0,HH,Q] using (evalLaw R (.H 1) (.Q 0) v).symm
lemma H1L(v:V):HH R 1 (L R v)-L R (HH R 1 v)=L R v:=by
 simpa [grade,mat,h1_jm,HH,L] using (evalLaw R (.H 1) .L v).symm
lemma LQ0(v:V):L R (Q R 0 v)=Q R 0 (L R v)+Q R 1 v:=by
 have E:=evalLaw R .L (.Q 0) v
 have F: L R (Q R 0 v)-Q R 0 (L R v)=Q R 1 v:=by
  simpa [grade,mat,jm_q0,L,Q] using E.symm
 exact sub_eq_iff_eq_add.mp F |>.trans (add_comm _ _)
lemma LQ1(v:V):L R (Q R 1 v)=Q R 1 (L R v):=by
 apply sub_eq_zero.mp
 simpa [grade,mat,jm_q1,L,Q] using (evalLaw R .L (.Q 1) v).symm
lemma QQ(i j:Fin 2)(v:V):Q R i (Q R j v)+Q R j (Q R i v)=0:=by
 simpa [grade,mat,qq_zero,Q] using (evalLaw R (.Q i) (.Q j) v).symm
lemma Qsq(i:Fin 2)(v:V):Q R i (Q R i v)=0:=by
 have H:(2:ℂ) • Q R i (Q R i v)=0:=by rw [two_smul];exact QQ R i i v
 exact (smul_eq_zero.mp H).resolve_left (by norm_num)
lemma Q10(v:V):Q R 1 (Q R 0 v)= -Q R 0 (Q R 1 v):=
 eq_neg_of_add_eq_zero_left (QQ R 1 0 v)

variable {R}{v:V}{k j:ℝ}(p:Primary R v k j)
include p
lemma H1L_primary:HH R 1 (L R v)=((k-j+1:ℝ):ℂ) • L R v:=by
 have E:=H1L R v
 rw [p.h1,map_smul] at E
 calc
  _=((k-j:ℝ):ℂ) • L R v+L R v:=by rw [sub_eq_iff_eq_add.mp E];abel
  _=_:=by push_cast;module
lemma H1Q1_primary:HH R 1 (Q R 1 v)=((k-j:ℝ):ℂ) • Q R 1 v:=by
 rw [H1Q1,p.h1,map_smul]

def gapEps(k j:ℝ):ℝ:=k-j-1
def secondDesc(R:Rep side V)(v:V):V:=Q R 0 (Q R 1 v)

theorem low_h0:HH R 0 (lowDesc R v j)=((k+j-1:ℝ):ℂ) • lowDesc R v j:=by
 unfold lowDesc
 rw [map_sub,map_smul,H0Q1_primary p,H0Q0 R (L R v),H0L_primary p,map_smul]
 module
theorem low_h1:HH R 1 (lowDesc R v j)=((k-j:ℝ):ℂ) • lowDesc R v j:=by
 have E:=H1Q0 R (L R v)
 rw [H1L_primary p,map_smul] at E
 have F:HH R 1 (Q R 0 (L R v))=((k-j:ℝ):ℂ) • Q R 0 (L R v):=by
  rw [sub_eq_iff_eq_add.mp E]
  push_cast;module
 unfold lowDesc
 rw [map_sub,map_smul,H1Q1_primary p,F]
 module
theorem low_s0:S R 0 (lowDesc R v j)=(-(gapEps k j:ℝ):ℂ) • L R v:=by
 unfold lowDesc gapEps
 rw [map_sub,map_smul,S0Q1_primary p,S0Q0L_primary p]
 push_cast;module
theorem low_s1:S R 1 (lowDesc R v j)=((2*j*gapEps k j:ℝ):ℂ) • v:=by
 unfold lowDesc gapEps
 rw [map_sub,map_smul,S1Q1_primary p,S1Q0L_primary p,smul_smul]
 push_cast;module

/-- Exact weight shifts of the lower-spin first descendant,
independently of proximity to the shortening wall. -/
theorem low_weights:
 HH R 0 (lowDesc R v j)=(((k-1/2)+(j-1/2):ℝ):ℂ) • lowDesc R v j ∧
 HH R 1 (lowDesc R v j)=(((k-1/2)-(j-1/2):ℝ):ℂ) • lowDesc R v j:=by
 constructor
 · rw [low_h0 p];congr 1;push_cast;ring
 · rw [low_h1 p];congr 1;push_cast;ring

omit p
lemma Q0_low: Q R 0 (lowDesc R v j)=((2*j:ℝ):ℂ) • secondDesc R v:=by
 unfold lowDesc secondDesc
 simp [map_sub,map_smul,Qsq]
lemma Q1_low: Q R 1 (lowDesc R v j)=Q R 0 (Q R 1 (L R v)):=by
 unfold lowDesc
 simp [map_sub,map_smul,Qsq,Q10]
lemma L_low:L R (lowDesc R v j)=((2*j-1:ℝ):ℂ) • Q R 1 (L R v)-Q R 0 (L R (L R v)):=by
 unfold lowDesc
 rw [map_sub,map_smul,LQ1,LQ0]
 push_cast;module
/-- The next lower-spin shortening combination on the
candidate descendant vanishes identically even off wall. -/
theorem nested_low_zero:lowDesc R (lowDesc R v j) (j-1/2)=0:=by
 change (((2*(j-1/2):ℝ):ℂ) • Q R 1 (lowDesc R v j)-Q R 0 (L R (lowDesc R v j)))=0
 rw [Q1_low,L_low,map_sub,map_smul,Qsq,sub_zero]
 push_cast;module
theorem nested_second_zero:secondDesc R (lowDesc R v j)=0:=by
 unfold secondDesc
 rw [Q1_low,Qsq]
lemma Q0_second:Q R 0 (secondDesc R v)=0:=by
 unfold secondDesc;rw [Qsq]
lemma Q1_second:Q R 1 (secondDesc R v)=0:=by
 unfold secondDesc;rw [Q10,Qsq,map_zero,neg_zero]
include p

theorem second_h0:HH R 0 (secondDesc R v)=((k+j-1:ℝ):ℂ) • secondDesc R v:=by
 unfold secondDesc;rw [H0Q0,H0Q1_primary p,map_smul]
theorem second_h1:HH R 1 (secondDesc R v)=((k-j-1:ℝ):ℂ) • secondDesc R v:=by
 unfold secondDesc
 have E:=H1Q0 R (Q R 1 v)
 rw [H1Q1_primary p,map_smul] at E
 rw [sub_eq_iff_eq_add.mp E]
 push_cast;module
theorem second_highest:J R (secondDesc R v)=0:=by
 unfold secondDesc
 have E:=JQ0 R (Q R 1 v)
 have F:=JQ1 R v
 rw [p.highest,map_zero,sub_zero] at F
 rw [F,Qsq,sub_zero] at E
 exact E
theorem second_s0:S R 0 (secondDesc R v)=((k+j-1:ℝ):ℂ) • Q R 1 v-Q R 0 (L R v):=by
 unfold secondDesc
 have E:=SQdiag R 0 (Q R 1 v)
 rw [S0Q1_primary p,H0Q1_primary p] at E
 exact eq_sub_of_add_eq E
theorem second_s1:S R 1 (secondDesc R v)=(-(gapEps k j:ℝ):ℂ) • Q R 0 v:=by
 unfold secondDesc gapEps
 have E:=S1Q0 R (Q R 1 v)
 have F:=JQ1 R v
 rw [p.highest,map_zero,sub_zero] at F
 rw [F,S1Q1_primary p,map_smul] at E
 rw [eq_sub_of_add_eq E]
 push_cast;module

#print axioms low_weights
#print axioms low_s0
#print axioms low_s1
#print axioms nested_low_zero
#print axioms second_h0
#print axioms second_h1
#print axioms second_s0
#print axioms second_s1
end AdS5CFT4.SUSY.Super.Gap
