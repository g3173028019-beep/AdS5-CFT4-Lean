import AdS5CFT4.Protected.GravitinoClifford
/-! Curvature-dependent Clifford contractions of the actual
five-dimensional Lorentz gamma matrices. These are used to
separate the massive gamma trace constraint from the genuinely
massless gauge degeneracy at |mL|=3/2. -/
noncomputable section
namespace AdS5CFT4.Protected.Gravitino
open AdS5CFT4.SUSY.IIBSpin Matrix Finset Complex
open scoped BigOperators
lemma gamma3_cycle(a b c:I):gamma3 a b c=gamma3 c a b:=by
 by_cases x:a=b
 · subst b;simp [gamma3]
 by_cases y:a=c
 · subst c;simp [gamma3]
 by_cases z:b=c
 · subst c;simp [gamma3]
 unfold gamma3
 rw [if_neg (by simp [x,y,z]),if_neg (by simp [Ne.symm y,Ne.symm z,x])]
 calc _=ga a*(ga b*ga c):=by noncomm_ring
      _=ga a*(-(ga c*ga b)):=by rw [ga_anti b c z]
      _= -(ga a*ga c)*ga b:=by noncomm_ring
      _=_:=by rw [ga_anti a c y,neg_neg]
lemma gamma3_swap(a b c:I):gamma3 a b c= -gamma3 b a c:=by
 by_cases x:a=b
 · subst b;simp [gamma3]
 by_cases y:a=c
 · subst c;simp [gamma3]
 by_cases z:b=c
 · subst c;simp [gamma3]
 unfold gamma3
 rw [if_neg (by simp [x,y,z]),if_neg (by simp [Ne.symm x,z,y]),ga_anti a b x,neg_mul]
lemma gamma2_last_row(a b:I):
 gamma2 a b*gLower b=if a=b then 0 else ga a:=by
 unfold gamma2
 by_cases h:a=b
 · simp [h]
 · rw [if_neg h,if_neg h,mul_assoc,up_down,mul_one]
theorem gamma2_last(a:I):(∑b:I,gamma2 a b*gLower b)=(4:ℂ) • ga a:=by
 simp_rw [gamma2_last_row]
 fin_cases a <;>norm_num [Fin.sum_univ_five] <;>module
lemma gamma3_last_row(a b c:I)(h:a≠b):
 gamma3 a b c*gLower c=if c=a∨c=b then 0 else gamma2 a b:=by
 by_cases e:c=a
 · subst c;simp [gamma3]
 by_cases f:c=b
 · subst c;simp [gamma3]
 unfold gamma3 gamma2
 rw [if_neg (by simp [h,Ne.symm e,Ne.symm f]),if_neg (by simp [e,f]),if_neg h,mul_assoc,up_down,mul_one]
theorem gamma3_last(a b:I):(∑c:I,gamma3 a b c*gLower c)=(3:ℂ) • gamma2 a b:=by
 by_cases h:a=b
 · subst b;simp [gamma3,gamma2]
 simp_rw [gamma3_last_row a b _ h]
 fin_cases a <;>fin_cases b <;>simp_all [Fin.sum_univ_five] <;>module
lemma gamma3_double_row(a b c:I):
 gamma3 a b c*(gLower b*gLower c)=if a=b∨a=c∨b=c then 0 else -ga a:=by
 by_cases H:a=b∨a=c∨b=c
 · simp [gamma3,H]
 unfold gamma3
 rw [if_neg H,if_neg H]
 have N:b≠c:=fun e=>H (Or.inr (Or.inr e))
 calc _=ga a*ga b*(ga c*gLower b)*gLower c:=by noncomm_ring
      _=ga a*ga b*(-(gLower b*ga c))*gLower c:=by rw [ga_down_anti c b (Ne.symm N)]
      _= -(ga a*(ga b*gLower b)*(ga c*gLower c)):=by noncomm_ring
      _=_:=by rw [up_down,up_down,mul_one,mul_one]
theorem gamma3_curvature_out(a:I):
 (∑b:I,∑c:I,gamma3 a b c*(gLower b*gLower c))=(-12:ℂ) • ga a:=by
 simp_rw [gamma3_double_row]
 fin_cases a <;>norm_num [Fin.sum_univ_five] <;>module
theorem gamma3_curvature_div(c:I):
 (∑a:I,∑b:I,gamma3 a b c*(gLower a*gLower b))=(-12:ℂ) • ga c:=by
 have E(a b:I):gamma3 a b c=gamma3 c a b:=gamma3_cycle _ _ _
 simp_rw [E]
 exact gamma3_curvature_out c
end AdS5CFT4.Protected.Gravitino
#print axioms AdS5CFT4.Protected.Gravitino.gamma3_curvature_out
#print axioms AdS5CFT4.Protected.Gravitino.gamma3_curvature_div
#print axioms AdS5CFT4.Protected.Gravitino.gamma3_last
