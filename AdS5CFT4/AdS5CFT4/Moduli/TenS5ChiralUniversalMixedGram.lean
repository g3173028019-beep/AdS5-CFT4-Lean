import AdS5CFT4.Moduli.TenS5ChiralUniversalMixedHodge
import AdS5CFT4.Moduli.TenS5ChiralHermitianTensorGram
noncomputable section
namespace AdS5CFT4.Moduli.ChiralUniversalMixed
open Finset AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open AdS5CFT4.Moduli.ChiralHermitianScalarSource (rA rB magCross)
open scoped BigOperators
/-- Real Hermitian ⟨ι_a Ω_B,ι_b Ω_A⟩ in ascending form basis.
 A is scalar configuration and B is arbitrary chiral derivative. -/
def Jgram(A B:AData)(a b:Axis):ℝ:=∑z∈pairs,(alpha B a z.1 z.2*alpha A b z.1 z.2+beta B a z.1 z.2*beta A b z.1 z.2)
lemma alpha_add(A B:AData)(a b c:Axis):alpha (A+B) a b c=alpha A a b c+alpha B a b c:=by unfold alpha;simp [Pi.add_apply,mul_add]
lemma beta_add(A B:AData)(a b c:Axis):beta (A+B) a b c=beta A a b c+beta B a b c:=by unfold beta;simp [Pi.add_apply,mul_add]
lemma actual_gram_add(A B:AData)(a b:Axis):gram (A+B) a b=gram A a b+gram B a b+Jgram A B a b+Jgram A B b a:=by
 unfold gram Jgram
 have E (z:Axis×Axis):alpha (A+B) a z.1 z.2*alpha (A+B) b z.1 z.2+beta (A+B) a z.1 z.2*beta (A+B) b z.1 z.2=
 (alpha A a z.1 z.2*alpha A b z.1 z.2+beta A a z.1 z.2*beta A b z.1 z.2)+
 (alpha B a z.1 z.2*alpha B b z.1 z.2+beta B a z.1 z.2*beta B b z.1 z.2)+
 (alpha B a z.1 z.2*alpha A b z.1 z.2+beta B a z.1 z.2*beta A b z.1 z.2)+
 (alpha B b z.1 z.2*alpha A a z.1 z.2+beta B b z.1 z.2*beta A a z.1 z.2):=by simp_rw [alpha_add,beta_add];ring
 simp_rw [E,sum_add_distrib]
lemma actual_Jsym(A B:AData)(a b:Axis):(Jgram A B a b+Jgram A B b a)/2=magCross A B*delta a b:=by
 have H:=actual_hermitian_gram (A+B) a b
 rw [actual_gram_add,actual_hermitian_gram,actual_hermitian_gram] at H
 unfold magCross;linear_combination H/2
def skewJ(A B:AData)(a b:Axis):ℝ:=(Jgram A B a b-Jgram A B b a)/2
lemma actual_Jdecomp(A B:AData)(a b:Axis):Jgram A B a b=skewJ A B a b+magCross A B*delta a b:=by
 unfold skewJ;linear_combination actual_Jsym A B a b
lemma actual_Jskew(A B:AData)(a b:Axis):skewJ A B a b= -skewJ A B b a:=by unfold skewJ;ring
/-- Actual mixed angular pair in ambient orthonormal 2-form basis.
 Because radial Ω_B is tangent, replacing projected ι_uΩ_A
 by full ambient contraction leaves pairing unchanged (standard
normal/tangent orthogonal projection input; radial tangency checked). -/
def mixedPair(A B:AData)(y u:Vec):ℝ:=∑z∈pairs,(rA B y z.1 z.2*rA A u z.1 z.2+rB B y z.1 z.2*rB A u z.1 z.2)
def term(A B:AData)(y u:Vec)(a b:Axis)(z:Axis×Axis):ℝ:=y a*u b*(alpha B a z.1 z.2*alpha A b z.1 z.2+beta B a z.1 z.2*beta A b z.1 z.2)
lemma actual_mixed_expand(A B:AData)(y u:Vec)(z:Axis×Axis):rA B y z.1 z.2*rA A u z.1 z.2+rB B y z.1 z.2*rB A u z.1 z.2=∑a:Axis,∑b:Axis,term A B y u a b z:=by
 unfold rA rB term;simp_rw [sum_mul,mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;ring
def matrixPair(M:Axis→Axis→ℝ)(y u:Vec):ℝ:=∑a:Axis,∑b:Axis,y a*u b*M a b
theorem actual_mixed_coeff(A B:AData)(y u:Vec):mixedPair A B y u=matrixPair (Jgram A B) y u:=by
 unfold mixedPair matrixPair;simp_rw [actual_mixed_expand]
 calc _=∑a:Axis,∑z∈pairs,∑b:Axis,term A B y u a b z:=sum_comm
      _=∑a:Axis,∑b:Axis,∑z∈pairs,term A B y u a b z:=by apply sum_congr rfl;intro a _;exact sum_comm
      _=_:=by unfold term Jgram;simp_rw [mul_sum]
theorem actual_tangent_current(A B:AData)(y u:Vec)(ht:(∑a:Axis,y a*u a)=0):mixedPair A B y u=matrixPair (skewJ A B) y u:=by
 rw [actual_mixed_coeff];unfold matrixPair
 simp_rw [actual_Jdecomp,mul_add,sum_add_distrib]
 have E (a:Axis):(∑b:Axis,y a*u b*(magCross A B*delta a b))=magCross A B*(y a*u a):=by
  simp [delta,mul_ite,mul_zero,mul_one,eq_comm] <;>ring
 simp_rw [E,←mul_sum,ht];ring
/-- UniversalMixedHodge: original total mixed IIB matter+F5 stress
 is half the physical tangent pair. Standard KK mixed Ricci at
 A=F=0 with nonzero divF is −divF·K/2. Quadratic metric
 Hermitian TT and constant-trace mixed divergence separately zero.
 Physical connection K(y)_b=∑a F_ba y_a. -/
def mixedEinstein(A B:AData)(divF:Axis→Axis→ℝ)(y u:Vec):ℝ:= -(matrixPair (fun a b=>divF b a) y u)/2-mixedPair A B y u/2
theorem actual_YM_residual(A B:AData)(divF:Axis→Axis→ℝ)(y u:Vec)(ht:(∑a:Axis,y a*u a)=0):
 mixedEinstein A B divF y u= -(matrixPair (fun a b=>divF b a+skewJ A B a b) y u)/2:=by
 unfold mixedEinstein;rw [actual_tangent_current A B y u ht];unfold matrixPair;simp_rw [mul_add,sum_add_distrib];ring
lemma actual_axis_pair(M:Axis→Axis→ℝ)(p q:Axis):matrixPair M (axis p) (axis q)=M p q:=by
 unfold matrixPair;rw [sum_eq_single p]
 · rw [sum_eq_single q]
   · simp [axis,delta]
   · intro b _ hb;simp [axis,delta,Ne.symm hb]
   · simp
 · intro a _ ha;apply sum_eq_zero;intro b _;simp [axis,delta,Ne.symm ha]
 · simp
lemma actual_axis_unit(p:Axis):(∑a:Axis,axis p a^2)=1:=by
 rw [sum_eq_single p]
 · simp [axis,delta]
 · intro a _ ha;simp [axis,delta,Ne.symm ha]
 · simp
lemma actual_axis_tangent(p q:Axis)(h:p≠q):(∑a:Axis,axis q a*axis p a)=0:=by
 rw [sum_eq_single q]
 · simp [axis,delta,h]
 · intro a _ ha;simp [axis,delta,Ne.symm ha]
 · simp
theorem actual_all_angles_YM(A B:AData)(divF:Axis→Axis→ℝ)(hskew:∀p q,divF p q= -divF q p):
 (∀y u:Vec,(∑a:Axis,y a^2)=1→(∑a:Axis,y a*u a)=0→mixedEinstein A B divF y u=0)↔
 (∀p q:Axis,divF p q+skewJ A B q p=0):=by
 constructor
 · intro H p q
   by_cases h:p=q
   · subst q;have Z:divF p p=0:=by linarith [hskew p p]
     simp [Z,skewJ]
   · have T:=actual_axis_tangent p q h
     have E:=H (axis q) (axis p) (actual_axis_unit q) T
     rw [actual_YM_residual A B divF (axis q) (axis p) T,actual_axis_pair] at E
     linarith
 · intro H y u hy ht
   rw [actual_YM_residual A B divF y u ht];unfold matrixPair;simp_rw [H];simp
#print axioms actual_Jsym
#print axioms actual_Jskew
#print axioms actual_mixed_coeff
#print axioms actual_tangent_current
#print axioms actual_YM_residual
#print axioms actual_all_angles_YM
end AdS5CFT4.Moduli.ChiralUniversalMixed
