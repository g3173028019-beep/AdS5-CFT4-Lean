import AdS5CFT4.Protected.GaugedFourMarks
/-! # Exact R-tensor of the quartic potential and of a fixed pair of gradient legs
All 24 distinct source assignments are included in the real fourth
variation, with separate single-cycle and double-trace contractions.
Nullity is precisely the hypothesis that keeps a rank-one source in 20′. -/
noncomputable section
namespace AdS5CFT4.Protected.GaugedScalar.Marks
open BigOperators Matrix Polynomial StressWick
def sources (a b c d:Y):Label→M:=![proj a,proj b,proj c,proj d]
def front (a b:Y):Label→M:=![proj a,proj b,0,0]
def back (c d:Y):Label→M:=![0,0,proj c,proj d]
def p0 (a b c d:Y):=pol a b*pol c d
def p1 (a b c d:Y):=pol a c*pol b d
def p2 (a b c d:Y):=pol a d*pol b c
def potentialFour (A:Label→M):ℂ[X]:=(5/12:ℂ) • formal (trw A A A A)-(1/8:ℂ) • formal (twow A A A A)
def commFour (A B:Label→M):ℂ[X]:=(2:ℂ) • (formal (trw A B A B)-formal (trw A A B B))
lemma marked_read (f:W→ℂ):(formal f).coeff 156=(ordered.map f).sum:=by
  rw [selected_coeff,enumeration,List.sum_toFinset f no_duplicate]
theorem actual_projector (a:Y) (ha:pol a a=0):(proj a).trace=0 ∧ (proj a).transpose=proj a:=by
  constructor
  · exact ha
  · ext i j;change a j*a i=a i*a j;ring
lemma source_traceless (a b c d:Y) (ha:pol a a=0) (hb:pol b b=0)
    (hc:pol c c=0) (hd:pol d d=0) (z:ℂ):(path (sources a b c d) z).trace=0:=by
  unfold path;rw [Matrix.trace_sum];apply Finset.sum_eq_zero;intro j _;fin_cases j <;>
    simp [sources,proj,trace_smul,outer_trace,ha,hb,hc,hd]
theorem potential_read (a b c d:Y):
    (potentialFour (sources a b c d)).coeff 156 =
      let u:=p0 a b c d;let v:=p1 a b c d;let w:=p2 a b c d
      (10/3:ℂ)*(u*v+u*w+v*w)-(u^2+v^2+w^2):=by
  simp only [potentialFour,coeff_sub,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,marked_read]
  simp [ordered,trw,twow,sources,four_rank_one,two_rank_one,pol_sym b a,pol_sym c a,pol_sym d a,
    pol_sym c b,pol_sym d b,pol_sym d c,p0,p1,p2];ring
theorem gradient_read (a b c d:Y):
    (commFour (front a b) (back c d)).coeff 156=
      8*p1 a b c d*p2 a b c d-4*p0 a b c d*(p1 a b c d+p2 a b c d):=by
  simp only [commFour,coeff_sub,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,marked_read]
  simp [ordered,trw,front,back,four_rank_one,pol_sym b a,pol_sym c a,pol_sym d a,
    pol_sym c b,pol_sym d b,pol_sym d c,p0,p1,p2];ring
theorem actual_potential_polynomial (a b c d:Y) (ha:pol a a=0) (hb:pol b b=0)
    (hc:pol c c=0) (hd:pol d d=0) (z:ℂ):
    (potentialFour (sources a b c d)).eval z=coef (path (sources a b c d) z) 4:=by
  have H:=(potential_jets _ (source_traceless a b c d ha hb hc hd z)).2.2.2.2
  rw [H,potentialFour,eval_sub,eval_smul,eval_smul,original_trace,original_double]
  simp only [smul_eq_mul,pow_succ,pow_zero,one_mul];ring
lemma comm_trace_identity (X Y:M):((X*Y-Y*X)^2).trace=
    2*((X*Y*X*Y).trace-(X*X*Y*Y).trace):=by
  have a:(X*Y*(X*Y)).trace=(X*Y*X*Y).trace:=by rw [Matrix.mul_assoc (X*Y)]
  have b:(Y*X*(Y*X)).trace=(X*Y*X*Y).trace:=by rw [Matrix.mul_assoc,Matrix.trace_mul_comm Y,←Matrix.mul_assoc]
  have c:(X*Y*(Y*X)).trace=(X*X*Y*Y).trace:=by rw [←Matrix.mul_assoc,Matrix.trace_mul_cycle];simp only [Matrix.mul_assoc]
  have d:(Y*X*(X*Y)).trace=(X*X*Y*Y).trace:=by rw [Matrix.mul_assoc,Matrix.trace_mul_comm Y];simp only [Matrix.mul_assoc]
  rw [sq,mul_sub,sub_mul,sub_mul,trace_sub,trace_sub,trace_sub,a,b,c,d];ring
theorem actual_gradient_polynomial (A B:Label→M) (z:ℂ):
    (commFour A B).eval z=((path A z*path B z-path B z*path A z)^2).trace:=by
  rw [comm_trace_identity,commFour,eval_smul,eval_sub,original_trace,original_trace];rfl
end AdS5CFT4.Protected.GaugedScalar.Marks
#print axioms AdS5CFT4.Protected.GaugedScalar.Marks.actual_potential_polynomial
#print axioms AdS5CFT4.Protected.GaugedScalar.Marks.gradient_read
