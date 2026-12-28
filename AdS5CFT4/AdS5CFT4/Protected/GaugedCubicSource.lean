import AdS5CFT4.Protected.GaugedScalarPotential
import AdS5CFT4.Protected.RCurrentChannel
/-! # The scalar cubic, normalized R-generator, and Maxwell kinetic trace from one action
The dimensional normalization K=L³/(16πG₅) is kept outside all terms.
For a unit SO(6) plane the two antisymmetric indices are both summed in
the original two-form action; the form norm contributes its separate 1/2. -/
noncomputable section
namespace AdS5CFT4.Protected.GaugedScalar.Coupling
open Matrix StressWick Witten Witten.BFExchange Witten.RCurrent
def T (a:Y):M:=outer a a
lemma ot (a b c e:Y):outer a b*outer c e=pol b c • outer a e:=by
  ext i j;rw [Matrix.mul_apply];change (∑ k,(a i*b k)*(c k*e j))=(∑ k,b k*c k)*(a i*e j)
  rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro k _;ring
lemma tri (a b c:Y):(T a*T b*T c).trace=pol a b*pol b c*pol c a:=by
  unfold T;rw [ot,smul_mul_assoc,ot,trace_smul,trace_smul];change _=_
  have R:(outer a c).trace=pol c a:=by change (∑ i,a i*c i)=∑ i,c i*a i;simp_rw [mul_comm]
  rw [R];simp only [smul_eq_mul];ring
def cube (X:M):ℂ:=(X^3).trace/3
def third (A B C:M):ℂ:=cube (A+B+C)-cube (A+B)-cube (A+C)-cube (B+C)+cube A+cube B+cube C
theorem cubic_contraction (a b c:Y):third (T a) (T b) (T c)=2*pol a b*pol b c*pol c a:=by
  have sy (x y:Y):pol x y=pol y x:=by unfold pol;simp_rw [mul_comm]
  unfold third cube
  simp only [pow_succ,pow_zero,one_mul,add_mul,mul_add,trace_add,tri,sy b a,sy c b,sy a c];ring
lemma cube_from_potential {A:M} (h:A.trace=0):cube A=coef A 3:=(potential_jets A h).2.2.2.1.symm
def gen (k l:Fin 6):M:=fun i j=>(if i=k ∧ j=l then 1 else 0)-(if i=l ∧ j=k then 1 else 0)
lemma leftT (k l:Fin 6) (a:Y):gen k l*T a=outer (omega k l a) a:=by
  ext i j;rw [Matrix.mul_apply];unfold gen T outer omega
  by_cases R:k=l
  · subst l;simp
  · by_cases h:i=k <;> by_cases g:i=l <;> simp [h,g,R,Ne.symm R,sub_mul,Finset.sum_sub_distrib,ite_mul]
lemma rightT (k l:Fin 6) (a:Y):T a*gen k l= -outer a (omega k l a):=by
  ext i j;rw [Matrix.mul_apply,Matrix.neg_apply];unfold gen T outer omega
  by_cases R:k=l
  · subst l;simp
  · by_cases h:j=k <;> by_cases g:j=l <;> simp [h,g,R,Ne.symm R,mul_sub,Finset.sum_sub_distrib,mul_ite] <;> ring
theorem source_current (k l:Fin 6) (a b:Y):(T a*(gen k l*T b-T b*gen k l)).trace=chargeVertex k l a b:=by
  rw [leftT,rightT,sub_neg_eq_add,mul_add,trace_add,T,ot,ot,trace_smul,trace_smul]
  change pol a (omega k l b)*pol a b+pol a b*pol a (omega k l b)=_
  unfold chargeVertex;ring
lemma generator_norm (k l:Fin 6) (h:k≠l): (∑ i,∑ j,(gen k l i j)^2)=2:=by
  classical
  have row (i:Fin 6):(∑ j,(gen k l i j)^2)=(if i=k then 1 else 0)+(if i=l then 1 else 0):=by
    by_cases p:i=k
    · subst i;simp [gen,h]
    · by_cases q:i=l
      · subst i;simp [gen,p]
      · simp [gen,p,q]
  simp only [row,Finset.sum_add_distrib];norm_num
theorem maxwell_density (k l:Fin 6) (h:k≠l) (F K:ℝ):
    (K:ℂ)/4*(1/2:ℂ)*(∑ i,∑ j,(gen k l i j)^2)*(F:ℂ)^2=(K/4*F^2:ℝ):=by
  rw [generator_norm k l h];push_cast;ring
end AdS5CFT4.Protected.GaugedScalar.Coupling
#print axioms AdS5CFT4.Protected.GaugedScalar.Coupling.cubic_contraction
#print axioms AdS5CFT4.Protected.GaugedScalar.Coupling.source_current
