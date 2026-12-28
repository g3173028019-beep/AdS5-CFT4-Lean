import AdS5CFT4.Perturbative.HolomorphicFtermVertex

/-! Actual bosonic polynomial realization of global
flavor gl(f) number/transfer generators at the three
SU(2) color coordinates. The quadratic Casimir is
computed by true derivative composition, retaining the
single-contraction normal-order term. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open MvPolynomial Finset
open scoped BigOperators
variable {F:Type*}[Fintype F][DecidableEq F]
abbrev V(F:Type*):=MvPolynomial (F×Fin 3) ℂ

def flavorE(a b:F)(p:V F):V F:=∑r:Fin 3,X (a,r)*pderiv (b,r) p

def normalTwo(a b c d:F)(p:V F):V F:=
  ∑r:Fin 3,∑s:Fin 3,X (a,r)*X (c,s)*pderiv (b,r) (pderiv (d,s) p)

lemma flavorE_add(a b:F)(p q:V F):flavorE a b (p+q)=flavorE a b p+flavorE a b q:=by
  simp [flavorE,map_add,mul_add,sum_add_distrib]

lemma flavorE_sum {ι:Type*}(s:Finset ι)(p:ι→V F)(a b:F):
    flavorE a b (∑i∈s,p i)=∑i∈s,flavorE a b (p i):=by
  classical
  induction s using Finset.induction with
  | empty=>simp [flavorE]
  | insert i s H IH=>simp [H,flavorE_add,IH]

lemma derivative_hit(a b c d:F)(r:Fin 3)(p:V F):
    (∑s:Fin 3,X (a,r)*(pderiv (b,r) (X (c,s))*pderiv (d,s) p))=
      if b=c then X (a,r)*pderiv (d,r) p else 0:=by
  by_cases E:b=c
  · subst c
    simp [pderiv_X,Pi.single_apply,ite_mul,mul_ite]
  · simp [pderiv_X,Pi.single_apply,mul_ite,ite_mul,E,Ne.symm E]

theorem actual_flavor_composition(a b c d:F)(p:V F):
    flavorE a b (flavorE c d p)=(if b=c then flavorE a d p else 0)+normalTwo a b c d p:=by
  unfold flavorE
  simp only [map_sum,Finset.mul_sum,pderiv_mul,mul_add,Finset.sum_add_distrib]
  simp_rw [derivative_hit]
  unfold normalTwo
  simp only [mul_assoc]
  by_cases H:b=c <;> simp [H]

theorem normalTwo_swap(a b c d:F)(p:V F):
    normalTwo a b c d p=normalTwo c d a b p:=by
  unfold normalTwo
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro r _
  rw [pderiv_comm (b,r) (d,s)]
  ring

def pairForm(a b:F)(p:V F):V F:=normalTwo a a b b p-normalTwo a b b a p

lemma pairForm_symm(a b:F)(p:V F):pairForm a b p=pairForm b a p:=by
  unfold pairForm
  rw [normalTwo_swap a a b b,normalTwo_swap a b b a]
lemma pairForm_self(a:F)(p:V F):pairForm a a p=0:=by simp [pairForm]

theorem pair_casimir(a b:F)(p:V F):
    pairForm a b p=flavorE a a (flavorE b b p)-flavorE a b (flavorE b a p)+
      (if a=b then 0 else flavorE a a p):=by
  rw [actual_flavor_composition,actual_flavor_composition]
  unfold pairForm
  by_cases H:a=b <;> simp [H] <;>ring

def occupation(p:V F):V F:=∑a:F,flavorE a a p
def flavorCasimir(p:V F):V F:=∑a:F,∑b:F,flavorE a b (flavorE b a p)
def orderedPairH(p:V F):V F:=∑a:F,∑b:F,pairForm a b p

lemma offdiag_number(a:F)(p:V F):
    (∑b:F,if a=b then 0 else flavorE a a p)=
      ((Fintype.card F:V F)-1)*flavorE a a p:=by
  have J(b:F):(if a=b then 0 else flavorE a a p)=
      flavorE a a p-(if a=b then flavorE a a p else 0):=by by_cases H:a=b <;> simp [H]
  simp_rw [J,Finset.sum_sub_distrib]
  simp [nsmul_eq_mul]
  ring

theorem actual_flavor_casimir(p:V F):
    orderedPairH p=occupation (occupation p)+((Fintype.card F:V F)-1)*occupation p-flavorCasimir p:=by
  unfold orderedPairH
  simp_rw [pair_casimir,Finset.sum_add_distrib,Finset.sum_sub_distrib,offdiag_number]
  unfold occupation flavorCasimir
  simp only [flavorE_sum,Finset.mul_sum]
  ring

#print axioms actual_flavor_composition
#print axioms actual_flavor_casimir
end AdS5CFT4.SUSY.SU2Holomorphic
