import AdS5CFT4.SUSY.SU2HolomorphicDetTower
import AdS5CFT4.SUSY.SU2HolomorphicHighestWeight

/-! Actual highest-weight generators in the three-flavor
Pauli color polynomial. The principal Gram minors and
orientation determinant have exact flavor weights, and
all their products are nonzero actual highest vectors.
There is no appeal here to a formal representation label. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open MvPolynomial Finset
open scoped BigOperators

def gramEntry(i j:Fin 3):Three:=∑r:Fin 3,X (i,r)*X (j,r)
def gramOne:Three:=gramEntry 0 0
def gramTwo:Three:=gramEntry 0 0*gramEntry 1 1-gramEntry 0 1^2

lemma gram_symm(i j:Fin 3):gramEntry i j=gramEntry j i:=by
  unfold gramEntry
  apply sum_congr rfl
  intro r _
  ring

theorem gram_flavor(a b i j:Fin 3):
    flavorE a b (gramEntry i j)=
      (if b=i then gramEntry a j else 0)+(if b=j then gramEntry i a else 0):=by
  rw [gramEntry,flavorE_sum]
  have H(r:Fin 3):flavorE a b (X (i,r)*X (j,r))=
      (if b=i then X (a,r)*X (j,r) else 0)+
        (if b=j then X (i,r)*X (a,r) else 0):=by
    rw [flavorE_mul]
    have E(c:Fin 3):flavorE a b (X (c,r))=if b=c then X (a,r) else 0:=by
      unfold flavorE
      by_cases K:b=c
      · subst c;simp [pderiv_X,Pi.single_apply,mul_ite,ite_mul]
      · simp [pderiv_X,Pi.single_apply,mul_ite,ite_mul,K,Ne.symm K]
    rw [E,E]
    by_cases I:b=i <;>by_cases J:b=j <;>simp [I,J]
  simp_rw [H,Finset.sum_add_distrib]
  by_cases I:b=i <;>by_cases J:b=j <;>simp [I,J,gramEntry]

lemma flavorE_sub(a b:Fin 3)(p q:Three):
    flavorE a b (p-q)=flavorE a b p-flavorE a b q:=by
  simp [flavorE,map_sub,mul_sub,sum_sub_distrib]

lemma gramOne_diag(i:Fin 3):
    flavorE i i gramOne=C (if i=0 then (2:ℂ) else 0)*gramOne:=by
  unfold gramOne
  fin_cases i <;> simp [gram_flavor,map_ofNat] <;> ring

lemma gramTwo_diag(i:Fin 3):
    flavorE i i gramTwo=C (if i<2 then (2:ℂ) else 0)*gramTwo:=by
  unfold gramTwo
  rw [flavorE_sub,flavorE_mul,flavorE_pow]
  fin_cases i <;> simp [gram_flavor,map_ofNat] <;> ring

lemma gramOne_raise(a b:Fin 3)(H:a<b):flavorE a b gramOne=0:=by
  unfold gramOne
  have J:b≠0:=by intro E;subst b;fin_cases a <;>simp_all
  simp [gram_flavor,J]

lemma gramTwo_raise(a b:Fin 3)(H:a<b):flavorE a b gramTwo=0:=by
  unfold gramTwo
  rw [flavorE_sub,flavorE_mul,flavorE_pow]
  fin_cases a <;>fin_cases b <;> simp_all [gram_flavor,gram_symm (1:Fin 3) 0] <;> ring

def diagEval:Three→+*ℂ:=MvPolynomial.eval (fun t:Fin 3×Fin 3=>if t.1=t.2 then 1 else 0)

lemma gramOne_eval:diagEval gramOne=1:=by
  norm_num [diagEval,gramOne,gramEntry,Fin.sum_univ_three]

lemma gramTwo_eval:diagEval gramTwo=1:=by
  norm_num [diagEval,gramTwo,gramEntry,Fin.sum_univ_three]

lemma determinant_eval:diagEval determinantState=1:=by
  norm_num [diagEval,determinantState]

def highestState(a b c:ℕ):Three:=gramOne^a*gramTwo^b*determinantState^c

def trueWeight(a b c:ℕ)(i:Fin 3):ℂ:=
  (if i=0 then 2*(a:ℂ) else 0)+(if i<2 then 2*(b:ℂ) else 0)+c

lemma flavor_weight_pow(i:Fin 3)(p:Three)(w:ℂ)(H:flavorE i i p=C w*p)(n:ℕ):
    flavorE i i (p^n)=C ((n:ℂ)*w)*p^n:=by
  rw [flavorE_pow,H]
  cases n with
  |zero=>simp
  |succ n=>
    simp only [Nat.succ_sub_one,pow_succ,map_mul,map_natCast]
    ring

theorem true_highest(a b c:ℕ):highestWeight (trueWeight a b c) (highestState a b c):=by
  constructor
  · intro i
    unfold highestState trueWeight
    simp only [flavorE_mul,flavor_weight_pow i _ _ (gramOne_diag i),
      flavor_weight_pow i _ _ (gramTwo_diag i),
      flavor_weight_pow i _ _ (by simp [actual_det_flavor] :
        flavorE i i determinantState=C (1:ℂ)*determinantState),map_add,map_mul]
    by_cases A:i=0 <;>by_cases B:i<2 <;> simp [A,B,map_ofNat] <;>ring
  · intro i j H
    unfold highestState
    simp only [flavorE_mul,flavorE_pow,gramOne_raise _ _ H,gramTwo_raise _ _ H,
      actual_det_flavor,if_neg (ne_of_lt H),mul_zero,zero_mul,add_zero]

theorem true_highest_nonzero(a b c:ℕ):highestState a b c≠0:=by
  intro H
  have W:=congrArg diagEval H
  simp [highestState,gramOne_eval,gramTwo_eval,determinant_eval] at W

#print axioms gram_flavor
#print axioms true_highest
#print axioms true_highest_nonzero
end AdS5CFT4.SUSY.SU2Holomorphic
