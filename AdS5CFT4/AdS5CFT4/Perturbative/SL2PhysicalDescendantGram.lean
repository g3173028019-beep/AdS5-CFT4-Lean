import AdS5CFT4.Perturbative.SL2DescendantBasis
import AdS5CFT4.SUSY.DoubletonGram
/-! Relate the real divided-derivative occupation coordinates
used by the actual light-ray Hamiltonian to the independent
true tensor singleton Bargmann norm and translation action,
not an assigned Euclidean Gram. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2
open Finset AdS5CFT4.SUSY.Singleton
open scoped TensorProduct

def dividedPair(s t:Finset (Fin 4))(k l:ℕ):DoubleFock:=
  (1/((k.factorial:ℂ)*(l.factorial:ℂ))) • colPair s t k l

theorem actual_pair_raise(s t:Finset (Fin 4))(k l:ℕ):
    doubleOp (P 0 0) (dividedPair s t k l)=
      (k+1:ℂ) • dividedPair s t (k+1) l+(l+1:ℂ) • dividedPair s t k (l+1):=by
  unfold dividedPair
  rw [map_smul]
  have H:doubleOp (P 0 0) (colPair s t k l)=
    colPair s t (k+1) l+colPair s t k (l+1):=by
    unfold doubleOp colPair
    rw [LinearMap.add_apply,TensorProduct.map_tmul,TensorProduct.map_tmul,
      LinearMap.id_apply,LinearMap.id_apply,col_raise,col_raise]
  rw [H,smul_add,smul_smul,smul_smul,Nat.factorial_succ,Nat.factorial_succ]
  have A:(k.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  have B:(l.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero l
  push_cast
  have E:(1/((k.factorial:ℂ)*l.factorial))=(k+1:ℂ)*(1/((k+1)*k.factorial*l.factorial)):=by
    field_simp [A,B,show (k+1:ℂ)≠0 by exact_mod_cast Nat.succ_ne_zero k] <;> ring
  have F:(1/((k.factorial:ℂ)*l.factorial))=(l+1:ℂ)*(1/(k.factorial*((l+1)*l.factorial))):=by
    field_simp [A,B,show (l+1:ℂ)≠0 by exact_mod_cast Nat.succ_ne_zero l] <;> ring
  rw [←E,←F]

def dividedState(s t:Finset (Fin 4))(n:ℕ)(v:Fin (n+1)→ℝ):DoubleFock:=
  degreeVec s t n (fun i=>(v i:ℂ)/(i.val.factorial*(n-i.val).factorial:ℂ))

theorem actual_divided_gram(s t:Finset (Fin 4))(n:ℕ)(v:Fin (n+1)→ℝ):
    (doubleGram (dividedState s t n v) (dividedState s t n v)).re=∑i,v i^2:=by
  unfold dividedState
  rw [degree_gram]
  apply sum_congr rfl
  intro i _
  rw [degree_weight,Complex.normSq_div,Complex.normSq_mul]
  simp only [Complex.normSq_ofReal,Complex.normSq_natCast]
  have A:(i.val.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero i.val
  have B:((n-i.val).factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (n-i.val)
  field_simp [A,B] <;> ring

#print axioms actual_pair_raise
#print axioms actual_divided_gram
end AdS5CFT4.Perturbative.SL2
