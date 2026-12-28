import AdS5CFT4.Perturbative.QSCHahnSymmetry
/-! # Arbitrary-spin physical two-loop Baxter source drops its top degree
Input 0810.0691 (3.5), k=γ₂/2. In x=1/2−iu the source is
2(f(x+1)+f(x−1)−2f(x))+
k(x f(x+1)−(x−1)f(x−1)−(2S+1)f(x)).
On the actual terminated rising-factorial polynomial, prove explicit
finite-difference lowering, with the highest diagonal coefficient
vanishing. This is the physical source, not a presumed generic linear
system of a chosen smaller dimension. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Finset Polynomial
open scoped BigOperators

def secondDiff(n:ℕ)(x:ℂ):ℂ:=rising n (x+1)+rising n (x-1)-2*rising n x
def crossDiff(S n:ℕ)(x:ℂ):ℂ:=x*rising n (x+1)-(x-1)*rising n (x-1)-(2*(S:ℂ)+1)*rising n x

theorem secondDiff_zero(x:ℂ):secondDiff 0 x=0:=by simp [secondDiff,rising] <;>ring
theorem secondDiff_one(x:ℂ):secondDiff 1 x=0:=by simp [secondDiff,rising] <;>ring
theorem secondDiff_succ2(n:ℕ)(x:ℂ):
    secondDiff (n+2) x=((n:ℂ)+2)*((n:ℂ)+1)*rising n (x+1):=by
  have A:=diff_up (n+1) x
  have B:=diff_down (n+1) x
  have C:=diff_up n x
  push_cast at A B
  unfold secondDiff
  linear_combination A+B+((n:ℂ)+2)*C

theorem crossDiff_zero(S:ℕ)(x:ℂ):crossDiff S 0 x= -2*S:=by
  simp [crossDiff,rising]
theorem crossDiff_succ(S n:ℕ)(x:ℂ):
    crossDiff S (n+1) x=2*((n:ℂ)+1-S)*rising (n+1) x-((n:ℂ)+1)^2*rising n x:=by
  unfold crossDiff
  rw [shifted_down n x,←shifted_up (n+1) x]
  rw [rising_succ (n+1),rising_succ n]
  push_cast
  ring

def secondDP:ℕ→Polynomial ℂ
  | 0=>0
  | 1=>0
  | n+2=>C (((n:ℂ)+2)*((n:ℂ)+1))*(risingPoly n).comp (X+1)
def crossDP(S:ℕ):ℕ→Polynomial ℂ
  | 0=>C (-2*(S:ℂ))
  | n+1=>C (2*((n:ℂ)+1-S))*risingPoly (n+1)-C (((n:ℂ)+1)^2)*risingPoly n

theorem secondDP_eval(n:ℕ)(x:ℂ):(secondDP n).eval x=secondDiff n x:=by
  obtain _|_|n:=n
  · simp [secondDP,secondDiff_zero]
  · simp [secondDP,secondDiff_one]
  · simp [secondDP,secondDiff_succ2,rising_eval,eval_comp]

theorem crossDP_eval(S n:ℕ)(x:ℂ):(crossDP S n).eval x=crossDiff S n x:=by
  cases n with
  | zero=>simp [crossDP,crossDiff_zero]
  | succ n=>simp [crossDP,crossDiff_succ,rising_eval]

theorem secondDP_degree(n:ℕ):(secondDP n).natDegree≤n-2:=by
  obtain _|_|n:=n
  · simp [secondDP]
  · simp [secondDP]
  · change (C (((n:ℂ)+2)*((n:ℂ)+1))*(risingPoly n).comp (X+1)).natDegree≤n+2-2
    refine (natDegree_C_mul_le _ _).trans ?_
    exact natDegree_comp_le.trans (by rw [(rising_monic_degree n).2];simp)

theorem crossDP_degree(S n:ℕ):(crossDP S n).natDegree≤n:=by
  cases n with
  | zero=>change (C (-2*(S:ℂ)):Polynomial ℂ).natDegree≤0;rw [natDegree_C]
  | succ n=>
    change (C (2*((n:ℂ)+1-S))*risingPoly (n+1)-C (((n:ℂ)+1)^2)*risingPoly n).natDegree≤n+1
    refine (natDegree_sub_le _ _).trans ?_
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (by simp [(rising_monic_degree (n+1)).2])
    · exact (natDegree_C_mul_le _ _).trans (by rw [(rising_monic_degree n).2];omega)

theorem crossDP_top {S:ℕ}(P:0<S):(crossDP S S).natDegree≤S-1:=by
  obtain _|n:=S
  · omega
  · unfold crossDP
    push_cast
    simp only [sub_self,mul_zero,map_zero,zero_mul,zero_sub,natDegree_neg]
    exact (natDegree_C_mul_le _ _).trans (by rw [(rising_monic_degree n).2])

def sourceP(S:ℕ)(k:ℂ):Polynomial ℂ:=
  ∑n∈range (S+1),C (coefficient S n)*(C 2*secondDP n+C k*crossDP S n)

def sourceF(S:ℕ)(k x:ℂ):ℂ:=
  2*(f S (x+1)+f S (x-1)-2*f S x)+
  k*(x*f S (x+1)-(x-1)*f S (x-1)-(2*(S:ℂ)+1)*f S x)

theorem source_eval(S:ℕ)(k x:ℂ):(sourceP S k).eval x=sourceF S k x:=by
  simp only [sourceP,Polynomial.eval_finsetSum,eval_mul,eval_add,eval_C,secondDP_eval,crossDP_eval]
  unfold sourceF f partialF secondDiff crossDiff
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  ring

theorem source_degree {S:ℕ}(H:0<S)(k:ℂ):(sourceP S k).natDegree≤S-1:=by
  unfold sourceP
  apply natDegree_sum_le_of_forall_le
  intro n hn
  have L:n≤S:=Nat.le_of_lt_succ (mem_range.mp hn)
  refine (natDegree_C_mul_le _ _).trans ?_
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans ((secondDP_degree n).trans (by omega))
  · apply (natDegree_C_mul_le _ _).trans
    by_cases E:n=S
    · subst n;exact crossDP_top H
    · exact (crossDP_degree S n).trans (by omega)

theorem source_reflect(S:ℕ)(k x:ℂ):sourceF S k (1-x)=(-1:ℂ)^S*sourceF S k x:=by
  unfold sourceF
  rw [show 1-x+1=1-(x-1) by ring,show 1-x-1=1-(x+1) by ring]
  simp only [reflection]
  ring

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.source_eval
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.source_degree
