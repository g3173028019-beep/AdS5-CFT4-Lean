import AdS5CFT4.Protected.SO6SingletSmallRankTrace
/-! Sum the actual polarized trace identities over all six
original scalar flavors, before any Gram/spectral reduction. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet.SmallRank
open Matrix Finset
abbrev Fields(n:ℕ):=Fin 6→M n
variable {n:ℕ}

def A(X:Fields n):ℂ:=∑s,∑t,(X s*X s*X t*X t).trace
def B(X:Fields n):ℂ:=∑s,∑t,(X s*X t*X s*X t).trace
def C2(X:Fields n):ℂ:=(∑s,(X s*X s).trace)^2
def E(X:Fields n):ℂ:=∑s,∑t,(X s*X t).trace^2

lemma C_expand(X:Fields n):
 C2 X=∑s,∑t,(X s*X s).trace*(X t*X t).trace:=by
 unfold C2;rw [pow_two,sum_mul];simp_rw [mul_sum]

theorem actual_rank2_relation(X:Fields 2)(hx:∀s,(X s).trace=0):
 A X=C2 X/2 ∧ B X=E X-C2 X/2:=by
 unfold A B E
 rw [C_expand]
 constructor
 · simp_rw [rank2_block _ _ (hx _) (hx _),←sum_div]
 · simp_rw [rank2_alternating _ _ (hx _) (hx _),sum_sub_distrib,←sum_div]

theorem actual_rank3_relation(X:Fields 3)(hx:∀s,(X s).trace=0):
 4*A X+2*B X=C2 X+2*E X:=by
 unfold A B E
 rw [C_expand]
 simp_rw [mul_sum,←sum_add_distrib,rank3_polarized _ _ (hx _) (hx _)]

/-- The actual polynomials descend to the indicated independent
coordinate candidates at each small rank. -/
theorem actual_rank2_coordinate(X:Fields 2)(hx:∀s,(X s).trace=0)(a b c e:ℂ):
 a*A X+b*B X+c*C2 X+e*E X=(a/2-b/2+c)*C2 X+(b+e)*E X:=by
 rw [(actual_rank2_relation X hx).1,(actual_rank2_relation X hx).2];ring

theorem actual_rank3_coordinate(X:Fields 3)(hx:∀s,(X s).trace=0)(a b c e:ℂ):
 a*A X+b*B X+c*C2 X+e*E X=(a-2*b)*A X+(b/2+c)*C2 X+(b+e)*E X:=by
 linear_combination (b/2)*actual_rank3_relation X hx

#print axioms actual_rank2_coordinate
#print axioms actual_rank3_coordinate
end AdS5CFT4.Protected.SixSinglet.SmallRank
