import AdS5CFT4.Protected.GlobalContactPrimaryCoefficients
/-! Apply the original ambient lowering generators to each
factor of the actual two-particle highest-spin wave. Their
sum vanishes in every direction w by the genuine neighboring
coefficient recurrence, not just in one collinear component. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalContactSpin
open Finset Complex

def paired(d l:ℕ)(v:Vec)(z w:Ambient):ℂ:=
 ∑k∈range (l+1),pc d k (l-k)*wave d k v z*wave d (l-k) v w

/-- The coproduct of the two actual ambient scalar vector
fields. -/
def lowerPair(d l:ℕ)(v w:Vec)(z₁ z₂:Ambient):ℂ:=
 ∑k∈range (l+1),pc d k (l-k)*
  (Kaction w (wave d k v) z₁*wave d (l-k) v z₂+
   wave d k v z₁*Kaction w (wave d (l-k) v) z₂)

theorem actual_primary(d l:ℕ)(hd:0<d)(v w:Vec)(z₁ z₂:Ambient)(h₁:z₁.1≠0)(h₂:z₂.1≠0):
 lowerPair d l v w z₁ z₂=0:=by
 unfold lowerPair
 simp_rw [mul_add,sum_add_distrib]
 rw [sum_range_succ' (f:=fun k=>pc d k (l-k)*(Kaction w (wave d k v) z₁*wave d (l-k) v z₂))]
 rw [sum_range_succ (f:=fun k=>pc d k (l-k)*(wave d k v z₁*Kaction w (wave d (l-k) v) z₂))]
 simp only [Nat.sub_self]
 rw [actual_lower_zero,actual_lower_zero]
 simp only [zero_mul,mul_zero,add_zero,zero_add]
 rw [←sum_add_distrib]
 apply sum_eq_zero;intro k hk
 have hk':k<l:=mem_range.mp hk
 have E:l-k=(l-(k+1))+1:=by omega
 rw [actual_lower d k v w z₁ h₁,E,actual_lower d (l-(k+1)) v w z₂ h₂]
 have R:=primary_recurrence d k (l-(k+1)) hd
 linear_combination (2:ℂ)*bil v w*wave d k v z₁*wave d (l-(k+1)) v z₂*R

#print axioms actual_primary
end AdS5CFT4.Protected.GlobalContactSpin
