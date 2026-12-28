import AdS5CFT4.Gauge.StressTrace
/-! A selected dimension-four spin-two scalar-flavor bilinear
in the actual finite-colour N=4 matrix connection. In the free
limit its tracefree improvement is the scalar conserved
twist-two current. Choose a complex null SO6 polarization later
to obtain the [0,2,0] flavor channel, rather than total stress.
We clear a factor 24 for an arbitrary commutative chart. -/
namespace AdS5CFT4.SUSY.HigherSpinScalar
open AdS5CFT4.Gauge BigOperators
variable {R:Type*}[CommRing R]{N:ℕ}
def kin(p:Chart R)(B:Connection N R)(X:Colour N R):R:=
 ∑μ:Space,pair (cov p B μ X) (cov p B μ X)
def D2(p:Chart R)(B:Connection N R)(X:Colour N R):Colour N R:=
 ∑μ:Space,cov p B μ (cov p B μ X)
def current24(p:Chart R)(B:Connection N R)(X:Colour N R)(μ ν:Space):R:=
 24*pair (cov p B μ X) (cov p B ν X)-6*delta μ ν*kin p B X
 -4*p.partialD μ (p.partialD ν (pair X X))+delta μ ν*laplacian p (pair X X)
lemma d_pair(p:Chart R)(B:Connection N R)(μ:Space)(X Y:Colour N R):
 p.partialD μ (pair X Y)=pair (cov p B μ X) Y+pair X (cov p B μ Y):=
 trace_product_rule p (pack B (fun _=>0)) (.inl μ) X Y
lemma pair_sum_left{ι:Type*}[Fintype ι](X:ι→Colour N R)(Y:Colour N R):
 pair (∑i:ι,X i) Y=∑i:ι,pair (X i) Y:=by
 simp [pair,Finset.sum_mul,Matrix.trace_sum]
lemma pair_sum_right{ι:Type*}[Fintype ι](X:Colour N R)(Y:ι→Colour N R):
 pair X (∑i:ι,Y i)=∑i:ι,pair X (Y i):=by
 simp [pair,Finset.mul_sum,Matrix.trace_sum]
lemma d_square(p:Chart R)(B:Connection N R)(μ:Space)(X:Colour N R):
 p.partialD μ (pair X X)=2*pair X (cov p B μ X):=by
 rw [d_pair p B,pair_symm (cov p B μ X) X]
 ring
lemma dnat(p:Chart R)(μ:Space)(n:ℕ)(x:R):p.partialD μ ((n:R)*x)=(n:R)*p.partialD μ x:=by
 rw [←nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
theorem actual_lap_square(p:Chart R)(B:Connection N R)(X:Colour N R):
 laplacian p (pair X X)=2*(kin p B X+pair X (D2 p B X)):=by
 unfold laplacian kin D2
 rw [pair_sum_right]
 have L(μ:Space):p.partialD μ (p.partialD μ (pair X X))=
  2*(pair (cov p B μ X) (cov p B μ X)+pair X (cov p B μ (cov p B μ X))):=by
  rw [d_square p B]
  rw [show p.partialD μ (2*pair X (cov p B μ X))=2*p.partialD μ (pair X (cov p B μ X)) from dnat p μ 2 _]
  rw [d_pair p B]
 simp only [L,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
theorem actual_symmetric(p:Chart R)(B:Connection N R)(X:Colour N R)(μ ν:Space):
 current24 p B X μ ν=current24 p B X ν μ:=by
 unfold current24
 rw [pair_symm (cov p B μ X),p.commute' μ ν]
 by_cases H:μ=ν <;>simp [delta,H,Ne.symm]
theorem actual_tracefree(p:Chart R)(B:Connection N R)(X:Colour N R):
 (∑μ:Space,current24 p B X μ μ)=0:=by
 simp only [current24,delta, ↓reduceIte,mul_one,one_mul,Finset.sum_add_distrib,
  Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
 rw [←Finset.mul_sum,←Finset.mul_sum]
 change 24*kin p B X-4*(6*kin p B X)-4*laplacian p (pair X X)+4*laplacian p (pair X X)=0
 ring
theorem actual_gauge_invariant(p:Chart R)(B:Connection N R)(X:Colour N R)(g:(Colour N R)ˣ)(μ ν:Space):
 current24 p (changeFrame p g B) (conjugate g X) μ ν=current24 p B X μ ν:=by
 simp [current24,kin,cov_change,pair_conjugate]
#print axioms actual_lap_square
#print axioms actual_symmetric
#print axioms actual_tracefree
#print axioms actual_gauge_invariant
end AdS5CFT4.SUSY.HigherSpinScalar
