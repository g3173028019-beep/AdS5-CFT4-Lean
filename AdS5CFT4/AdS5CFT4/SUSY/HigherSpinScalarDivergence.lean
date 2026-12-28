import AdS5CFT4.SUSY.HigherSpinScalarTensor
/-! True covariant higher-spin breaking in the scalar spin-two
channel, not a kinematic norm or total stress Ward ansatz.
The improvement is differentiated in the original coefficient
chart, and the noncommutation of the actual colour derivatives
produces the physical curvature force. -/
namespace AdS5CFT4.SUSY.HigherSpinScalar
open AdS5CFT4.Gauge BigOperators
variable {R:Type*}[CommRing R]{N:ℕ}
def transport(p:Chart R)(B:Connection N R)(X:Colour N R)(ν:Space):R:=
 ∑μ:Space,pair (cov p B μ X) (cov p B ν (cov p B μ X))
def curvatureForce(p:Chart R)(B:Connection N R)(X:Colour N R)(ν:Space):R:=
 ∑μ:Space,pair (cov p B μ X) (bracket (curv p B μ ν) X)
theorem actual_kin_deriv(p:Chart R)(B:Connection N R)(X:Colour N R)(ν:Space):
 p.partialD ν (kin p B X)=2*transport p B X ν:=by
 unfold kin transport
 rw [map_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro μ _
 exact d_square p B ν (cov p B μ X)
theorem actual_row_deriv(p:Chart R)(B:Connection N R)(X:Colour N R)(ν:Space):
 (∑μ:Space,p.partialD μ (pair (cov p B μ X) (cov p B ν X)))=
 pair (D2 p B X) (cov p B ν X)+transport p B X ν+curvatureForce p B X ν:=by
 unfold D2 transport curvatureForce
 rw [pair_sum_left]
 simp only [d_pair p B,Finset.sum_add_distrib]
 have H(μ:Space):cov p B μ (cov p B ν X)=
  cov p B ν (cov p B μ X)+bracket (curv p B μ ν) X:=by
  exact (sub_eq_iff_eq_add.mp (curvature_on_adjoint p B μ ν X)).trans (add_comm _ _)
 simp_rw [H,pair_add_right,Finset.sum_add_distrib]
 abel
lemma actual_third(p:Chart R)(ν:Space)(f:R):
 (∑μ:Space,p.partialD μ (p.partialD μ (p.partialD ν f)))=p.partialD ν (laplacian p f):=by
 unfold laplacian
 rw [map_sum]
 apply Finset.sum_congr rfl
 intro μ _
 rw [p.commute' μ ν f,p.commute' μ ν]
lemma d_delta(p:Chart R)(μ ν:Space)(f:R):
 p.partialD μ (delta μ ν*f)=if μ=ν then p.partialD ν f else 0:=by
 by_cases h:μ=ν <;>simp [delta,h]
theorem actual_lap_derivative(p:Chart R)(B:Connection N R)(X:Colour N R)(ν:Space):
 p.partialD ν (laplacian p (pair X X))=
 2*(2*transport p B X ν+pair (cov p B ν X) (D2 p B X)+pair X (cov p B ν (D2 p B X))):=by
 rw [actual_lap_square]
 rw [show p.partialD ν (2*(kin p B X+pair X (D2 p B X)))=
  2*p.partialD ν (kin p B X+pair X (D2 p B X)) from dnat p ν 2 _]
 rw [map_add,actual_kin_deriv,d_pair p B]
 ring
theorem actual_divergence(p:Chart R)(B:Connection N R)(X:Colour N R)(ν:Space):
 (∑μ:Space,p.partialD μ (current24 p B X μ ν))=
 18*pair (D2 p B X) (cov p B ν X)-6*pair X (cov p B ν (D2 p B X))+
 24*curvatureForce p B X ν:=by
 have d24(μ:Space)(f:R):p.partialD μ (24*f)=24*p.partialD μ f:=dnat p μ 24 _
 have d6(μ:Space)(f:R):p.partialD μ (6*f)=6*p.partialD μ f:=dnat p μ 6 _
 have d4(μ:Space)(f:R):p.partialD μ (4*f)=4*p.partialD μ f:=dnat p μ 4 _
 unfold current24
 simp only [mul_assoc,map_add,map_sub,d24,d6,d4,d_delta,Finset.sum_add_distrib,Finset.sum_sub_distrib,
  ←Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
 rw [actual_row_deriv,actual_kin_deriv,actual_third,actual_lap_derivative]
 rw [pair_symm (cov p B ν X) (D2 p B X)]
 ring
/-- Original free equations, not just the limit of a putative
anomalous dimension, force the actual improved divergence to zero. -/
theorem actual_free_conserved(p:Chart R)(B:Connection N R)(X:Colour N R)
 (he:D2 p B X=0)(hf:∀μ ν,curv p B μ ν=0)(ν:Space):
 (∑μ:Space,p.partialD μ (current24 p B X μ ν))=0:=by
 rw [actual_divergence,he]
 simp [cov,bracket,pair,curvatureForce,hf]
#print axioms actual_kin_deriv
#print axioms actual_row_deriv
#print axioms actual_divergence
#print axioms actual_free_conserved
end AdS5CFT4.SUSY.HigherSpinScalar
