import AdS5CFT4.SUSY.InstantonTwistTripleCircle
/-! All integer Laurent atoms of an actual triple propagator.
The two atoms produced by the genuine spin projector have
nonzero contour only for 2≤k≤S, with the common affine
denominator and power exactly measured. -/
noncomputable section
namespace AdS5CFT4.SUSY.InstantonTwist
open Finset Metric Set Complex
open scoped Topology

def rayAtom(A B:ℂ)(k:ℤ)(z:ℂ):ℂ:=z^k*tripleBase A B z
def rayAtomIntegral(A B:ℂ)(R:ℝ)(k:ℤ):ℂ:=
 circleUnit⁻¹*(∮ z in C(0,R),rayAtom A B k z)

lemma ray_sphere_ne(R:ℝ)(hR:0<R)(z:ℂ)(hz:z∈sphere (0:ℂ) R):z≠0:=by
 intro h;subst z
 simp at hz
 exact hR.ne' hz.symm
lemma rayAtom_cont(A B:ℂ)(R:ℝ)(k:ℤ)(hR:0<R)
    (h:∀z∈closedBall (0:ℂ) R,A-B*z≠0):
 ContinuousOn (rayAtom A B k) (sphere 0 R):=by
 have T:ContinuousOn (tripleBase A B) (sphere 0 R):=
   (triple_differentiable A B R h).continuousOn.mono sphere_subset_closedBall
 exact (continuous_id.continuousOn.zpow₀ k (fun z hz=>Or.inl (ray_sphere_ne R hR z hz))).mul T
lemma rayAtom_integrable(A B:ℂ)(R:ℝ)(k:ℤ)(hR:0<R)
    (h:∀z∈closedBall (0:ℂ) R,A-B*z≠0):
 CircleIntegrable (rayAtom A B k) 0 R:=
 (rayAtom_cont A B R k hR h).circleIntegrable hR.le

theorem rayAtom_neg(A B:ℂ)(R:ℝ)(n:ℕ)(hR:0<R)
    (h:∀z∈closedBall (0:ℂ) R,A-B*z≠0):
 rayAtomIntegral A B R (-((n+1:ℕ):ℤ))=((n+2).choose 2:ℂ)*B^n/A^(n+3):=by
 have F:rayAtom A B (-((n+1:ℕ):ℤ))=(fun z=> (1/z^(n+1))*tripleBase A B z):=by
   funext z
   unfold rayAtom
   rw [zpow_neg,zpow_natCast,one_div]
 rw [rayAtomIntegral,F,←tripleNegCircle,actual_triple_circle A B R n hR h]
theorem rayAtom_positive(A B:ℂ)(R:ℝ)(n:ℕ)(hR:0<R)
    (h:∀z∈closedBall (0:ℂ) R,A-B*z≠0):
 rayAtomIntegral A B R (n:ℤ)=0:=by
 simp [rayAtomIntegral,rayAtom,zpow_natCast,actual_triple_positive_circle A B R n hR h]

def atomCoeff(S k:ℕ):ℂ:=if 2≤k∧k≤S then
 (-1:ℂ)^k*(S+2).choose k*(k.choose 2)*((S+2-k).choose 2) else 0

theorem rayAtom_pair(A B:ℂ)(R:ℝ)(S k:ℕ)(hR:0<R)
    (h:∀z∈closedBall (0:ℂ) R,A-B*z≠0):
 (-1:ℂ)^k*((S+2).choose k:ℂ)*rayAtomIntegral A B R (1-(k:ℤ))*
     rayAtomIntegral A B R ((k:ℤ)-S-1)=atomCoeff S k*(B^(S-2)/A^(S+4)):=by
 by_cases hk:2≤k
 · by_cases hs:k≤S
   · have E:1-(k:ℤ)= -((k-2+1:ℕ):ℤ):=by omega
     have F:(k:ℤ)-S-1= -((S-k+1:ℕ):ℤ):=by omega
     rw [E,F,rayAtom_neg A B R _ hR h,rayAtom_neg A B R _ hR h,atomCoeff,if_pos ⟨hk,hs⟩]
     rw [show k-2+2=k by omega,show S-k+2=S+2-k by omega]
     have H1:k-2+(S-k)=S-2:=by omega
     have H2:k-2+3+(S-k+3)=S+4:=by omega
     rw [←H1,pow_add,←H2,pow_add]
     ring
   · have E:(k:ℤ)-S-1=((k-(S+1):ℕ):ℤ):=by omega
     rw [E,rayAtom_positive A B R _ hR h,atomCoeff,if_neg (by omega),mul_zero,zero_mul]
 · have E:1-(k:ℤ)=((1-k:ℕ):ℤ):=by omega
   rw [E,rayAtom_positive A B R _ hR h,atomCoeff,if_neg (by omega),mul_zero,zero_mul,zero_mul]

#print axioms rayAtom_integrable
#print axioms rayAtom_neg
#print axioms rayAtom_pair
end AdS5CFT4.SUSY.InstantonTwist
