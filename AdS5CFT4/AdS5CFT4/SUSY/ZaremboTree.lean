import AdS5CFT4.SUSY.ZaremboContour
/-! The actual tree-level Wilson-line electric/scalar kernel in
Euclidean Feynman gauge. Physical input: separated free gauge and
scalar propagators have the same scalar coefficient g²/(4π²|x-y|²)
and independent index Kronecker delta (Zarembo hep-th/0205160v4 §2).
The two gauge insertions carry i². For the fixed linear orthogonal
scalar coupling *every* noncoincident pair of tangent vectors cancels.
This does not prove absence of contact terms, regulator effects or
higher-loop/quantum corrections. -/
noncomputable section
open AdS4CFT3.HopfClifford BigOperators
namespace AdS5CFT4.SUSY.Zarembo
def deltaProp{ι:Type*}[DecidableEq ι](d:ℂ)(i j:ι):ℂ:=if i=j then d else 0
def gaugePair(d:ℂ)(t u:Tangent):ℂ:=
 ∑i:Slot,∑j:Slot,(Complex.I*(t i:ℂ))*(Complex.I*(u j:ℂ))*deltaProp d i j
def scalarPair(d:ℂ)(a b:Scalar→ℝ):ℂ:=
 ∑i:Scalar,∑j:Scalar,(a i:ℂ)*(b j:ℂ)*deltaProp d i j
def dot(t u:Tangent):ℂ:=∑j:Slot,(t j:ℂ)*(u j:ℂ)
theorem orthogonal_dot(t u:Tangent):
 ∑i:Scalar,(scalar t i:ℂ)*(scalar u i:ℂ)=dot t u:=by
 rw [Fintype.sum_sum_type]
 simp [scalar,dot]
lemma gauge_read(d:ℂ)(t u:Tangent):gaugePair d t u= -d*dot t u:=by
 unfold gaugePair dot
 simp only [deltaProp,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i hi
 calc
  _ = (Complex.I*Complex.I)*d*((t i:ℂ)*(u i:ℂ)):=by ring
  _ = _:=by rw [Complex.I_mul_I];ring
lemma scalar_read(d:ℂ)(a b:Scalar→ℝ):scalarPair d a b=d*(∑i:Scalar,(a i:ℂ)*(b i:ℂ)):=by
 unfold scalarPair
 simp only [deltaProp,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i hi
 ring
def sepSq(x y:Tangent):ℝ:=∑j,(x j-y j)^2
def propagator(g:ℝ)(x y:Tangent):ℂ:=(g^2/(4*Real.pi^2*sepSq x y):ℝ)
theorem true_tree_cancellation(g:ℝ)(x y t u:Tangent)(hr:0<sepSq x y):
 gaugePair (propagator g x y) t u+scalarPair (propagator g x y) (scalar t) (scalar u)=0:=by
 rw [gauge_read,scalar_read,orthogonal_dot];ring
theorem true_theta_kernel(g:ℝ)(x:ℝ→Tangent)(s t:ℝ)
 (hr:0<sepSq (x s) (x t))(hs:0<speed (velocity x s))(ht:0<speed (velocity x t)):
 gaugePair (propagator g (x s) (x t)) (velocity x s) (velocity x t)+
 scalarPair (propagator g (x s) (x t))
  (fun i=>speed (velocity x s)*theta (velocity x s) i)
  (fun i=>speed (velocity x t)*theta (velocity x t) i)=0:=by
 simp_rw [physical_scalar _ hs,physical_scalar _ ht]
 exact true_tree_cancellation g _ _ _ _ hr
#print axioms orthogonal_dot
#print axioms gauge_read
#print axioms true_theta_kernel
end AdS5CFT4.SUSY.Zarembo
