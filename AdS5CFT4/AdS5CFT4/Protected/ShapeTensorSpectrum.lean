import AdS5CFT4.Protected.ShapeTensorJet
/-! Selected genuine transverse-traceless S5 metric shape harmonics.
q≥0 is the additional null homogeneous power; the two skew
covectors give angular rank degree k=q+2. The traced geodesic
second derivative (parallel tangent arguments) is the rough
tensor Laplacian in the unit round metric. The exact derivative
is used to find eigenvalue k(k+4)−2, including the curvature shift.
No assertion of complete tensor harmonic multiplicity. -/
noncomputable section
namespace AdS5CFT4.Protected.ShapeTensor
open Finset Complex Real
open scoped BigOperators
def trace(q:ℕ)(x:V)(F:Frame x):ℂ:=∑i:T,tensor q x (F.E i) (F.E i)
def divergence(q:ℕ)(x:V)(F:Frame x)(a:V):ℂ:=∑i:T,
 deriv (fun t=>tensor q (curve x (F.E i) t) (parallel x (F.E i) (F.E i) t)
   (parallel x (F.E i) a t)) 0
def rough(q:ℕ)(x:V)(F:Frame x)(a b:V):ℂ:=∑i:T,
 deriv (deriv (fun t=>tensor q (curve x (F.E i) t) (parallel x (F.E i) a t)
   (parallel x (F.E i) b t))) 0
theorem symmetric(q:ℕ)(x a b:V):tensor q x a b=tensor q x b a:=by unfold tensor;ring
theorem true_trace(q:ℕ)(x:V)(F:Frame x):trace q x F=0:=by
 unfold trace tensor
 simp_rw [mul_assoc,←pow_two,←mul_sum]
 rw [sum_trace,mul_zero]
theorem true_divergence(q:ℕ)(x:V)(F:Frame x)(a:V):divergence q x F a=0:=by
 unfold divergence
 simp_rw [geodesic_first,W_self,zero_mul,zero_add,sum_add_distrib]
 have E:(∑i:T,(q:ℂ)*Y x^(q-1)*Y (F.E i)*W x (F.E i)*W x a)=0:=by
   simp_rw [←sum_mul,show ∀i:T,(q:ℂ)*Y x^(q-1)*Y (F.E i)*W x (F.E i)=(q:ℂ)*Y x^(q-1)*(Y (F.E i)*W x (F.E i)) by intro;ring,←mul_sum]
   rw [sum_div_first,mul_zero,zero_mul]
 rw [E,zero_add,←mul_sum,sum_div_second,mul_zero]
lemma pows_one(q:ℕ)(z:ℂ):(q:ℂ)*z^(q-1)*z=(q:ℂ)*z^q:=by cases q <;>simp [pow_succ,mul_assoc]
lemma pows_two(q:ℕ)(z:ℂ):(q:ℂ)*((q-1:ℕ):ℂ)*z^(q-2)*z^2=(q:ℂ)*((q:ℂ)-1)*z^q:=by
 rcases q with _|_|q <;>simp [pow_succ,Nat.cast_succ] <;>ring
lemma weighted_cross(q:ℕ)(x:V)(F:Frame x)(a b:V):
 (∑i:T,Y (F.E i)*(W (F.E i) a*W x b+W x a*W (F.E i) b))=
 -2*Y x*W x a*W x b:=by
 calc _=(∑i:T,Y (F.E i)*W (F.E i) a)*W x b+W x a*(∑i:T,Y (F.E i)*W (F.E i) b):=by
         rw [sum_mul,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
      _=_:=by rw [sum_YW,sum_YW];ring
lemma angular_skew_second(x:V)(F:Frame x)(a b:V)(ha:realDot x a=0)(hb:realDot x b=0):
 (∑i:T,((-W x a+(realDot a (F.E i):ℂ)*W x (F.E i))*W x b+
   2*W (F.E i) a*W (F.E i) b+W x a*(-W x b+(realDot b (F.E i):ℂ)*W x (F.E i))))=
 -10*W x a*W x b:=by
 calc _=((∑_:T,-W x a)+(∑i:T,(realDot a (F.E i):ℂ)*W x (F.E i)))*W x b+
        2*(∑i:T,W (F.E i) a*W (F.E i) b)+
        W x a*((∑_:T,-W x b)+(∑i:T,(realDot b (F.E i):ℂ)*W x (F.E i))):=by
        rw [←sum_add_distrib,←sum_add_distrib,sum_mul,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
        apply sum_congr rfl;intro i _;ring
      _=_:=by rw [sum_parallel x F a ha,sum_parallel x F b hb,sum_WW];norm_num [Finset.sum_const] <;>ring
theorem actual_rough_eigen(q:ℕ)(x:V)(F:Frame x)(a b:V)(ha:realDot x a=0)(hb:realDot x b=0):
 rough q x F a b= -(((q:ℂ)+2)*((q:ℂ)+6)-2)*tensor q x a b:=by
 unfold rough
 simp_rw [geodesic_second,tensor_jet_dd,sum_add_distrib,sum_sub_distrib]
 have A:(∑i:T,(q:ℂ)*((q-1:ℕ):ℂ)*Y x^(q-2)*Y (F.E i)^2*W x a*W x b)=
   -(q:ℂ)*((q:ℂ)-1)*Y x^q*W x a*W x b:=by
   rw [←sum_mul,←sum_mul,←mul_sum,sum_YY]
   calc _= -((q:ℂ)*((q-1:ℕ):ℂ)*Y x^(q-2)*Y x^2)*W x a*W x b:=by ring
        _=_:=by rw [pows_two];ring
 have B:(∑_i:T,(q:ℂ)*Y x^(q-1)*Y x*W x a*W x b)=5*(q:ℂ)*Y x^q*W x a*W x b:=by
   simp_rw [pows_one];norm_num [Finset.sum_const];ring
 have C:(∑i:T,2*(q:ℂ)*Y x^(q-1)*Y (F.E i)*(W (F.E i) a*W x b+W x a*W (F.E i) b))=
   -4*(q:ℂ)*Y x^q*W x a*W x b:=by
   have E(i:T):2*(q:ℂ)*Y x^(q-1)*Y (F.E i)*(W (F.E i) a*W x b+W x a*W (F.E i) b)=
     (2*(q:ℂ)*Y x^(q-1))*(Y (F.E i)*(W (F.E i) a*W x b+W x a*W (F.E i) b)):=by ring
   simp_rw [E,←mul_sum,weighted_cross q]
   calc _= -4*((q:ℂ)*Y x^(q-1)*Y x)*W x a*W x b:=by ring
        _=_:=by rw [pows_one];ring
 rw [A,B,C,←mul_sum,angular_skew_second x F a b ha hb]
 unfold tensor;ring
/-- The selected tensor is genuine and nonzero, at a real unit
sphere point and real unit tangent direction. -/
def basis(a:A):V:=fun b=>if a=b then 1 else 0
theorem nonzero_actual(q:ℕ):realDot (basis 0) (basis 0)=1∧realDot (basis 0) (basis 2)=0∧
 realDot (basis 2) (basis 2)=1∧tensor q (basis 0) (basis 2) (basis 2)=1:=by
 norm_num [realDot,basis,tensor,W_read,Y,pair,u,v,Fin.sum_univ_six]
end AdS5CFT4.Protected.ShapeTensor
#print axioms AdS5CFT4.Protected.ShapeTensor.true_trace
#print axioms AdS5CFT4.Protected.ShapeTensor.true_divergence
#print axioms AdS5CFT4.Protected.ShapeTensor.actual_rough_eigen
#print axioms AdS5CFT4.Protected.ShapeTensor.nonzero_actual
