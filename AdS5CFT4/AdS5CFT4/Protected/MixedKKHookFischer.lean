import AdS5CFT4.Protected.MixedKKHookProjection
/-! Genuine measured complex Gaussian Fischer dual of the transverse
hook, including the correction for nonorthogonal external scalar
polarizations. The test space consists of actual homogeneous,
ambient harmonic, radial-transverse and divergence-free vector
polynomials, not an assumed orthonormal list of SO(6) states. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.HookProjection
open KK.Polarization RoundFive MvPolynomial Finset
open AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate
def pairing(V F:VPoly):ℂ:=∑ i,Gaussian.inner (V i) (F i)
def dotEval(z y:Six)(F:VPoly):ℂ:=∑ i,z i*eval y (F i)
lemma dir_X(z:Six)(i:Axis):dir z (X i:P)=C (z i):=by
 rw [ddir]
 classical
 simp only [pderiv_X,Pi.single_apply]
 rw [sum_eq_single i]
 · simp [Algebra.smul_def,MvPolynomial.algebraMap_eq]
 · intro j _ h;simp [h,Ne.symm h]
 · simp
lemma radial_direction(y z:Six)(F:VPoly)(h:radial F=0):
 (∑ i,y i*eval y (dir z (F i)))= -(dotEval z y F):=by
 have E:=congrArg (fun f=>eval y (dir z f)) h
 unfold radial at E
 simp only [map_sum,map_zero,dir_mul,dir_X,map_add,map_mul,eval_X,eval_C,Finset.sum_add_distrib] at E
 unfold dotEval
 exact eq_neg_of_add_eq_zero_right E
lemma raw_pair(k:ℕ)(y z:Six)(F:VPoly)(H:∀i,(F i).IsHomogeneous (k+2))(T:radial F=0):
 pairing (raw k (bar y) (bar z)) F=(((k:ℂ)+3)*((k+1).factorial:ℂ))*dotEval z y F:=by
 have E(i:Axis):Gaussian.inner (raw k (bar y) (bar z) i) (F i)=
  z i*((k+2).factorial:ℂ)*eval y (F i)-y i*((k+1).factorial:ℂ)*eval y (dir z (F i)):=by
   unfold raw
   rw [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,scale_left,scale_left,reproduce _ y _ (H i),adj_lin z]
   have D:(dir z (F i)).IsHomogeneous (k+1):=by simpa using dir_hom (k+2) z _ (H i)
   rw [reproduce _ y _ D]
   simp [bar,mul_assoc]
 unfold pairing
 simp_rw [E,sum_sub_distrib,show ∀ i:Axis,z i*((k+2).factorial:ℂ)*eval y (F i)=((k+2).factorial:ℂ)*(z i*eval y (F i)) by intro;ring,
  show ∀i:Axis,y i*((k+1).factorial:ℂ)*eval y (dir z (F i))=((k+1).factorial:ℂ)*(y i*eval y (dir z (F i))) by intro;ring]
 rw [←mul_sum,←mul_sum,←dotEval,radial_direction y z F T,Nat.factorial_succ (k+1)]
 push_cast;ring
lemma gradient_pair(k:ℕ)(y:Six)(F:VPoly)(H:∀i,(F i).IsHomogeneous (k+2))(L:∀i,lap (F i)=0)(V:div F=0):
 pairing (grad k (bar y)) F=0:=by
 have E(i:Axis):Gaussian.inner (grad k (bar y) i) (F i)=
  -(((k:ℂ)+1)*((k+1).factorial:ℂ))*eval y (pderiv i (F i)):=by
   unfold grad
   rw [show ((k+1:ℕ):P)=C ((k:ℂ)+1) by simp,scale_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,mul_assoc (radiusSq),lap_adj,L i,actual_adjoint]
   have D:(pderiv i (F i)).IsHomogeneous (k+1):=by simpa using (H i).pderiv (i:=i)
   rw [reproduce _ y _ D]
   simp [Gaussian.inner, mul_assoc]
 unfold pairing
 simp_rw [E,←mul_sum,←map_sum]
 change -(((k:ℂ)+1)*((k+1).factorial:ℂ))*eval y (div F)=0
 rw [V,map_zero,mul_zero]
/-- Full measured dual on any actual physical polynomial. The
longitudinal correction must be included in the representative,
but annihilates every transverse harmonic test with its original
Gaussian (not just an abstract contraction rule) metric. -/
theorem projected_pair(k:ℕ)(y z:Six)(F:VPoly)(H:∀i,(F i).IsHomogeneous (k+2))(T:radial F=0)(L:∀i,lap (F i)=0)(V:div F=0):
 pairing (projected k (bar y) (bar z)) F=(((k:ℂ)+3)*((k+1).factorial:ℂ))*dotEval z y F:=by
 unfold pairing projected
 simp_rw [AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,scale_left,sum_add_distrib,←mul_sum]
 change pairing (raw k (bar y) (bar z)) F+conj (correction k (bar y) (bar z))*pairing (grad k (bar y)) F=_
 rw [raw_pair k y z F H T,gradient_pair k y F H L V,mul_zero,add_zero]
lemma raw_hom(k:ℕ)(y z:Six)(i:Axis):(raw k y z i).IsHomogeneous (k+2):=by
 unfold raw
 apply IsHomogeneous.sub
 · simpa using ((lin_hom y).pow (k+2) |>.C_mul (z i))
 · have E: (lin z*lin y^(k+1)).IsHomogeneous (k+2):=by
      have h:=(lin_hom z).mul ((lin_hom y).pow (k+1));convert h using 1 <;>omega
   exact E.C_mul _
lemma grad_hom(k:ℕ)(y:Six)(i:Axis):(grad k y i).IsHomogeneous (k+2):=by
 unfold grad
 rw [show ((k+1:ℕ):P)=C ((k:ℂ)+1) by simp]
 apply IsHomogeneous.C_mul
 apply IsHomogeneous.sub
 · have E:= (radiusSq_hom.mul ((lin_hom y).pow k |>.C_mul (y i)))
   rw [mul_assoc];convert E using 1 <;>omega
 · have E:=(isHomogeneous_X ℂ i).mul ((lin_hom y).pow (k+1));convert E using 1 <;>omega
theorem projected_hom(k:ℕ)(y z:Six)(i:Axis):(projected k y z i).IsHomogeneous (k+2):=
 (raw_hom k y z i).add ((grad_hom k y i).C_mul _)
lemma radial_eval(k:ℕ)(v y z:Six)(i:Axis):
 eval v (projected k y z i)=z i*scalar y v^(k+2)-y i*scalar z v*scalar y v^(k+1)+
 correction k y z*((k:ℂ)+1)*(scalar v v*y i*scalar y v^k-v i*scalar y v^(k+1)):=by
 unfold projected raw grad
 simp only [map_add,map_sub,map_mul,map_pow,map_natCast,eval_C,eval_X,read_lin,eval_radius,Nat.cast_add,Nat.cast_one,map_one]
 ring
lemma eval_hook(k:ℕ)(u v w z:Six)(hv:scalar v v=0):
 dotEval u v (projected k w z)=scalar w v^(k+1)*
 (scalar u z*scalar w v-scalar u w*scalar z v-((k:ℂ)+1)*correction k w z*scalar u v):=by
 unfold dotEval
 simp_rw [radial_eval,hv,zero_mul,zero_sub]
 have E(i:Axis):u i*(z i*scalar w v^(k+2)-w i*scalar z v*scalar w v^(k+1)+
 correction k w z*((k:ℂ)+1)*(-(v i*scalar w v^(k+1))))=
 scalar w v^(k+1)*(u i*z i*scalar w v-u i*w i*scalar z v-((k:ℂ)+1)*correction k w z*(u i*v i)):=by
   rw [pow_succ _ (k+1)];ring
 simp only [E,←mul_sum,sum_sub_distrib,←sum_mul,←mul_sum]
 rfl
/-- Two arbitrary external pairs with null scalar v and w. The
measured Fischer sewing has the extra trace/longitudinal subtraction
(n/(n+4))(u·v)(w·z), absent only for orthogonal null pairs.
An independent conversion from Fischer to round-sphere metric is
still required to use this formula as the full spherical projector. -/
theorem all_fischer(k:ℕ)(u v w z:Six)(hv:scalar v v=0)(hw:scalar w w=0):
 pairing (projected k (bar v) (bar u)) (projected k w z)=
 (((k:ℂ)+3)*((k+1).factorial:ℂ))*scalar w v^(k+1)*
 (scalar u z*scalar w v-scalar u w*scalar z v-((k:ℂ)+1)*scalar w z/((k:ℂ)+5)*scalar u v):=by
 rw [projected_pair k v u _ (projected_hom k w z) (tangent k w z) (harmonic k w z hw) (transverse k w z hw),eval_hook k u v w z hv]
 unfold correction;ring
end AdS5CFT4.Protected.MixedExchange.HookProjection
#print axioms AdS5CFT4.Protected.MixedExchange.HookProjection.projected_pair
#print axioms AdS5CFT4.Protected.MixedExchange.HookProjection.all_fischer
