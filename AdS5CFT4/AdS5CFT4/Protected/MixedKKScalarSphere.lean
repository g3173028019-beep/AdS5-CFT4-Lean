import AdS5CFT4.Protected.RoundFiveRaisedPair
/-! The original compact spherical integral of the complete (2,p,p)
scalar cubic source against every homogeneous harmonic test. The
traceless representative is derived from one real Laplacian, not
imposed via an abstract harmonic inverse metric. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange
open KK.Polarization RoundFive MvPolynomial Finset
open RoundFive.GeneralMoment AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate
open MeasureTheory
def cubicPoly(p:ℕ)(u v:Six):P:=lin (bar u)^2*lin (bar v)^p
lemma poly_hom(p:ℕ)(u v:Six):(cubicPoly p u v).IsHomogeneous (p+2):=by
 unfold cubicPoly
 convert ((lin_hom (bar u)).pow 2).mul ((lin_hom (bar v)).pow p) using 1 <;>omega
lemma bar_null{u:Six}(h:scalar u u=0):scalar (bar u) (bar u)=0:=by rw [barScalar,h,map_zero]
lemma cross_two(n:ℕ)(u v:Six):
 (∑i:Axis,pderiv i (lin u^2)*pderiv i (lin v^(n+1)))=
 C (2*((n:ℂ)+1)*scalar u v)*(lin u*lin v^n):=by
 have E(i:Axis):pderiv i (lin u^2)*pderiv i (lin v^(n+1))=
 C (2*((n:ℂ)+1)*(u i*v i))*(lin u*lin v^n):=by
   simp only [pderiv_pow,dlin,Nat.add_one_sub_one,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,map_mul,map_add,map_ofNat,map_one]
   rw [show (n:P)=C (n:ℂ) by simp];ring
 simp only [E]
 rw [←sum_mul,←map_sum,←mul_sum]
 rfl
lemma cubic_lap(n:ℕ)(u v:Six)(hu:scalar u u=0)(hv:scalar v v=0):
 lap (cubicPoly (n+1) u v)=C (4*((n:ℂ)+1)*conj (scalar u v))*lin (bar u)*lin (bar v)^n:=by
 unfold cubicPoly
 rw [lap_mul,linpow_lap _ _ (bar_null hu),linpow_lap _ _ (bar_null hv),zero_mul,mul_zero,zero_add,cross_two,barScalar]
 simp [map_mul,map_add,map_ofNat];ring
def cubicSource(p:ℕ)(u v:Six)(F:P):ℂ:=
 ∫s:S,harmonic u s^2*harmonic v s^p*eval (real6 s) F ∂angular
lemma cubic_read(p:ℕ)(u v:Six)(s:S):
 conj (eval (real6 s) (cubicPoly p u v))=harmonic u s^2*harmonic v s^p:=by
 unfold cubicPoly harmonic
 simp only [map_mul,map_pow,read_lin]
 have CC (w:Six):conj (scalar (bar w) (real6 s))=scalar w (real6 s):=by
   simp [scalar,bar,map_sum,map_mul,real6_conj]
 rw [CC,CC]
lemma slot_hom(n:ℕ)(u v:Six):(slot n u v).IsHomogeneous (n+2):=by
 unfold slot mark
 apply IsHomogeneous.sub
 · convert (lin_hom u).mul ((lin_hom v).pow (n+1)) using 1 <;>omega
 · exact (show (radiusSq*lin v^n).IsHomogeneous (n+2) by convert radiusSq_hom.mul ((lin_hom v).pow n) using 1 <;>omega).C_mul _
lemma mark_pair(n:ℕ)(u v:Six)(F:P)(L:lap F=0):
 Gaussian.inner (mark n (bar u) (bar v)) F= Gaussian.inner (slot n (bar u) (bar v)) F:=by
 rw [slot,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,scale_left,lap_adj,L]
 simp [Gaussian.inner]
lemma scalar_lap_pair(n:ℕ)(u v:Six)(F:P)(hu:scalar u u=0)(hv:scalar v v=0)(L:lap F=0):
 Gaussian.inner (lap (cubicPoly (n+2) u v)) F=
 (4*((n:ℂ)+2)*scalar u v)*Gaussian.inner (slot n (bar u) (bar v)) F:=by
 rw [show n+2=(n+1)+1 by omega,cubic_lap (n+1) u v hu hv,mul_assoc,scale_left]
 rw [show lin (bar u)*lin (bar v)^(n+1)=mark n (bar u) (bar v) from rfl,mark_pair _ _ _ _ L]
 simp only [map_mul,map_add,map_natCast,Nat.cast_add,Nat.cast_one,map_one,Complex.conj_conj]
 rw [show conj (4:ℂ)=4 by rw [←Complex.ofReal_ofNat,Complex.conj_ofReal]]
 ring
/-- Complete real-sphere source equality on every target harmonic.
The coefficient uses the next spherical moment, with no choice of a
basis or a preferred null target. -/
theorem all_scalar_source(n:ℕ)(u v:Six)(F:P)(hu:scalar u u=0)(hv:scalar v v=0)(HF:F.IsHomogeneous (n+2))(L:lap F=0):
 cubicSource (n+2) u v F=(harmonicScale (n+3):ℂ)/2*(4*((n:ℂ)+2)*scalar u v)*
    Gaussian.inner (slot n (bar u) (bar v)) F:=by
 unfold cubicSource
 simp_rw [←cubic_read]
 rw [raised_mirror (n+2) F _ HF (poly_hom (n+2) u v) L,scalar_lap_pair n u v F hu hv L]
 ring
theorem actual_scalar_sewing(n:ℕ)(u v w z:Six)(hu:scalar u u=0)(hv:scalar v v=0)(hz:scalar z z=0):
 cubicSource (n+2) u v (slot n w z)=
 (harmonicScale (n+3):ℂ)/2*(4*((n:ℂ)+2)*scalar u v)*((n+2).factorial:ℂ)*exchangeTensor n u v w z:=by
 rw [all_scalar_source n u v _ hu hv (slot_hom n w z) (slot_harmonic n _ _ hz),physical_sewing n u v w z hv hz]
 ring
end AdS5CFT4.Protected.MixedExchange
#print axioms AdS5CFT4.Protected.MixedExchange.all_scalar_source
#print axioms AdS5CFT4.Protected.MixedExchange.actual_scalar_sewing
