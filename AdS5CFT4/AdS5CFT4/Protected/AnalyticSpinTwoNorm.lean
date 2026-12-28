import AdS5CFT4.Protected.AnalyticSpinTwoPrimary
import AdS5CFT4.Protected.AnalyticSpinTwoTwoPoint
/-! Actual two-point coefficient derivatives and norm projection of
the null analytic top component. The projected field is the one
orthogonal to the bottom and vector descendants. We use the
separated analytic-superfield ansatz; this is not a construction of
all the interacting superconformal states. -/
noncomputable section
namespace AdS5CFT4.Protected.Analytic
open Matrix MvPolynomial
lemma cayley_hf(y:M)(m:ℕ):cayley (hf y (m+1))=
 (m+1:HP)*(m+2:HP)*C (y.det⁻¹)*hf y m:=by
 unfold hf cayley
 simp only [dconstpow,←mul_sub_left_distrib]
 change C (y.det⁻¹)^(m+1)*cayley ((hdet (yvec y))^(m+1))=_
 rw [cayley_power,pow_succ];ring
lemma cayley_d0(f:HP):cayley (d 0 f)=d 0 (cayley f):=by
 unfold cayley d
 rw [map_sub,pderiv_comm 3 0 f,pderiv_comm 2 0 f,pderiv_comm 1 0 (pderiv 2 f)]
lemma eval_cayley_d0(y:M)(hy:y.det≠0)(m:ℕ):
 ev0 (cayley (d 0 (hf y (m+2))))=((m:ℂ)+2)*((m:ℂ)+3)*((m:ℂ)+1)*ev0 (d 0 (hdet (yvec y)))/y.det^2:=by
 rw [cayley_d0,show m+2=m+1+1 by omega,cayley_hf]
 unfold d
 simp only [pderiv_mul,pderiv_C,pderiv_one,show pderiv (0:Fin 4) (2:HP)=0 from (pderiv 0).map_natCast 2,Derivation.map_natCast,map_add,zero_mul,mul_zero,zero_add,add_zero,d_eq]
 simp only [map_mul,map_add,map_natCast,map_ofNat,map_one,MvPolynomial.eval_C,normalized_derivative y hy]
 push_cast
 field_simp [hy] <;>ring
-- At the second endpoint take the (0,0) raw vector; the complementary
-- (1,1) field at the first endpoint is the only nonzero raw VV pair.
def vvBody(k:ℕ)(a:ℂ)(y:M)(t:ℂ):HP:=C (((k:ℂ)+2)*((k:ℂ)+3)*a^2/y.det*Xpart (k+4) a t)*hf y (k+1)
def ovBody(k:ℕ)(a:ℂ)(y:M)(t:ℂ):HP:=C (a*Xpart (k+3) a t)*d 0 (hf y (k+2))
def topBody(k:ℕ)(a:ℂ)(y:M)(t:ℂ):HP:=C (-((k:ℂ)+2)*((k:ℂ)+3)*a^2/y.det*Xpart (k+4) a t)*hf y (k+1)
lemma ev_d0_scalar(c:ℂ)(f:HP):ev0 (d 0 (C c*f))=c*ev0 (d 0 f):=by unfold d;rw [pderiv_C_mul,map_mul,MvPolynomial.eval_C]
lemma ev_cayley_scalar(c:ℂ)(f:HP):ev0 (cayley (C c*f))=c*ev0 (cayley f):=by
 unfold cayley d
 rw [pderiv_C_mul,pderiv_C_mul,pderiv_C_mul,pderiv_C_mul,←mul_sub_left_distrib,map_mul,MvPolynomial.eval_C]
lemma vv_B(k:ℕ)(a:ℂ)(y:M)(hy:y.det≠0):
 deriv (fun t=>ev0 (d 0 (vvBody k a y t))) 0=
 -((k:ℂ)+2)*((k:ℂ)+3)*((k:ℂ)+1)*((k:ℂ)+4)*a^3*ev0 (d 0 (hdet (yvec y)))/y.det^2:=by
 have E(t:ℂ):ev0 (d 0 (vvBody k a y t))=
  (((k:ℂ)+2)*((k:ℂ)+3)*a^2/y.det)*Xpart (k+4) a t*ev0 (d 0 (hf y (k+1))):=by rw [vvBody,ev_d0_scalar]
 simp_rw [E]
 have D:=(((Xderiv (k+4) a (t:=0) (by simp)).const_mul (((k:ℂ)+2)*((k:ℂ)+3)*a^2/y.det)).mul_const (ev0 (d 0 (hf y (k+1))))).deriv
 rw [D,Xzero,normalized_derivative y hy]
 push_cast;ring
lemma ov_C(k:ℕ)(a:ℂ)(y:M)(hy:y.det≠0):
 deriv (deriv (fun t=>ev0 (cayley (ovBody k a y t)))) 0=
 ((k:ℂ)+2)*((k:ℂ)+3)^2*((k:ℂ)+1)*((k:ℂ)+4)*a^3*ev0 (d 0 (hdet (yvec y)))/y.det^2:=by
 have E(t:ℂ):ev0 (cayley (ovBody k a y t))=
   (a*ev0 (cayley (d 0 (hf y (k+2)))))*Xpart (k+3) a t:=by rw [ovBody,ev_cayley_scalar];ring
 simp_rw [E]
 have F(c:ℂ)(n:ℕ):deriv (fun t=>c*Xpart n a t)=fun t=>c*deriv (Xpart n a) t:=funext fun t=>deriv_const_mul_field _
 rw [F,deriv_const_mul_field,Xsecond,eval_cayley_d0 y hy]
 push_cast;ring
lemma top_C(k:ℕ)(a:ℂ)(y:M)(hy:y.det≠0):
 deriv (deriv (fun t=>ev0 (cayley (topBody k a y t)))) 0=
 -((k:ℂ)+2)^2*((k:ℂ)+3)*((k:ℂ)+1)*((k:ℂ)+4)*((k:ℂ)+5)*a^4/y.det^2:=by
 have E(t:ℂ):ev0 (cayley (topBody k a y t))=
   (-((k:ℂ)+2)*((k:ℂ)+3)*a^2/y.det*ev0 (cayley (hf y (k+1))))*Xpart (k+4) a t:=by rw [topBody,ev_cayley_scalar];ring
 simp_rw [E]
 have F(c:ℂ)(n:ℕ):deriv (fun t=>c*Xpart n a t)=fun t=>c*deriv (Xpart n a) t:=funext fun t=>deriv_const_mul_field _
 rw [F,deriv_const_mul_field,Xsecond,normalized_cayley y hy]
 push_cast;ring
/-- Together with the direct absence of six odd variables in a raw
cross contraction, the vector overlap fixes the second projection
coefficient. This is an actual derivative cancellation. -/
theorem vector_primary_orthogonal(k:ℕ)(a:ℂ)(y:M)(hy:y.det≠0):
 -(deriv (fun t=>ev0 (d 0 (vvBody k a y t))) 0)/((k:ℂ)+4)-
 (deriv (deriv (fun t=>ev0 (cayley (ovBody k a y t)))) 0)/(((k:ℂ)+3)*((k:ℂ)+4))=0:=by
 rw [vv_B k a y hy,ov_C k a y hy]
 have H:((k:ℂ)+3)≠0:=by exact_mod_cast (show k+3≠0 by omega)
 have J:((k:ℂ)+4)≠0:=by exact_mod_cast (show k+4≠0 by omega)
 field_simp [H,J,hy] <;>ring
def projectedTopNorm(k:ℕ)(a:ℂ)(y:M):ℂ:=
 -(deriv (deriv (fun t=>ev0 (cayley (topBody k a y t)))) 0)/(((k:ℂ)+3)*((k:ℂ)+4))
/-- By the orthogonality of the selected component to scalar and
vector descendants, only its overlap with the raw top remains;
the latter has the above explicitly differentiated two-point body. -/
theorem top_norm(k:ℕ)(a:ℂ)(y:M)(hy:y.det≠0):
 projectedTopNorm k a y=((k:ℂ)+2)^2*((k:ℂ)+1)*((k:ℂ)+5)*a^4/y.det^2:=by
 rw [projectedTopNorm,top_C k a y hy]
 have H:((k:ℂ)+3)≠0:=by exact_mod_cast (show k+3≠0 by omega)
 have J:((k:ℂ)+4)≠0:=by exact_mod_cast (show k+4≠0 by omega)
 field_simp [H,J,hy] <;>ring
end AdS5CFT4.Protected.Analytic
#print axioms AdS5CFT4.Protected.Analytic.vector_primary_orthogonal
#print axioms AdS5CFT4.Protected.Analytic.top_norm
