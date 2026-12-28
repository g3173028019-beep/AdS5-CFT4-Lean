import AdS5CFT4.Protected.AnalyticSpinTwoNorm
import AdS5CFT4.Protected.AnalyticVectorComparison
/-! Literal linkage of the polynomial derivatives and null x derivatives
of the projected spin-two field back to the original shifted
superpropagator body. The determinant polynomials are evaluated on
arbitrary shifts of all four harmonic entries. -/
noncomputable section
namespace AdS5CFT4.Protected.Analytic
open MvPolynomial Matrix AdS5CFT4.SUSY
def evalY(q:M):HP→+*ℂ:=MvPolynomial.eval (yvec q)
@[simp] lemma evalYC(q:M)(c:ℂ):evalY q (C c)=c:=by simp [evalY]
lemma entry_shift(y q:M)(i:Fin 4):evalY q (entry (yvec y) i)=yvec q i+yvec y i:=by simp [evalY,entry]
lemma det_shift_eval(y q:M):evalY q (hdet (yvec y))=(y+q).det:=by
 rw [hdet,Matrix.det_fin_two,map_sub,map_mul,map_mul,entry_shift,entry_shift,entry_shift,entry_shift]
 simp [yvec,Matrix.add_apply];ring
theorem hf_shift(y q:M)(m:ℕ):evalY q (hf y m)=((y+q).det/y.det)^m:=by
 rw [hf,map_mul,map_pow,map_pow,show evalY q (C (y.det⁻¹))=y.det⁻¹ by simp [evalY],det_shift_eval,←mul_pow,div_eq_mul_inv,mul_comm]
lemma hrate_shift(y q:M)(hy:y.det≠0)(hq:(y+q).det≠0)(m:ℕ):
 evalY q (d 0 (hf y (m+1)))=((m:ℂ)+1)*((y+q)⁻¹ 0 0)*((y+q).det/y.det)^(m+1):=by
 rw [hf,dconstpow,dpow,ddet0,map_mul,map_mul,map_mul,map_pow,map_pow,show evalY q (C (y.det⁻¹))=y.det⁻¹ by simp [evalY],det_shift_eval,entry_shift,inv00]
 norm_num [yvec,Matrix.add_apply]
 rw [pow_succ ((y+q).det/y.det),pow_succ y.det,div_pow,div_eq_mul_inv]
 push_cast
 field_simp [hy,hq] <;>ring
lemma Xrate(n:ℕ)(a t:ℂ):a/(1+a*t)*Xpart n a t=a*Xpart (n+1) a t:=by
 unfold Xpart;rw [pow_succ,div_eq_mul_inv];ring
lemma Xrate2(n:ℕ)(a t:ℂ):(a/(1+a*t))^2*Xpart n a t=a^2*Xpart (n+2) a t:=by
 unfold Xpart;rw [pow_add,div_eq_mul_inv,mul_pow];ring
theorem bodyB_link(m n:ℕ)(a b t:ℂ)(y z:M)(hy:y.det≠0)(hz:z.det≠0):
 (Xpart (m+1) a t*Xpart (n+1) b t)*ev0
 (complement (directional (a/(1+a*t)) (b/(1+b*t)) (hf y (m+1)) (hf z (n+1))))=
 intB (m+1) (n+1) a b y⁻¹.det z⁻¹.det (mixedDet y⁻¹ z⁻¹) t:=by
 rw [original_B_internal y z hy hz]
 unfold intB L1 L2
 push_cast
 have E:=Xrate (m+1) a t
 have F:=Xrate (n+1) b t
 calc
  _=(a/(1+a*t)*Xpart (m+1) a t)*Xpart (n+1) b t*
      (2*((m:ℂ)+1)*((m:ℂ)+2)*y⁻¹.det+((m:ℂ)+1)*((n:ℂ)+1)*mixedDet y⁻¹ z⁻¹)+
     (b/(1+b*t)*Xpart (n+1) b t)*Xpart (m+1) a t*
      (2*((n:ℂ)+1)*((n:ℂ)+2)*z⁻¹.det+((m:ℂ)+1)*((n:ℂ)+1)*mixedDet y⁻¹ z⁻¹):=by ring
  _=_:=by rw [E,F];ring
theorem bodyC_link(m n:ℕ)(a b t:ℂ)(y z:M)(hy:y.det≠0)(hz:z.det≠0):
 (Xpart (m+1) a t*Xpart (n+1) b t)*ev0 (cayley (hf y (m+1)*hf z (n+1)))=
 intC (m+1) (n+1) a b y⁻¹.det z⁻¹.det (mixedDet y⁻¹ z⁻¹) t:=by
 rw [original_C_internal y z hy hz]
 unfold intC intU
 push_cast;ring
lemma raw_link(m n:ℕ)(a b:ℂ)(y z:M):
 topRead ((quadratic 1 a y⁻¹)^m*(quadratic 1 b z⁻¹)^n)=topCoeff m n a b y⁻¹.det z⁻¹.det (mixedDet y⁻¹ z⁻¹) • (1:G):=raw_top m n a b _ _
lemma raw_vv_scalar(k:ℕ)(a t:ℂ)(y q:M)(hy:y.det≠0)(hq:(y+q).det≠0):
 evalY q (vvBody k a y t)=
 Xpart (k+2) a t*((y+q).det/y.det)^(k+2)*
 (((k:ℂ)+2)*((k:ℂ)+3)*(a/(1+a*t))^2*(y+q)⁻¹.det):=by
 simp only [vvBody,map_mul,evalYC,hf_shift,inv_det' _ hq]
 let D:ℂ:=y.det
 let E:ℂ:=(y+q).det
 let A:ℂ:=a/(1+a*t)
 change (((k:ℂ)+2)*((k:ℂ)+3)*a^2/D*Xpart (k+4) a t)*(E/D)^(k+1)=
 Xpart (k+2) a t*(E/D)^(k+2)*(((k:ℂ)+2)*((k:ℂ)+3)*A^2*(1/E))
 rw [pow_succ (E/D) (k+1)]
 have H:A^2*Xpart (k+2) a t=a^2*Xpart (k+4) a t:=Xrate2 (k+2) a t
 calc
  _=((k:ℂ)+2)*((k:ℂ)+3)/D*(A^2*Xpart (k+2) a t)*(E/D)^(k+1):=by rw [H];ring
  _=_:=by field_simp [show D≠0 from hy,show E≠0 from hq] <;>ring
/-- Actual mixed raw vector contractions retained under arbitrary
even harmonic shifts, with no large-rank approximation. -/
theorem raw_vv_body(k:ℕ)(a t:ℂ)(y q:M)(hy:y.det≠0)(hq:(y+q).det≠0):
 evalY q (vvBody k a y t) • (1:G)=
 (Xpart (k+2) a t*((y+q).det/y.det)^(k+2)) •
 vvRead ((quadratic 1 (a/(1+a*t)) (y+q)⁻¹)^(k+2)):=by
 rw [raw_vector_pair,smul_smul,raw_vv_scalar k a t y q hy hq]
 simp only [Nat.cast_add,Nat.cast_ofNat,show (k:ℂ)+2+1=(k:ℂ)+3 by ring]
lemma opposite_top(k:ℕ)(a t:ℂ)(y:M):topBody k a y t= -vvBody k a y t:=by
 unfold topBody vvBody
 have E: -((k:ℂ)+2)*((k:ℂ)+3)*a^2/y.det*Xpart (k+4) a t= -(((k:ℂ)+2)*((k:ℂ)+3)*a^2/y.det*Xpart (k+4) a t):=by ring
 rw [E,map_neg,neg_mul]
end AdS5CFT4.Protected.Analytic
#print axioms AdS5CFT4.Protected.Analytic.bodyB_link
#print axioms AdS5CFT4.Protected.Analytic.hf_shift
#print axioms AdS5CFT4.Protected.Analytic.raw_vv_body
