import AdS5CFT4.Protected.AnalyticCayley
import AdS5CFT4.Protected.AnalyticSpinTwoOdd
/-! Internal harmonic derivatives of the actual degree-m and degree-n
shifted determinant products in the superpropagator. The complementary
contraction on the raw vector component is a genuine polynomial
operator, not an independent fit to a desired primary coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.Analytic
open MvPolynomial Matrix
abbrev yvec(y:M):Fin 4→ℂ:=![y 0 0,y 0 1,y 1 0,y 1 1]
abbrev ev0:HP→+*ℂ:=MvPolynomial.eval (fun _=>0)
def crossD(f g:HP):HP:=d 0 f*d 3 g+d 3 f*d 0 g-d 1 f*d 2 g-d 2 f*d 1 g
def directional(a b:ℂ)(f g:HP)(i:Fin 4):HP:=C a*d i f*g+C b*f*d i g
def complement(v:Fin 4→HP):HP:=d 3 (v 0)+d 0 (v 3)-d 2 (v 1)-d 1 (v 2)
lemma dcomm(i j:Fin 4)(f:HP):d i (d j f)=d j (d i f):=pderiv_comm i j f
lemma complement_directional(a b:ℂ)(f g:HP):
 complement (directional a b f g)=2*C a*cayley f*g+2*C b*f*cayley g+(C a+C b)*crossD f g:=by
 unfold complement directional cayley crossD d
 simp only [map_add,map_sub,pderiv_mul,pderiv_C,zero_mul,zero_add]
 rw [pderiv_comm 3 0 f,pderiv_comm 2 1 f,pderiv_comm 3 0 g,pderiv_comm 2 1 g]
 ring
lemma eval_entry(y:Fin 4→ℂ)(i:Fin 4):ev0 (entry y i)=y i:=by simp [entry]
lemma eval_hdet(y:M):ev0 (hdet (yvec y))=y.det:=by
 rw [hdet,Matrix.det_fin_two,map_sub,map_mul,map_mul,eval_entry,eval_entry,eval_entry,eval_entry];rfl
def hf(y:M)(m:ℕ):HP:=(C (y.det⁻¹))^m*(hdet (yvec y))^m
lemma normalized_eval(y:M)(hy:y.det≠0)(m:ℕ):ev0 (hf y m)=1:=by
 rw [hf,map_mul,map_pow,map_pow,MvPolynomial.eval_C,eval_hdet,←mul_pow,inv_mul_cancel₀ hy,one_pow]
lemma dconstpow(i:Fin 4)(c:ℂ)(m:ℕ)(f:HP):d i ((C c)^m*f)=(C c)^m*d i f:=by
 unfold d;rw [pderiv_mul,pderiv_pow,pderiv_C,mul_zero,zero_mul,zero_add]
lemma normalized_cayley (y:M)(hy:y.det≠0)(m:ℕ):
 ev0 (cayley (hf y (m+1)))=((m:ℂ)+1)*((m:ℂ)+2)/y.det:=by
 unfold hf cayley
 simp only [dconstpow,←mul_sub_left_distrib]
 change ev0 ((C (y.det⁻¹))^(m+1)*cayley ((hdet (yvec y))^(m+1)))=_
 rw [cayley_power]
 simp only [map_mul,map_pow,MvPolynomial.eval_C,map_add,map_natCast,map_one,map_ofNat,eval_hdet]
 rw [pow_succ]
 have E:y.det⁻¹^m*y.det^m=1:=by rw [←mul_pow,inv_mul_cancel₀ hy,one_pow]
 calc
   _=((m:ℂ)+1)*((m:ℂ)+2)*y.det⁻¹*(y.det⁻¹^m*y.det^m):=by ring
   _=_:=by rw [E,mul_one,div_eq_mul_inv]
lemma normalized_derivative(y:M)(hy:y.det≠0)(m:ℕ)(i:Fin 4):
 ev0 (d i (hf y (m+1)))=((m:ℂ)+1)*ev0 (d i (hdet (yvec y)))/y.det:=by
 unfold hf
 rw [dconstpow,dpow,map_mul,map_pow,MvPolynomial.eval_C,map_mul,map_mul,map_pow,eval_hdet]
 norm_num
 push_cast
 rw [pow_succ]
 field_simp [hy] <;>ring
lemma cofactors(y:M):
 ev0 (d 0 (hdet (yvec y)))=y 1 1 ∧ ev0 (d 3 (hdet (yvec y)))=y 0 0 ∧
 ev0 (d 1 (hdet (yvec y)))= -y 1 0 ∧ ev0 (d 2 (hdet (yvec y)))= -y 0 1:=by
 rw [ddet0,ddet3,ddet1,ddet2,map_neg,map_neg,eval_entry,eval_entry,eval_entry,eval_entry];exact ⟨rfl,rfl,rfl,rfl⟩
theorem inverse_mixed(y z:M)(hy:y.det≠0)(hz:z.det≠0):
 mixedDet y⁻¹ z⁻¹=mixedDet y z/(y.det*z.det):=by
 rw [Matrix.inv_def,Matrix.inv_def,Matrix.adjugate_fin_two,Matrix.adjugate_fin_two]
 simp [mixedDet,Matrix.smul_apply,smul_eq_mul,mul_comm]
 field_simp [hy,hz] <;>ring
lemma normalized_cross(y z:M)(hy:y.det≠0)(hz:z.det≠0)(m n:ℕ):
 ev0 (crossD (hf y (m+1)) (hf z (n+1)))=((m:ℂ)+1)*((n:ℂ)+1)*mixedDet y⁻¹ z⁻¹:=by
 unfold crossD
 simp only [map_add,map_sub,map_mul,normalized_derivative y hy,normalized_derivative z hz]
 obtain ⟨a,b,c,d'⟩:=cofactors y
 obtain ⟨A,B,C',D⟩:=cofactors z
 rw [a,b,c,d',A,B,C',D,inverse_mixed y z hy hz]
 unfold mixedDet
 field_simp [hy,hz] <;>ring
lemma inv_det' (y:M)(hy:y.det≠0):y⁻¹.det=1/y.det:=by rw [Matrix.det_nonsing_inv];simp [one_div]
/-- Actual determinant derivative of the scalar body on each shifted cell. -/
theorem original_C_internal(y z:M)(hy:y.det≠0)(hz:z.det≠0)(m n:ℕ):
 ev0 (cayley (hf y (m+1)*hf z (n+1)))=
 ((m:ℂ)+1)*((m:ℂ)+2)*y⁻¹.det+((n:ℂ)+1)*((n:ℂ)+2)*z⁻¹.det+
 ((m:ℂ)+1)*((n:ℂ)+1)*mixedDet y⁻¹ z⁻¹:=by
 rw [cayley_product];change ev0 (cayley (hf y (m+1))*hf z (n+1)+hf y (m+1)*cayley (hf z (n+1))+crossD (hf y (m+1)) (hf z (n+1)))=_
 simp only [map_add,map_mul,normalized_eval y hy,normalized_eval z hz,one_mul,mul_one,normalized_cayley y hy,normalized_cayley z hz,normalized_cross y z hy hz,inv_det' y hy,inv_det' z hz]
 ring
/-- Actual complementary internal divergence of the weighted raw
vector. Charge m+1 is carried by one leg, n+1 by the other. -/
theorem original_B_internal(y z:M)(hy:y.det≠0)(hz:z.det≠0)(m n:ℕ)(a b:ℂ):
 ev0 (complement (directional a b (hf y (m+1)) (hf z (n+1))))=
 2*a*((m:ℂ)+1)*((m:ℂ)+2)*y⁻¹.det+2*b*((n:ℂ)+1)*((n:ℂ)+2)*z⁻¹.det+
 (a+b)*((m:ℂ)+1)*((n:ℂ)+1)*mixedDet y⁻¹ z⁻¹:=by
 rw [complement_directional]
 simp only [map_add,map_mul,map_ofNat,MvPolynomial.eval_C,normalized_eval y hy,normalized_eval z hz,one_mul,mul_one,normalized_cayley y hy,normalized_cayley z hz,normalized_cross y z hy hz,inv_det' y hy,inv_det' z hz]
 ring
end AdS5CFT4.Protected.Analytic
#print axioms AdS5CFT4.Protected.Analytic.original_C_internal
#print axioms AdS5CFT4.Protected.Analytic.original_B_internal
