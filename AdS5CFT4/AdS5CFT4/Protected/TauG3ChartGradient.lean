import AdS5CFT4.Protected.TauG3IntegratedModes
import AdS5CFT4.Protected.TauG3ProductSum
/-! Exact local stereographic gradient in the original IIB chart.
Its inverse-metric bilinear is the same independently integrated
global projected ambient tangent pairing. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauCubic
open Complex Finset
open scoped Classical ComplexConjugate
def q(y:Chart):ℂ:=numerator y/denominator y
def unitGrad(y:Chart)(i:Idx):ℂ:=pol i/2-zc i y*q y

lemma selected_q(k:ℕ)(y:Chart):selectedY k y=q y^k:=by
 unfold selectedY term invPower q
 rw [div_eq_mul_inv,mul_pow]

lemma actual_grad(n:ℕ)(y:Chart)(i:Idx):
 denominator y/2*partDeriv (selectedY (n+1)) y i=
 (((n:ℂ)+1)*q y^n)*unitGrad y i:=by
 change denominator y/2*partDeriv (term (n+1) (n+1)) y i=_
 rw [actual_term_derivative]
 simp only [Nat.add_one_sub_one,Nat.cast_succ]
 unfold term invPower unitGrad q
 rw [div_pow]
 simp only [pow_succ]
 field_simp [den_ne y]
 rw [one_div,inv_pow]
 field_simp [pow_ne_zero n (den_ne y)] <;> ring

lemma unitGrad_bilinear(y:Chart):
 (∑i:Idx,(unitGrad y i)^2)= -(q y)^2:=by
 have A:∑i:Idx,(pol i)^2=0:=by norm_num [pol,Fin.sum_univ_succ,Complex.I_sq]
 have B:∑i:Idx,zc i y*pol i=numerator y:=by unfold numerator;norm_num [pol,Fin.sum_univ_succ];ring
 have C:∑i:Idx,zc i y^2=denominator y-1:=by unfold denominator;ring
 have D:numerator y=denominator y*q y:=by
  unfold q;field_simp [den_ne y]
 have E(i:Idx):(unitGrad y i)^2=(pol i)^2/4-zc i y*pol i*q y+(zc i y)^2*(q y)^2:=by unfold unitGrad;ring
 simp_rw [E,sum_add_distrib,sum_sub_distrib,←sum_mul,←sum_div,A,B,C,D]
 ring

theorem actual_chart_same(n:ℕ)(y:Chart):
 (∑i:Idx,(denominator y/2*partDeriv (selectedY (n+1)) y i)^2)=
 ∑i:InternalTwo.Axis,(tangentGradient (n+1) (stereoPoint y) i)^2:=by
 simp_rw [actual_grad,mul_pow,←mul_sum,unitGrad_bilinear]
 rw [tangent_bilinear,selected_global_read,selected_q,pow_succ]
 ring

lemma unitGrad_norm(y:Chart):
 (∑i:Idx,normSq (unitGrad y i))=1/2-normSq (q y):=by
 let R:=q y
 have E(i:Idx):normSq (unitGrad y i)=normSq (pol i/2)+(y i)^2*normSq R-
    2*y i*((pol i/2)*conj R).re:=by
   change normSq (pol i/2-(y i:ℂ)*R)=_
   rw [normSq_sub,normSq_mul,normSq_ofReal,map_mul,Complex.conj_ofReal]
   simp [Complex.mul_re];ring
 have N:(∑i:Idx,normSq (pol i/2))=(1/2:ℝ):=by
  norm_num [pol,Fin.sum_univ_succ,normSq_div,Complex.normSq_I]
 have H:(∑i:Idx,(y i:ℂ)*(pol i/2))=numerator y/2:=by
  unfold numerator zc
  norm_num [pol,Fin.sum_univ_succ];ring
 have W:(∑i:Idx,y i*((pol i/2)*conj R).re)=
   (1+∑i:Idx,y i^2)*normSq R/2:=by
   calc _= (∑i:Idx,((y i:ℂ)*(pol i/2)*conj R).re):=by
            apply sum_congr rfl;intro i _;simp [Complex.mul_re];ring
        _=((∑i:Idx,(y i:ℂ)*(pol i/2))*conj R).re:=by rw [←Complex.re_sum,←sum_mul]
        _=_:=by
          rw [H,show numerator y=denominator y*R by unfold R q;field_simp [den_ne y],den_real]
          have K:R*conj R=(normSq R:ℂ):=by rw [mul_comm,←normSq_eq_conj_mul_self]
          rw [show ((↑(1+∑i:Idx,y i^2):ℂ)*R/2*conj R)=
                    (↑(1+∑i:Idx,y i^2):ℂ)/2*(R*conj R) by ring,K]
          simp [mul_re,←Complex.ofReal_pow];ring
 simp_rw [E,sum_sub_distrib,sum_add_distrib,←sum_mul,N]
 have A:(∑i:Idx,2*y i*((pol i/2)*conj R).re)=2*((1+∑i:Idx,y i^2)*normSq R/2):=by
  simp_rw [mul_assoc,←mul_sum,W]
 rw [A]
 ring

theorem actual_chart_opp(n:ℕ)(y:Chart):
 (∑i:Idx,normSq (denominator y/2*partDeriv (selectedY (n+1)) y i))=
 ∑i:InternalTwo.Axis,normSq (tangentGradient (n+1) (stereoPoint y) i):=by
 simp_rw [actual_grad,normSq_mul,←mul_sum,unitGrad_norm]
 rw [tangent_norm_read,selected_global_read,selected_global_read,selected_q,selected_q,pow_succ (q y) n,normSq_mul,show ((n:ℂ)+1)=(((n:ℝ)+1:ℝ):ℂ) by push_cast;rfl,normSq_ofReal]
 ring

#print axioms actual_chart_opp
#print axioms actual_grad
#print axioms actual_chart_same
end AdS5CFT4.Protected.KK.ThreeForm.TauCubic
