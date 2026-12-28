import AdS5CFT4.Moduli.TenS5ChiralTauQuadraticAngular
import AdS5CFT4.Moduli.TenS5ChiralTauInverseRead
import AdS5CFT4.Moduli.TenS5ChiralTauQuadraticEquation
noncomputable section
namespace AdS5CFT4.Moduli.ChiralTauPhysicalBinding
open Complex Finset AdS5CFT4.Moduli.ChiralTauQuadraticAngular
open AdS5CFT4.Moduli.ChiralTauInverseRead AdS5CFT4.Protected.KK.InternalTwo
open scoped BigOperators
def Psi(p q:ℂ)(k i j:Axis):ℂ:=p*omega a b c k i j+q*omega a bp cp k i j
/-- Original ordered antisymmetric ij slots in the real symmetric
 coset offdiagonal block: Ψ=√2(X₁+iX₀), radius one.
 The retained tangent condition *₆Ψ=iΨ is the preceding same
 chirality result, splitting into *₆X₀=X₁, *₆X₁=−X₀.
 BHS (1506.01385) Eqs 5.24,5.26 and symmetric exponential
 M⁻¹=exp(−X) are the nonlinear uplift inputs. -/
def Rphys(p q:ℂ):Matrix (Axis×Axis) (Axis×Fin 2) ℝ:=fun ij ka=>
 if ka.2=0 then (Psi p q ka.1 ij.1 ij.2).im/Real.sqrt 2 else (Psi p q ka.1 ij.1 ij.2).re/Real.sqrt 2
lemma actual_r0(p q:ℂ)(x:Chart6)(i j:Axis):
 Real.sqrt 2*radial (Rphys p q) x 0 (i,j)=∑k:Axis,(Psi p q k i j).im*x k:=by
 unfold radial
 rw [mul_sum];apply sum_congr rfl;intro k _
 simp [Rphys]
 field_simp [(Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne'] <;>ring
lemma actual_r1(p q:ℂ)(x:Chart6)(i j:Axis):
 Real.sqrt 2*radial (Rphys p q) x 1 (i,j)=∑k:Axis,(Psi p q k i j).re*x k:=by
 unfold radial
 rw [mul_sum];apply sum_congr rfl;intro k _
 simp only [Rphys,show (1:Fin 2)≠0 by decide,if_false]
 field_simp [(Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne'] <;>ring
def combined(p q:ℂ)(x:Chart6)(i j:Axis):ℂ:=p*W x i j+q*V x i j
lemma actual_C_read(p q:ℂ)(x:Chart6)(i j:Axis):
 complexC (Rphys p q) x (i,j)=combined p q x i j:=by
 unfold complexC
 rw [show -Real.sqrt 2*radial (Rphys p q) x 0 (i,j)=-(Real.sqrt 2*radial (Rphys p q) x 0 (i,j)) by ring,actual_r0,actual_r1]
 unfold combined W V radialTwo
 rw [linC_read,linC_read,mul_sum,mul_sum,←sum_add_distrib]
 push_cast
 simp only [mul_neg,sub_neg_eq_add]
 rw [mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro k _
 have E:((Psi p q k i j).re:ℂ)+I*((Psi p q k i j).im:ℂ)=Psi p q k i j:=by
  apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im]
 calc
  _=(((Psi p q k i j).re:ℂ)+I*((Psi p q k i j).im:ℂ))*(x k:ℂ):=by ring
  _=_:=by rw [E];unfold Psi;ring
lemma actual_combined_pair(p q:ℂ)(x:Chart6):
 pair2 (combined p q x) (combined p q x)=2*p*q*K x:=by
 have S:=actual_self x
 have C:=actual_cross x
 have E(i j:Axis):combined p q x i j*combined p q x i j=
    p^2*(W x i j*W x i j)+q^2*(V x i j*V x i j)+(2*p*q)*(W x i j*V x i j):=by unfold combined;ring
 unfold pair2 at C ⊢
 have U:((∑i:Axis,∑j:Axis,W x i j*W x i j)/2)=0:=S.1
 have Z:((∑i:Axis,∑j:Axis,V x i j*V x i j)/2)=0:=S.2
 simp_rw [E,sum_add_distrib,←mul_sum]
 linear_combination p^2*U+q^2*Z+(2*p*q)*C
/-- Physical complex potential contraction in the original
 BHS off-diagonal real array, not an assumed abstract norm. -/
lemma actual_pair_read(p q:ℂ)(x:Chart6):complexPair (Rphys p q) x=2*p*q*K x:=by
 unfold complexPair
 rw [Fintype.sum_prod_type]
 simp_rw [actual_C_read,pow_two]
 exact actual_combined_pair p q x
/-- Radius-one quadratic component in the *upper inverse* SL2
 block. This is precisely the independently checked sourced EOM
 solution in ChiralTauQuadraticEquation.waveLift at L=1, using
 ∆S K=−12K and both five-dimensional masses m²=−3. -/
theorem physical_E6_read(p q:ℂ)(x:Chart6):read (invQuad (Rphys p q) x)= -I*K x*p*q/2:=by
 rw [actual_e6_tau_read,actual_pair_read];ring
#print axioms actual_r0
#print axioms actual_r1
#print axioms actual_C_read
#print axioms actual_pair_read
#print axioms physical_E6_read
end AdS5CFT4.Moduli.ChiralTauPhysicalBinding
