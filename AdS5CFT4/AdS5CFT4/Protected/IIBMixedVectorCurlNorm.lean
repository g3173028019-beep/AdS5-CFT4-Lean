import AdS5CFT4.Protected.IIBMixedVectorAmbient
/-! The independent actual ambient differential of the Killing
covector and the norm of its tangent pullback, with physical
radius-L factors kept explicitly. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne
open InternalTwo Finset Complex Real MeasureTheory
open scoped BigOperators
def axisR(a i:Axis):ℝ:=if i=a then 1 else 0
def axisC(a:Axis):Pol:=fun i=>axisR a i
lemma axisC_read(a:Axis)(x:Chart6):linC (axisC a) x=(x a:ℂ):=by
 rw [linC_read,sum_eq_single a]
 · simp [axisC,axisR]
 · intro i hi h;simp [axisC,axisR,h]
 · simp
def ambientCurl(x:Chart6)(i j:Axis):ℂ:=pd6 (fun y=>Kambient y j) x i-pd6 (fun y=>Kambient y i) x j
lemma K_derivative(x:Chart6)(i j:Axis):pd6 (fun y=>Kambient y j) x i=
 (axisR 1 i*axisR 2 j-axisR 2 i*axisR 1 j:ℝ):=by
 have E:(fun y=>Kambient y j)=linC (fun k=>axisC 1 k*(axisR 2 j:ℂ)-axisC 2 k*(axisR 1 j:ℂ)):=by
   funext y
   rw [linC_read]
   fin_cases j <;>norm_num [Kambient,axisC,axisR,Fin.sum_univ_succ]
 rw [E];unfold pd6
 rw [ContinuousLinearMap.fderiv,linC_basis]
 unfold axisC
 push_cast
 ring
theorem ambient_curl_read(x:Chart6)(i j:Axis):ambientCurl x i j=
 2*(axisR 1 i*axisR 2 j-axisR 2 i*axisR 1 j:ℝ):=by
 unfold ambientCurl
 rw [K_derivative,K_derivative]
 push_cast;ring
def tangentAxis(x:Chart6)(a i:Axis):ℝ:=axisR a i-x a*x i
/-- The exact tangent projection Gram, from the round unit equation. -/
lemma tangent_axis_gram(x:Chart6)(a b:Axis)(hx:q6 x=1):
 (∑i:Axis,tangentAxis x a i*tangentAxis x b i)=axisR a b-x a*x b:=by
 unfold tangentAxis
 calc
  _=∑i:Axis,(axisR a i*axisR b i-x b*(axisR a i*x i)-x a*(axisR b i*x i)+x a*x b*x i^2):=by
   apply sum_congr rfl;intro i hi;ring
  _=(∑i:Axis,axisR a i*axisR b i)-x b*(∑i:Axis,axisR a i*x i)-x a*(∑i:Axis,axisR b i*x i)+x a*x b*(∑i:Axis,x i^2):=by
   simp_rw [sum_add_distrib,sum_sub_distrib,←mul_sum]
  _=_:=by
   have A:(∑i:Axis,axisR a i*axisR b i)=axisR a b:=by
     rw [sum_eq_single a]
     · by_cases H:a=b
       · simp [axisR,H]
       · simp [axisR,H,Ne.symm H]
     · intro i hi h;simp [axisR,h]
     · simp
   have W(a:Axis):(∑i:Axis,axisR a i*x i)=x a:=by
     rw [sum_eq_single a]
     · simp [axisR]
     · intro i hi h;simp [axisR,h]
     · simp
   rw [A,W,W,show (∑i:Axis,x i^2)=1 from hx]
   ring
/-- Increasing-slot squared norm of an actual simple real two-form:
the fully alternating array contains each slot twice. -/
lemma wedge_norm(u v:Axis→ℝ):
 (∑i:Axis,∑j:Axis,(u i*v j-v i*u j)^2)/2=
 (∑i:Axis,u i^2)*(∑i:Axis,v i^2)-(∑i:Axis,u i*v i)^2:=by
 have E(i j:Axis):(u i*v j-v i*u j)^2=
   u i^2*v j^2+v i^2*u j^2-2*(u i*v i)*(u j*v j):=by ring
 simp_rw [E,sum_sub_distrib,sum_add_distrib,←mul_sum]
 rw [←sum_mul,←sum_mul]
 have H:(∑i:Axis,2*(u i*v i)*(∑j:Axis,u j*v j))=
   2*(∑i:Axis,u i*v i)*(∑j:Axis,u j*v j):=by
   calc _=2*(∑i:Axis,(u i*v i)*(∑j:Axis,u j*v j)):=by
          rw [mul_sum];apply sum_congr rfl;intro i hi;ring
        _=_:=by rw [←sum_mul];ring
 rw [H]
 ring
def tangentFCoeff(x:Chart6)(i j:Axis):ℝ:=
 2*(tangentAxis x 1 i*tangentAxis x 2 j-tangentAxis x 2 i*tangentAxis x 1 j)
def Fpoint(x:Chart6):ℝ:=(∑i:Axis,∑j:Axis,(tangentFCoeff x i j)^2)/2
theorem projected_curl_norm(x:Chart6)(hx:q6 x=1):Fpoint x=4*(1-x 1^2-x 2^2):=by
 unfold Fpoint tangentFCoeff
 simp_rw [mul_pow,←mul_sum]
 have H:=wedge_norm (tangentAxis x 1) (tangentAxis x 2)
 have A(i:Axis): (tangentAxis x 1 i)^2=tangentAxis x 1 i*tangentAxis x 1 i:=by ring
 have B(i:Axis): (tangentAxis x 2 i)^2=tangentAxis x 2 i*tangentAxis x 2 i:=by ring
 simp_rw [A,B] at H
 rw [tangent_axis_gram x 1 1 hx,tangent_axis_gram x 2 2 hx,tangent_axis_gram x 1 2 hx] at H
 norm_num [axisR] at H
 linear_combination 4*H
def Fmeasure:ℝ:=∫s:RoundFive.S,Fpoint (sphereCart s) ∂RoundFive.angular
theorem F_measured:Fmeasure=8*π^3/3:=by
 unfold Fmeasure
 have E(s:RoundFive.S):Fpoint (sphereCart s)=4-4*Kunit s:=by
   rw [projected_curl_norm _ (sphere_unit_norm s),K_unit_read,ambient_polar];ring
 simp_rw [E]
 have I1:Integrable (fun _:RoundFive.S=>(4:ℝ)) RoundFive.angular:=integrable_const _
 have I2:Integrable (fun s:RoundFive.S=>4*Kunit s) RoundFive.angular:=by
   simp_rw [K_unit_read]
   have H(s:RoundFive.S):normSq (RoundFive.harmonic polar s)=4*normSq (selectedGlobal 1 s):=by
     unfold selectedGlobal;rw [pow_one,map_div₀,show normSq (2:ℂ)=4 by norm_num];ring
   simp_rw [H]
   exact ((selected_integrable 1).const_mul _).const_mul _
 rw [integral_sub I1 I2,integral_const_mul]
 change _-4*Kmeasure=_
 rw [K_measured,integral_const]
 have H:=scalar_measure 0
 norm_num at H
 -- scalar_measure 0 integrates 1 over the original round sphere
 rw [H];simp only [smul_eq_mul]
 ring
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.ambient_curl_read
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.projected_curl_norm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.F_measured
