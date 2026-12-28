import AdS5CFT4.Moduli.D3EllipsoidWarpJets
/-! Exact mixed Hessian and its trace for the real Cartesian
confocal D3 log warp. The cancellation Δ log H + |∇log H|²=0
is a consequence of the root derivatives, not of an assumed
harmonic source condition. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Finset
open scoped BigOperators
def HessS (a:R6)(y:D3Transverse)(i j:Fin 6):ℝ:=
    2*δ i j*invP a y i/radD a y-
      sGrad a y i*sGrad a y j*(invP a y i+invP a y j-2*momentE a y/radD a y)
def kFactor (a:R6)(y:D3Transverse)(j:Fin 6):ℝ:=
    momentC a y/2+2*invP a y j^2-6*momentU a y/radD a y-
      2*momentE a y*invP a y j/radD a y+4*momentE a y^2/radD a y^2
def HessG (a:R6)(y:D3Transverse)(i j:Fin 6):ℝ:=
    HessS a y i j*(K a y-invP a y i)+
      sGrad a y i*sGrad a y j*(kFactor a y j+invP a y i^2)
theorem actual_HessG {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(i j:Fin 6):
    HasDerivAt (fun t=>G a (ray y j t) i) (HessG a y i j) 0:=by
  unfold G
  apply ((sGrad_jet an hy i j).mul ((K_jet an hy j).fun_sub (invP_jet an hy i j))).congr_deriv
  simp only [ray_zero,HessG,HessS,kFactor]
  ring
theorem HessG_symm (a:R6)(y:D3Transverse)(i j:Fin 6):
    HessG a y i j=HessG a y j i:=by
  by_cases h:i=j
  · rw [h]
  · have h' :j≠i:=Ne.symm h
    unfold HessG HessS kFactor δ
    simp only [if_neg h,if_neg h',mul_zero,zero_mul,zero_div,zero_sub]
    ring
theorem gradSq {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y):
    (∑i:Fin 6,(sGrad a y i)^2)=4/radD a y:=by
  unfold sGrad
  simp only [div_pow,mul_pow,←sum_div,←mul_sum]
  rw [←radD_sq]
  norm_num
  field_simp [(radD_pos an hy).ne']
theorem gradSqP (a:R6)(y:D3Transverse):
    (∑i:Fin 6,(sGrad a y i)^2*invP a y i)=4*momentE a y/radD a y^2:=by
  unfold sGrad momentE
  rw [mul_sum]
  simp only [sum_div]
  apply sum_congr rfl;intro i _
  ring
theorem gradSqPP (a:R6)(y:D3Transverse):
    (∑i:Fin 6,(sGrad a y i)^2*invP a y i^2)=4*momentU a y/radD a y^2:=by
  unfold sGrad momentU
  rw [mul_sum]
  simp only [sum_div]
  apply sum_congr rfl;intro i _
  ring
theorem HessS_trace {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y):
    (∑i:Fin 6,HessS a y i i)=2*momentB a y/radD a y:=by
  have e(i:Fin 6):HessS a y i i=2*invP a y i/radD a y-
      (2*((sGrad a y i)^2*invP a y i)-
      (2*momentE a y/radD a y)*(sGrad a y i)^2):=by unfold HessS δ;simp;ring
  simp only [e,sum_sub_distrib,←sum_div,←mul_sum,momentB]
  rw [gradSq an hy,gradSqP]
  field_simp [(radD_pos an hy).ne'] <;>ring
theorem HessS_weighted_trace {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y):
    (∑i:Fin 6,HessS a y i i*invP a y i)=
      2*momentC a y/radD a y-8*momentU a y/radD a y^2+
      8*momentE a y^2/radD a y^3:=by
  have e(i:Fin 6):HessS a y i i*invP a y i=2*invP a y i^2/radD a y-
    (2*((sGrad a y i)^2*invP a y i^2)-
    (2*momentE a y/radD a y)*((sGrad a y i)^2*invP a y i)):=by unfold HessS δ;simp;ring
  simp only [e,sum_sub_distrib,←sum_div,←mul_sum,momentC]
  rw [gradSqP,gradSqPP]
  field_simp [(radD_pos an hy).ne'] <;>ring
theorem HessG_k_trace {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y):
    (∑i:Fin 6,(sGrad a y i)^2*(kFactor a y i+invP a y i^2))=
      2*momentC a y/radD a y-12*momentU a y/radD a y^2+
      8*momentE a y^2/radD a y^3:=by
  have e(i:Fin 6):(sGrad a y i)^2*(kFactor a y i+invP a y i^2)=
      (momentC a y/2-6*momentU a y/radD a y+4*momentE a y^2/radD a y^2)*
        (sGrad a y i)^2+3*((sGrad a y i)^2*invP a y i^2)-
        (2*momentE a y/radD a y)*((sGrad a y i)^2*invP a y i):=by unfold kFactor;ring
  simp only [e,sum_sub_distrib,sum_add_distrib,←mul_sum]
  rw [gradSq an hy,gradSqP,gradSqPP]
  field_simp [(radD_pos an hy).ne'] <;>ring
theorem HessG_trace {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y):
    (∑i:Fin 6,HessG a y i i)=
      2*momentB a y*K a y/radD a y-4*momentU a y/radD a y^2:=by
  have e(i:Fin 6):HessG a y i i=
      HessS a y i i*K a y-HessS a y i i*invP a y i+
      (sGrad a y i)^2*(kFactor a y i+invP a y i^2):=by unfold HessG;ring
  simp only [e,sum_add_distrib,sum_sub_distrib,←sum_mul]
  rw [HessS_trace an hy,HessS_weighted_trace an hy,HessG_k_trace an hy]
  ring
theorem logGradientNorm {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y):
    (∑i:Fin 6,(G a y i)^2)=
      4*K a y^2/radD a y-8*momentE a y*K a y/radD a y^2+
      4*momentU a y/radD a y^2:=by
  have e(i:Fin 6):(G a y i)^2=K a y^2*(sGrad a y i)^2-
      2*K a y*((sGrad a y i)^2*invP a y i)+(sGrad a y i)^2*invP a y i^2:=by unfold G;ring
  simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum]
  rw [gradSq an hy,gradSqP,gradSqPP]
  ring
theorem actual_log_harmonic {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y):
    (∑i:Fin 6,HessG a y i i)+(∑i:Fin 6,(G a y i)^2)=0:=by
  rw [HessG_trace an hy,logGradientNorm an hy]
  unfold K
  field_simp [(radD_pos an hy).ne'] <;>ring
#print axioms actual_HessG
#print axioms HessG_symm
#print axioms actual_log_harmonic
end AdS5CFT4.Moduli.Ellipsoid
