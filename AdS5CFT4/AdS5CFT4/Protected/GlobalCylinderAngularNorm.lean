import AdS5CFT4.Protected.GlobalCylinderAngularWord
import AdS5CFT4.Protected.GlobalCylinderAngularMetric
import AdS5CFT4.Moduli.D3GlobalProfile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual selected zonal angular inner product in the physical
round polar chart. The preceding induced metric gives the sin²θ
measure; the S² angular area 4π and the round Riemannian integration
chart (covering apart from null poles) are the standard geometric
inputs, not a fitted scalar normalizing constant. The integral itself
is exactly checked on the actual trigonometric eigenfunctions. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCylinder
open Real MeasureTheory
open scoped Interval

lemma int_cos_zero(k:ℤ)(hk:k≠0):
 (∫θ in (0:ℝ)..π,cos ((k:ℝ)*θ))=0:=by
 rw [intervalIntegral.integral_comp_mul_left cos (by exact_mod_cast hk : (k:ℝ)≠0),integral_cos]
 simp [sin_int_mul_pi]

lemma sin_pair(l k:ℕ):
 (∫θ in (0:ℝ)..π,sin ((l+1:ℝ)*θ)*sin ((k+1:ℝ)*θ))=
  if l=k then π/2 else 0:=by
 by_cases h:l=k
 · subst k
   rw [if_pos rfl]
   have N:(l+1:ℝ)≠0:=by positivity
   have Q:(∫θ in (0:ℝ)..π,sin ((l+1:ℝ)*θ)^2)=π/2:=by
     rw [intervalIntegral.integral_comp_mul_left (fun x=>sin x^2) N,integral_sin_sq]
     have S:sin ((l+1:ℝ)*π)=0:=by exact_mod_cast sin_nat_mul_pi (l+1)
     simp [S,smul_eq_mul]
     field_simp [N] <;>ring
   simpa only [pow_two] using Q
 · rw [if_neg h]
   have Hm:(l:ℤ)-(k:ℤ)≠0:=by exact sub_ne_zero.mpr (by exact_mod_cast h)
   have Hp:(l:ℤ)+(k:ℤ)+2≠0:=by omega
   have C:=int_cos_zero ((l:ℤ)-(k:ℤ)) Hm
   have D:=int_cos_zero ((l:ℤ)+(k:ℤ)+2) Hp
   have E:(∫θ in (0:ℝ)..π,sin ((l+1:ℝ)*θ)*sin ((k+1:ℝ)*θ))=
     (1/2:ℝ)*(∫θ in (0:ℝ)..π,cos ((((l:ℤ)-(k:ℤ):ℤ):ℝ)*θ)-cos ((((l:ℤ)+(k:ℤ)+2:ℤ):ℝ)*θ)):=by
     rw [←intervalIntegral.integral_const_mul]
     apply intervalIntegral.integral_congr
     intro θ _
     push_cast
     rw [show ((l:ℝ)-(k:ℝ))*θ=(l+1)*θ-(k+1)*θ by ring,
       show ((l:ℝ)+(k:ℝ)+2)*θ=(l+1)*θ+(k+1)*θ by ring,cos_sub,cos_add]
     ring
   rw [E]
   rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
     (by apply Continuous.intervalIntegrable;fun_prop),C,D,sub_self,mul_zero]

/-- Full polar chart measure along a zonal angular function. Choosing
unit S² tangent normalization in the previous induced metric fixes
this expression to 4π sin²θ dθ. -/
def chartGram(l k:ℕ):ℝ:=4*π*(∫θ in (0:ℝ)..π,
 (gegenOne l (cos θ))*(gegenOne k (cos θ))*sin θ^2)

theorem actual_angular_norm(l k:ℕ):
 chartGram l k=if l=k then AdS5CFT4.Moduli.Global.area3.real Set.univ else 0:=by
 unfold chartGram
 have E:(∫θ in (0:ℝ)..π,gegenOne l (cos θ)*gegenOne k (cos θ)*sin θ^2)=
  ∫θ in (0:ℝ)..π,sin ((l+1:ℝ)*θ)*sin ((k+1:ℝ)*θ):=by
   apply intervalIntegral.integral_congr
   intro θ _
   dsimp
   rw [show gegenOne l (cos θ)*gegenOne k (cos θ)*sin θ^2=
    (gegenOne l (cos θ)*sin θ)*(gegenOne k (cos θ)*sin θ) by ring,sine_identity,sine_identity]
 rw [E,sin_pair,AdS5CFT4.Moduli.Global.unit3_area]
 split_ifs <;>ring

/-- Pole value of unit-norm zonal mode times its field at the other
point, in the same angular-volume convention as the genuine KG norm. -/
def angularKernel(l:ℕ)(t:ℝ):ℝ:=
 gegenOne l (1:ℝ)*gegenOne l t/chartGram l l

theorem physical_angularKernel(l:ℕ)(t:ℝ):
 angularKernel l t=((l:ℝ)+1)*gegenOne l t/(2*π^2):=by
 rw [angularKernel,actual_angular_norm,if_pos rfl,AdS5CFT4.Moduli.Global.unit3_area,gegenOne_diagonal]

#print axioms sin_pair
#print axioms actual_angular_norm
#print axioms physical_angularKernel
end AdS5CFT4.Protected.GlobalCylinder
