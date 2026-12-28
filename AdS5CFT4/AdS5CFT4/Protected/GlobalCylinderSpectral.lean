import AdS5CFT4.Protected.GlobalCylinderSeries
import AdS5CFT4.Protected.GlobalCylinderAngularNorm
/-! Physical measured boundary KG spectrum equals the actual
separated CFT cylinder two-point profile, at every positive
Euclidean time and every angular direction, in the complete
integer-Δ standard regular scalar sector. This identifies a
selected normalized linear bulk mode sum, not arbitrary nonlinear
bulk reconstruction or interacting quantum completeness. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCylinder
open Real Finset AdS5CFT4.Moduli.GlobalKG
open scoped BigOperators

/-- True unit-α KG matter normalization (canonical scalar kinetic
convention). A separate holographic field-source conversion and
CFT operator normalization are required for a given IIB scalar. -/
def bulkWeight(L:ℝ)(d m:ℕ)(s t:ℝ):ℝ:=
 ∑n∈range (m/2+1),radialResidue L ((d:ℝ)+2) (m-2*n) n*
   angularKernel (m-2*n) t*exp (-omega ((d:ℝ)+2) (m-2*n) n*s)

theorem physical_each_mode {L:ℝ}(hL:0<L)(d l n:ℕ)(t:ℝ):
 radialResidue L ((d:ℝ)+2) l n*angularKernel l t=
  ((d:ℝ)+1)/(2*π^2*L^3)*cftCoeff d n l*gegenOne l t:=by
 rw [physical_angularKernel]
 calc _=((l:ℝ)+1)*radialResidue L ((d:ℝ)+2) l n*gegenOne l t/(2*π^2):=by ring
      _=_:=by rw [radial_CFT_match hL];ring

theorem energy_group_match {L:ℝ}(hL:0<L)(d m:ℕ)(s t:ℝ):
 bulkWeight L d m s t=(((d:ℝ)+1)/(2*π^2*L^3)*exp (-((d:ℝ)+2)*s))*
  energyLayer d m (exp (-s)) t:=by
 unfold bulkWeight energyLayer
 rw [mul_sum]
 apply sum_congr rfl
 intro n hn
 have Hn:2*n≤m:=by simp only [mem_range] at hn;omega
 rw [physical_each_mode hL]
 have E:-omega ((d:ℝ)+2) (m-2*n) n*s= -((d:ℝ)+2)*s+(m:ℝ)*(-s):=by
   unfold omega
   rw [Nat.cast_sub Hn]
   push_cast
   ring
 rw [E,exp_add,exp_nat_mul]
 ring

theorem measured_cylinder_sum {L s t:ℝ}(hL:0<L)(hs:0<s)(ht:|t|≤1)(d:ℕ):
 HasSum (fun m=>bulkWeight L d m s t)
  (((d:ℝ)+1)/(2*π^2*L^3)* (exp (-((d:ℝ)+2)*s)/(1-2*exp (-s)*t+exp (-s)^2)^(d+2))):=by
 have H:=physical_CFT_series d (exp_pos (-s)) (exp_lt_one_iff.mpr (by linarith : -s<0)) ht
 have J:=H.mul_left (((d:ℝ)+1)/(2*π^2*L^3)*exp (-((d:ℝ)+2)*s))
 convert J using 1
 · funext m;exact energy_group_match hL d m s t
 · ring

/-- The natural cylinder Weyl profile is precisely the flat-space
separated two-point denominator with radial conformal weights. -/
theorem cylinder_weyl_den(s t:ℝ)(d:ℕ):
 exp (-((d:ℝ)+2)*s)/(1-2*exp (-s)*t+exp (-s)^2)^(d+2)=
   1/(2*(cosh s-t))^(d+2):=by
 have E:2*(cosh s-t)=exp s*(1-2*exp (-s)*t+exp (-s)^2):=by
   rw [cosh_eq,exp_neg]
   field_simp [(exp_pos s).ne'];ring
 rw [E,mul_pow,show -((d:ℝ)+2)*s= -(((d+2:ℕ):ℝ)*s) by push_cast;ring,
   exp_neg,exp_nat_mul,one_div,mul_inv_rev,div_eq_mul_inv]
 ring

#print axioms physical_each_mode
#print axioms measured_cylinder_sum
#print axioms cylinder_weyl_den
end AdS5CFT4.Protected.GlobalCylinder
