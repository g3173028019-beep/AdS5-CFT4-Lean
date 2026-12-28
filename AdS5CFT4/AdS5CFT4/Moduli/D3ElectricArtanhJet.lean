import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! Arc hyperbolic tangent near zero with an explicit real logarithm
neighborhood. Used for the fixed-mass electric string limit. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Moduli.ElectricAnnulus
theorem artanh_zero_jet:HasDerivAt Real.artanh (1:ℝ) (0:ℝ):=by
 have N:HasDerivAt (fun x:ℝ=>1+x) 1 0:=(hasDerivAt_id (0:ℝ)).const_add 1
 have D:HasDerivAt (fun x:ℝ=>1-x) (-1) 0:=by
  exact (hasDerivAt_id (0:ℝ)).const_sub 1
 have J:HasDerivAt (fun x:ℝ=>log (1+x)) 1 0:=by
  have L:HasDerivAt log 1 (1+(0:ℝ)):=by convert Real.hasDerivAt_log (by norm_num:1+(0:ℝ)≠0) using 1 <;>norm_num
  apply (L.comp 0 N).congr_deriv
  norm_num
 have K:HasDerivAt (fun x:ℝ=>log (1-x)) (-1) 0:=by
  have L:HasDerivAt log 1 (1-(0:ℝ)):=by convert Real.hasDerivAt_log (by norm_num:1-(0:ℝ)≠0) using 1 <;>norm_num
  apply (L.comp 0 D).congr_deriv
  norm_num
 have A:HasDerivAt (fun x:ℝ=>1/2*(log (1+x)-log (1-x))) 1 0:=by
  convert ((J.fun_sub K).const_mul (1/2:ℝ)) using 1 <;>norm_num
 apply A.congr_of_eventuallyEq
 filter_upwards [Ioo_mem_nhds (by norm_num:(-1:ℝ)<0) (by norm_num:(0:ℝ)<1)] with x hx
 rw [Real.artanh_eq_half_log ⟨hx.1.le,hx.2.le⟩,Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
#print axioms artanh_zero_jet
end AdS5CFT4.Moduli.ElectricAnnulus
