import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
/-! Euclidean free massless scalar with canonical kinetic
normalization on x³=z≥0. Source Herzog--Huang--Jensen
arXiv:1709.07431 Eq.(26); d is the squared *tangential*
separation, not a freely fitted conformal coefficient. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.SUSY.BoundaryFree
def c4:ℝ:=1/(4*π^2)
def rad(d z:ℝ):ℝ:=c4/(d+z^2)
def radD(d z:ℝ):ℝ:= -2*c4*z/(d+z^2)^2
def radDD(d z:ℝ):ℝ:= -2*c4/(d+z^2)^2+8*c4*z^2/(d+z^2)^3
lemma den_pos {d:ℝ}(h:0<d)(z:ℝ):0<d+z^2:=by positivity
theorem actual_rad_derivative(d z:ℝ)(h:d+z^2≠0):HasDerivAt (rad d) (radD d z) z:=by
 have D:HasDerivAt (fun t:ℝ=>d+t^2) (2*z) z:=by
  convert (hasDerivAt_const z d).add (hasDerivAt_pow 2 z) using 1 <;>norm_num
 have H:=(hasDerivAt_const z c4).div D h
 convert H using 1
 · rfl
 · unfold radD;ring
theorem actual_rad_second(d z:ℝ)(h:d+z^2≠0):HasDerivAt (radD d) (radDD d z) z:=by
 have D:HasDerivAt (fun t:ℝ=>d+t^2) (2*z) z:=by
  convert (hasDerivAt_const z d).add (hasDerivAt_pow 2 z) using 1 <;>norm_num
 have H:=((hasDerivAt_id z).const_mul (-2*c4)).div (D.pow 2) (pow_ne_zero _ h)
 convert H using 1
 · rfl
 · unfold radDD
   simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat]
   field_simp [h] <;>ring
def image(s d z w:ℝ):ℝ:=rad d (z-w)+s*rad d (z+w)
def imageZ(s d z w:ℝ):ℝ:=radD d (z-w)+s*radD d (z+w)
theorem actual_image_normal(s:ℝ){d:ℝ}(h:0<d)(z w:ℝ):
 HasDerivAt (fun t=>image s d t w) (imageZ s d z w) z:=by
 have D:HasDerivAt (fun t:ℝ=>t-w) 1 z:=(hasDerivAt_id z).sub_const w
 have E:HasDerivAt (fun t:ℝ=>t+w) 1 z:=(hasDerivAt_id z).add_const w
 have A:HasDerivAt (fun t=>rad d (t-w)) (radD d (z-w)) z:=by
  simpa [Function.comp_def] using (actual_rad_derivative d (z-w) (den_pos h _).ne').comp z D
 have B:HasDerivAt (fun t=>rad d (t+w)) (radD d (z+w)) z:=by
  simpa [Function.comp_def] using (actual_rad_derivative d (z+w) (den_pos h _).ne').comp z E
 exact A.add (B.const_mul s)
theorem actual_image_mixed_normal(s:ℝ){d:ℝ}(h:0<d)(z w:ℝ):
 HasDerivAt (fun t=>imageZ s d z t) (-radDD d (z-w)+s*radDD d (z+w)) w:=by
 have D:HasDerivAt (fun t:ℝ=>z-t) (-1) w:=by
  convert (hasDerivAt_const w z).sub (hasDerivAt_id w) using 1 <;> first | rfl | simp
 have E:HasDerivAt (fun t:ℝ=>z+t) 1 w:=by
  simpa using (hasDerivAt_id w).const_add z
 have A:HasDerivAt (fun t=>radD d (z-t)) (-radDD d (z-w)) w:=by
  simpa [Function.comp_def] using (actual_rad_second d (z-w) (den_pos h _).ne').comp w D
 have B:HasDerivAt (fun t=>radD d (z+t)) (radDD d (z+w)) w:=by
  simpa [Function.comp_def] using (actual_rad_second d (z+w) (den_pos h _).ne').comp w E
 exact A.add (B.const_mul s)
theorem actual_Dirichlet_value(d w:ℝ):image (-1) d 0 w=0:=by simp [image,rad] <;>ring
theorem actual_Neumann_derivative {d:ℝ}(h:0<d)(w:ℝ):
 deriv (fun z=>image 1 d z w) 0=0:=by
 rw [(actual_image_normal 1 h 0 w).deriv]
 simp [imageZ,radD];ring
theorem actual_boundary_N {d:ℝ}(h:0<d):
 image 1 d 0 0=1/(2*π^2*d):=by
 unfold image rad c4;field_simp [h.ne',Real.pi_ne_zero] <;>ring
theorem actual_boundary_D {d:ℝ}(h:0<d):
 deriv (fun w=>deriv (fun z=>image (-1) d z w) 0) 0=1/(π^2*d^2):=by
 have E:(fun w=>deriv (fun z=>image (-1) d z w) 0)=fun w=>imageZ (-1) d 0 w:=by
  funext w;exact (actual_image_normal (-1) h 0 w).deriv
 rw [E,(actual_image_mixed_normal (-1) h 0 0).deriv]
 unfold radDD c4
 field_simp [h.ne',Real.pi_ne_zero] <;>ring
#print axioms actual_rad_derivative
#print axioms actual_rad_second
#print axioms actual_Dirichlet_value
#print axioms actual_Neumann_derivative
#print axioms actual_boundary_N
#print axioms actual_boundary_D
end AdS5CFT4.SUSY.BoundaryFree
