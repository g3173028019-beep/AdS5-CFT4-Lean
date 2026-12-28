import AdS5CFT4.SUSY.BoundaryFreeScalar
import AdS5CFT4.Moduli.D3GlobalProfile
/-! Actual separated four-dimensional Euclidean Laplace kernel:
the measured one-coordinate curves are those of the original
ambient norm squared, not arbitrary independent radial functions.
The flux through the actual unit S³ fixes c4=1/(4π²).
The delta distribution and full Gaussian measure are physical
input; this proof verifies equation off source and unit flux. -/
noncomputable section
open Real Filter BigOperators Matrix MeasureTheory
open scoped Topology
namespace AdS5CFT4.SUSY.BoundaryFree
def norm4(q:Fin 4→ℝ):ℝ:=∑i:Fin 4,(q i)^2
def green(q:Fin 4→ℝ):ℝ:=c4/norm4 q
theorem actual_coordinate_norm(q:Fin 4→ℝ)(i:Fin 4)(t:ℝ):
 norm4 (Function.update q i t)=norm4 q-(q i)^2+t^2:=by
 unfold norm4
 have H:∀j:Fin 4,((Function.update q i t) j)^2=q j^2+(if j=i then t^2-q i^2 else 0):=by
  intro j;by_cases h:j=i
  · subst j;simp <;>ring
  · simp [Function.update,h]
 simp only [H,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
 ring
lemma coordinate_green(q:Fin 4→ℝ)(i:Fin 4):
 (fun t=>green (Function.update q i t))=rad (norm4 q-q i^2):=by
 funext t;rw [green,actual_coordinate_norm,rad]
theorem true_green_first(q:Fin 4→ℝ)(h:norm4 q≠0)(i:Fin 4):
 HasDerivAt (fun t=>green (Function.update q i t)) (-2*c4*q i/(norm4 q)^2) (q i):=by
 rw [coordinate_green]
 have H: norm4 q-q i^2+(q i)^2=norm4 q:=by ring
 have D:=actual_rad_derivative (norm4 q-q i^2) (q i) (by rwa [H])
 simpa only [radD,H] using D
theorem true_green_second(q:Fin 4→ℝ)(h:norm4 q≠0)(i:Fin 4):
 deriv (deriv (fun t=>green (Function.update q i t))) (q i)=
 -2*c4/(norm4 q)^2+8*c4*q i^2/(norm4 q)^3:=by
 rw [coordinate_green]
 let d:=norm4 q-q i^2
 have H:d+(q i)^2=norm4 q:=by unfold d;ring
 have C:ContinuousAt (fun t:ℝ=>d+t^2) (q i):=by fun_prop
 have E:deriv (rad d)=ᶠ[𝓝 (q i)]radD d:=by
  filter_upwards [C.eventually_ne (by rwa [H])] with t ht
  exact (actual_rad_derivative d t ht).deriv
 rw [E.deriv_eq,(actual_rad_second d (q i) (by rwa [H])).deriv]
 unfold radDD;rw [H]
theorem actual_harmonic(q:Fin 4→ℝ)(h:norm4 q≠0):
 (∑i:Fin 4,deriv (deriv (fun t=>green (Function.update q i t))) (q i))=0:=by
 simp_rw [true_green_second q h,Finset.sum_add_distrib]
 simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
 have E:(∑i:Fin 4,8*c4*q i^2/(norm4 q)^3)=8*c4/(norm4 q)^3*(∑i:Fin 4,q i^2):=by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring
 rw [E,←norm4]
 field_simp [h] <;>ring
theorem actual_radial_source {r:ℝ}(hr:0<r):
 (∫_:AdS5CFT4.Moduli.Global.S3,-r^3*deriv (fun t:ℝ=>c4/t^2) r ∂AdS5CFT4.Moduli.Global.area3)=1:=by
 have D:HasDerivAt (fun t:ℝ=>c4/t^2) (-2*c4/r^3) r:=by
  convert (hasDerivAt_const r c4).div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr.ne') using 1 <;> first | rfl | (field_simp [hr.ne'] <;>ring)
 rw [D.deriv,integral_const]
 have Z:=AdS5CFT4.Moduli.Global.unit3_area
 -- Actual quaternion sphere measure, not an assigned radius volume.
 rw [Z,smul_eq_mul]
 unfold c4
 field_simp [hr.ne',Real.pi_ne_zero] <;>ring
#print axioms actual_coordinate_norm
#print axioms true_green_first
#print axioms true_green_second
#print axioms actual_harmonic
#print axioms actual_radial_source
end AdS5CFT4.SUSY.BoundaryFree
