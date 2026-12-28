import AdS5CFT4.Protected.IIBInternalReflection
import AdS5CFT4.Protected.RoundFiveCartesian
/-! True selected angular complex two-form norm. The radial
contraction is tangent and its ambient Hermitian wedge norm equals
the induced unit-sphere norm on that tangent subspace. The actual
round measure then reduces to the already measured scalar null
polarization integral, not an assumed spherical harmonic norm.
For radius L, the integrated covariant 2-form norm scales by L:
volume L^5 times the two inverse metrics L^(-4). -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTwo
open Finset Real Complex MeasureTheory
open scoped BigOperators ComplexConjugate
def radialHol(x:Chart6)(i j:Axis):ℂ:=radialTwo (holRow 0) (holRow 1) (holRow 2) x i j
lemma radial_cam(x:Chart6)(i j:Axis):radialHol x i j=omegaCam ![x,basis6 i,basis6 j]:=by
 unfold radialHol radialTwo
 rw [omega_line_first,linC_read]
 apply sum_congr rfl;intro l _
 unfold holOmega;ring
def pointNorm(x:Chart6):ℝ:=(∑i:Axis,∑j:Axis,normSq (radialHol x i j))/2
set_option maxHeartbeats 900000 in
lemma norm_rows(x:Chart6):
 pointNorm x=4*(normSq (Zx x)+normSq (Ax x)+normSq (Bx x)):=by
 unfold pointNorm
 simp_rw [radial_cam,omegaCam_read]
 unfold Zx Ax Bx
 simp only [linC_basis]
 norm_num [Fin.sum_univ_succ,holRow,Complex.I_sq,Complex.normSq_mul] <;>ring
lemma rowZ_read(x:Chart6):Zx x=(x 0:ℂ)+Complex.I*(x 1:ℂ):=by
 unfold Zx;rw [linC_read];norm_num [Fin.sum_univ_succ,holRow]
lemma rowA_read(x:Chart6):Ax x=(x 2:ℂ)+Complex.I*(x 3:ℂ):=by
 unfold Ax;rw [linC_read];norm_num [Fin.sum_univ_succ,holRow]
lemma rowB_read(x:Chart6):Bx x=(x 4:ℂ)+Complex.I*(x 5:ℂ):=by
 unfold Bx;rw [linC_read];norm_num [Fin.sum_univ_succ,holRow]
theorem unit_form_norm(x:Chart6):pointNorm x=4*q6 x:=by
 rw [norm_rows,rowZ_read,rowA_read,rowB_read]
 unfold q6
 simp [normSq_apply,Fin.sum_univ_succ] <;>ring
def modeNorm(n:ℕ)(x:Chart6):ℝ:=
 (∑i:Axis,∑j:Axis,normSq (omegaMode (holRow 0) (holRow 1) (holRow 2) n x i j))/2
theorem measured_mode_norm(n:ℕ)(x:Chart6):modeNorm n x=normSq (Zx x)^n*(4*q6 x):=by
 unfold modeNorm omegaMode z
 simp_rw [normSq_mul,map_pow normSq,←Finset.mul_sum]
 change normSq (Zx x)^n*(∑i:Axis,∑j:Axis,normSq (radialHol x i j))/2=_
 have H:=unit_form_norm x
 unfold pointNorm at H
 linear_combination normSq (Zx x)^n*H
def sphereCart(s:RoundFive.S):Chart6:=fun i=>(RoundFive.real6 s i).re
lemma sphere_unit_norm(s:RoundFive.S):q6 (sphereCart s)=1:=by
 have H:=PiLp.norm_sq_eq_of_L2 (fun _:Fin 3=>ℂ) s.val
 rw [mem_sphere_zero_iff_norm.mp s.property,one_pow] at H
 simp [Complex.sq_norm,normSq_apply,Fin.sum_univ_succ] at H
 unfold q6 sphereCart RoundFive.real6
 simp [Fin.sum_univ_succ]
 linarith
lemma sphere_Z(s:RoundFive.S):Zx (sphereCart s)=s.val 0:=by
 rw [rowZ_read]
 unfold sphereCart RoundFive.real6
 apply Complex.ext <;>simp
def sourceNorm(n:ℕ):ℝ:=∫s:RoundFive.S,modeNorm n (sphereCart s) ∂RoundFive.angular
lemma scalar_norm_integral(n:ℕ):
 (∫s:RoundFive.S,normSq (s.val 0)^n ∂RoundFive.angular)=2*π^3/((n:ℝ)+1)/(n+2):=by
 let u:RoundFive.Six:=![1,Complex.I,0,0,0,0]
 let v:RoundFive.Six:=![1,-Complex.I,0,0,0,0]
 have HU:RoundFive.scalar u u=0:=by norm_num [u,RoundFive.scalar,Fin.sum_univ_succ,Complex.I_sq]
 have HV:RoundFive.scalar v v=0:=by norm_num [v,RoundFive.scalar,Fin.sum_univ_succ,Complex.I_sq]
 have P:RoundFive.scalar u v=2:=by norm_num [u,v,RoundFive.scalar,Fin.sum_univ_succ,Complex.I_sq]
 have U(s:RoundFive.S):RoundFive.harmonic u s=s.val 0:=by
   unfold RoundFive.harmonic RoundFive.scalar RoundFive.real6 u;apply Complex.ext <;>simp [Fin.sum_univ_succ]
 have V(s:RoundFive.S):RoundFive.harmonic v s=conj (s.val 0):=by
   unfold RoundFive.harmonic RoundFive.scalar RoundFive.real6 v;apply Complex.ext <;>simp [Fin.sum_univ_succ]
 have E:=RoundFive.two_null u v HU HV n
 have C (z:ℂ): z*conj z=(normSq z:ℂ):=by rw [mul_comm,←normSq_eq_conj_mul_self]
 simp_rw [U,V,P,←mul_pow,C] at E
 simp_rw [←Complex.ofReal_pow] at E
 rw [integral_complex_ofReal] at E
 have H:(∫s:RoundFive.S,normSq (s.val 0)^n ∂RoundFive.angular)=RoundFive.sphereTwo n*2^n:=by exact_mod_cast E
 rw [H,RoundFive.sphereTwo]
 field_simp [show (2:ℝ)^n≠0 by positivity,show 0<(n:ℝ)+1 by positivity,show 0<(n:ℝ)+2 by positivity] <;>ring
theorem angular_measured_norm(n:ℕ):sourceNorm n=8*π^3/((n:ℝ)+1)/(n+2):=by
 unfold sourceNorm
 simp_rw [measured_mode_norm,sphere_unit_norm,sphere_Z,mul_one]
 rw [integral_mul_const,scalar_norm_integral];ring
end AdS5CFT4.Protected.KK.InternalTwo
#print axioms AdS5CFT4.Protected.KK.InternalTwo.unit_form_norm
#print axioms AdS5CFT4.Protected.KK.InternalTwo.angular_measured_norm
