import AdS5CFT4.Protected.KonishiActualLoopBridge
import AdS5CFT4.Protected.KonishiProtectedThreePoint

/-! Selected weak-coupling nonprotected OPE log. The actual finite-N
tree coefficient is computed independently by the original centered
six-flavor Gaussian. The original finite-matrix one-loop interaction
gives γ_K=3gYM²N/(4π²). Conformal separated scalar three-point and
leading scalar OPE powers are the physical kinematic input. The
one-loop finite structure-constant correction is explicitly allowed
and not computed here. -/
noncomputable section
namespace AdS5CFT4.Protected.KonishiVertex
open Real Filter
open scoped Classical

def gammaSlope(N:ℕ):ℝ:=firstGamma 1 N
lemma gammaSlope_read(N:ℕ):gammaSlope N=3*(N:ℝ)/(4*π^2):=by unfold gammaSlope firstGamma;ring

def baseShape(p:ℕ)(a b c:ℝ):ℝ:=(a^(2*p-2)*b^2*c^2)⁻¹
def distanceLog(a b c:ℝ):ℝ:=log a-log b-log c

/-- At a,b,c>0, this actual rpow profile is the scalar conformal
three-point denominator at external dimensions p,p and exchanged
dimension 2+g*gammaSlope(N). -/
def deform3(N p:ℕ)(a b c g:ℝ):ℝ:=
 a^(-(2*(p:ℝ)-2-g*gammaSlope N))*b^(-(2+g*gammaSlope N))*c^(-(2+g*gammaSlope N))

lemma deform3_exponential(N p:ℕ)(hp:1≤p){a b c:ℝ}(ha:0<a)(hb:0<b)(hc:0<c)(g:ℝ):
 deform3 N p a b c g=baseShape p a b c*exp (g*gammaSlope N*distanceLog a b c):=by
 unfold deform3 baseShape distanceLog
 have I:((2*p-2:ℕ):ℝ)=2*(p:ℝ)-2:=by rw [Nat.cast_sub (by omega : 2≤2*p)];push_cast;ring
 rw [←Real.rpow_natCast a (2*p-2),←Real.rpow_natCast b 2,←Real.rpow_natCast c 2,I]
 simp only [Nat.cast_ofNat]
 simp_rw [Real.rpow_def_of_pos ha,Real.rpow_def_of_pos hb,Real.rpow_def_of_pos hc,←Real.exp_add,←Real.exp_neg]
 rw [←Real.exp_add]
 congr 1
 ring

theorem real_threepoint_log(N p:ℕ)(hp:1≤p){a b c:ℝ}(ha:0<a)(hb:0<b)(hc:0<c):
 HasDerivAt (deform3 N p a b c) (baseShape p a b c*gammaSlope N*distanceLog a b c) 0:=by
 have E:HasDerivAt (fun g:ℝ=>exp (g*gammaSlope N*distanceLog a b c)) (gammaSlope N*distanceLog a b c) 0:=by
  have H:=(((hasDerivAt_id (0:ℝ)).mul_const (gammaSlope N)).mul_const (distanceLog a b c)).exp
  simpa using H
 have H:=E.const_mul (baseShape p a b c)
 convert H using 1
 · funext g;exact deform3_exponential N p hp ha hb hc g
 · ring

theorem actual_mixed_structural_log(N p:ℕ)(hp:1≤p){a b c c1:ℝ}(ha:0<a)(hb:0<b)(hc:0<c)
 (C:ℝ→ℝ)(HC:HasDerivAt C c1 0)(H0:C 0=finiteKonishiCurve N p):
 HasDerivAt (fun g:ℝ=>C g*deform3 N p a b c g)
 (c1*baseShape p a b c+finiteKonishiCurve N p*baseShape p a b c*gammaSlope N*distanceLog a b c) 0:=by
 have X:=HC.mul (real_threepoint_log N p hp ha hb hc)
 rw [H0,deform3_exponential N p hp ha hb hc,zero_mul,zero_mul,Real.exp_zero,mul_one] at X
 convert X using 1 <;>ring

/-- The selected spin-zero leading OPE power for this primary in the
same external charge channel, with the actual tree coefficient. -/
def leadingOPE(N p:ℕ)(u g:ℝ):ℝ:=(finiteKonishiCurve N p)^2*u^(1+g*gammaSlope N/2)

theorem selected_leading_log(N p:ℕ){u:ℝ}(hu:0<u):
 HasDerivAt (leadingOPE N p u)
 (((finiteKonishiCurve N p)^2)*u*gammaSlope N/2*log u) 0:=by
 have A:HasDerivAt (fun g:ℝ=>log u*(1+g*gammaSlope N/2)) (log u*gammaSlope N/2) 0:=by
  convert (((((hasDerivAt_id (0:ℝ)).mul_const (gammaSlope N)).div_const 2).const_add 1).const_mul (log u)) using 1
  · funext g;simp
  · ring
 have B:=A.exp.const_mul ((finiteKonishiCurve N p)^2)
 simp only [zero_mul,zero_div,add_zero,mul_one,Real.exp_log hu] at B
 convert B using 1
 · funext g;unfold leadingOPE;rw [Real.rpow_def_of_pos hu]
 · ring

lemma actual_log_coefficient(hN:2≤N)(p:ℕ):
 (finiteKonishiCurve N p)^2*gammaSlope N/2=(p:ℝ)^2*N/(8*π^2*((N:ℝ)^2-1)):=by
 have hn:(2:ℝ)≤N:=by exact_mod_cast hN
 unfold finiteKonishiCurve
 rw [div_pow,Real.sq_sqrt (by nlinarith),gammaSlope_read]
 field_simp [show (N:ℝ)^2-1≠0 by nlinarith,Real.pi_ne_zero]
 ring

#print axioms actual_mixed_structural_log
#print axioms selected_leading_log
#print axioms actual_log_coefficient
end AdS5CFT4.Protected.KonishiVertex
