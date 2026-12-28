import AdS5CFT4.SUSY.ConformalCone
import AdS5CFT4.SUSY.CalorimeterSmearing

/-! # Independent weak calorimeter cut through three physical massless particles
Belitsky et al., 1309.1424, (3.2), (3.15), (C.3–4). The Minkowski scalar
emission current is transverse and its physical squared norm is computed.
The second channel uses the published Yukawa fermion multiplicity. The
unordered sums over gluon vs fermion species and the ordered detector pair
must not be confused. All kinematics below are four-dimensional. -/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.Calorimeter.Cut
open Conformal
def invmass(p q:Vec):= -2*Conformal.dot p q
def current(p q r:Vec):=(1/invmass p r) • ((2:ℝ) • p+r)+(-(1/invmass q r)) • ((2:ℝ) • q+r)
def emitting(A B C:ℝ):=4*A/(B*C)
def yukawa(A:ℝ):=8/A
theorem transverse (p q r:Vec)(r0:Conformal.dot r r=0)(b:invmass p r≠0)(c:invmass q r≠0):
    Conformal.dot (current p q r) r=0:=by
  unfold current invmass at *;simp only [dot_add_left,dot_smul_left,r0,add_zero]
  field_simp [(mul_ne_zero_iff.mp b).2,(mul_ne_zero_iff.mp c).2] <;>ring

theorem polarizations (p q r:Vec)(p0:Conformal.dot p p=0)(q0:Conformal.dot q q=0)(r0:Conformal.dot r r=0)
    (b:invmass p r≠0)(c:invmass q r≠0):
    Conformal.dot (current p q r) (current p q r)=emitting (invmass p q) (invmass p r) (invmass q r):=by
  unfold current emitting invmass at *
  simp only [dot_add_left,dot_add_right,dot_smul_left,dot_smul_right,p0,q0,r0,
    dot_symm r p,dot_symm r q,dot_symm q p,add_zero,zero_add,mul_zero]
  field_simp [(mul_ne_zero_iff.mp b).2,(mul_ne_zero_iff.mp c).2] <;>ring

/-- Squared O to ssg plus sλλ, averaged over permutations of the final momenta.
The two identical scalar/fermion states have already been included in the
normalizations of (3.2). This is 4 Q⁴/(3 s₁₂ s₁₃ s₂₃) after σ₀g² is removed. -/
def average(A B C:ℝ):=(emitting A B C+yukawa A+emitting B C A+yukawa B+emitting C A B+yukawa C)/3
theorem species_sum {A B C:ℝ}(ha:A≠0)(hb:B≠0)(hc:C≠0):
    average A B C=4*(A+B+C)^2/(3*A*B*C):=by unfold average emitting yukawa;field_simp;ring

def constraint(z x y:ℝ):=1-x-y+x*y*z
def jac(z x:ℝ):=1-z*x
def root(z x:ℝ):=(1-x)/jac z x
theorem jac_pos {z x:ℝ}(hx:0≤x)(x1:x≤1)(z1:z<1):0<jac z x:=by
  unfold jac;by_cases hz:0≤z
  · exact sub_pos.mpr ((mul_le_mul_of_nonneg_left x1 hz).trans_lt (by simpa using z1))
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) hx]
theorem shell {z x:ℝ}(hz:0<z)(z1:z<1)(hx:0<x)(x1:x<1):
    0<root z x ∧ root z x<1 ∧ x+root z x>1 ∧
    (∀y:ℝ,constraint z x y=0 ↔ y=root z x) ∧
    HasDerivAt (constraint z x) (-jac z x) (root z x):=by
  have d:=jac_pos hx.le x1.le z1
  have hR:jac z x*root z x=1-x:=by unfold root;field_simp
  have hr:0<root z x:=div_pos (sub_pos.mpr x1) d
  have e(y:ℝ):constraint z x y=jac z x*(root z x-y):=by rw [mul_sub,hR];unfold jac constraint;ring
  refine ⟨hr,(div_lt_one d).mpr (by unfold jac;nlinarith only [mul_pos hx (sub_pos.mpr z1)]),?_,?_,?_⟩
  · have S:constraint z x (root z x)=0:=by rw [e,sub_self,mul_zero]
    unfold constraint at S;nlinarith only [S,mul_pos (mul_pos hx hr) hz]
  · intro y;rw [e,mul_eq_zero,or_iff_right d.ne',sub_eq_zero];exact eq_comm
  · rw [funext e];simpa using ((hasDerivAt_const (root z x) (root z x)).sub (hasDerivAt_id' (root z x))).const_mul (jac z x)

def raw (Q g σ z x y:ℝ):=
  (8*π^2/Q^2)*(8*π/σ)*(Q^2/(64*(2*π)^5))*x*y*
  (Q^2*x*y/4)*6*(g*σ)*average (Q^2*(x+y-1)) (Q^2*(1-y)) (Q^2*(1-x))/jac z x
def spectrum(Q g σ z:ℝ):=∫x in (0:ℝ)..1,raw Q g σ z x (root z x)
theorem kernel {Q g σ z x:ℝ}(hQ:Q≠0)(hσ:σ≠0)(hz:0<z)(z1:z<1)(hx:0<x)(x1:x<1):
    raw Q g σ z x (root z x)=g/(4*π^2)/(4*z*(1-z))*(jac z x)⁻¹:=by
  let y:=root z x
  obtain ⟨hy,y1,xy,H,_⟩:=shell hz z1 hx x1
  have d:=jac_pos hx.le x1.le z1
  have w:0<x+y-1:=by dsimp [y];linarith
  have E:1-y=x*(1-z)/jac z x:=by unfold y root;field_simp [d.ne'];unfold jac;ring
  have F:x+y-1=x*y*z:=by have h:constraint z x y=0:=(H y).mpr rfl;unfold constraint at h;linarith
  change raw Q g σ z x y=_
  unfold raw;rw [species_sum (mul_ne_zero (pow_ne_zero 2 hQ) w.ne') (mul_ne_zero (pow_ne_zero 2 hQ) (sub_pos.mpr y1).ne') (mul_ne_zero (pow_ne_zero 2 hQ) (sub_pos.mpr x1).ne')]
  rw [show Q^2*(x+y-1)+Q^2*(1-y)+Q^2*(1-x)=Q^2 by ring,F,E]
  unfold y root;field_simp [hQ,hσ,Real.pi_ne_zero,d.ne',hz.ne',(sub_pos.mpr x1).ne',(sub_pos.mpr z1).ne'] <;>ring

theorem one_angle {Q g σ z:ℝ}(hQ:Q≠0)(hσ:σ≠0)(hz:0<z)(z1:z<1):
    spectrum Q g σ z=g/(4*π^2)*W z:=by
  have H:(∫x in (0:ℝ)..1,(jac z x)⁻¹)= -log (1-z)/z:=by
    unfold jac;rw [intervalIntegral.integral_comp_sub_mul (fun s:ℝ↦s⁻¹) hz.ne' 1]
    simp only [mul_zero,mul_one,sub_zero,smul_eq_mul];rw [integral_inv_of_pos (sub_pos.mpr z1) zero_lt_one,one_div,log_inv];ring
  unfold spectrum
  calc _=∫x in (0:ℝ)..1,g/(4*π^2)/(4*z*(1-z))*(jac z x)⁻¹:=by
         apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
         intro x hx; exact kernel hQ hσ hz z1 hx.1 hx.2
       _=_:=by rw [intervalIntegral.integral_const_mul,H];unfold W;field_simp [hz.ne',(sub_pos.mpr z1).ne',Real.pi_ne_zero] <;>ring

theorem independent {Q g σ z:ℝ}(hQ:Q≠0)(hσ:σ≠0)(hz:0<z)(z1:z<1):
    (spectrum Q g σ z:ℂ)=(g/(4*π^2):ℝ)*Detector.eec Detector.weak z:=by
  rw [one_angle hQ hσ hz z1,(Detector.calorimeters hz z1).1];unfold W;push_cast;ring

#print axioms polarizations
#print axioms shell
#print axioms independent
end AdS5CFT4.SUSY.Calorimeter.Cut
