import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.HighSpinTensorWave
open Finset MvPolynomial Real Complex
abbrev J:=Fin 5
abbrev P:=MvPolynomial J ℂ
def δ(a b:J):ℝ:=if a=b then 1 else 0
lemma δsym(a b:J):δ a b=δ b a:=by unfold δ;split_ifs <;>grind
def g(z:ℝ)(b c:J):ℝ:=(z^2)⁻¹*δ b c
def dg(z:ℝ)(a b c:J):ℝ:=deriv (fun t:ℝ=>g (z+δ a 0*t) b c) 0
lemma metric_jet(z:ℝ)(hz:0<z)(a b c:J):
 HasDerivAt (fun t:ℝ=>g (z+δ a 0*t) b c) (-2/z^3*δ a 0*δ b c) 0:=by
 have H:=(((hasDerivAt_id (0:ℝ)).const_mul (δ a 0)).const_add z).pow 2
 have K:=H.inv (by simpa using pow_ne_zero 2 hz.ne')
 convert K.mul_const (δ b c) using 1
 · funext t;unfold g;congr 2 <;>ring
 · simp;field_simp [hz.ne'] <;>ring <;>simp
/-- Diagonal inverse z² δ gives the literal coordinate Koszul contraction. -/
def chr(z:ℝ)(a b c:J):ℝ:=z^2/2*(dg z a b c+dg z b a c-dg z c a b)
def frm(z:ℝ)(a b c:J):ℝ:=z*chr z a b c+δ a 0*δ b c
lemma chr_read(z:ℝ)(hz:0<z)(a b c:J):chr z a b c=(δ c 0*δ a b-δ a 0*δ b c-δ b 0*δ a c)/z:=by
 unfold chr dg
 rw [(metric_jet z hz a b c).deriv,(metric_jet z hz b a c).deriv,(metric_jet z hz c a b).deriv]
 field_simp [hz.ne'] <;>ring
/-- ∇_{z∂a}(z∂b) expressed in the original orthonormal frame. -/
theorem actual_frame(z:ℝ)(hz:0<z)(a b c:J):frm z a b c=δ c 0*δ a b-δ b 0*δ a c:=by
 unfold frm;rw [chr_read z hz];field_simp [hz.ne'] <;>ring
theorem frame_trace(z:ℝ)(hz:0<z)(c:J):(∑a:J,frm z a a c)=4*δ c 0:=by
 simp_rw [actual_frame z hz];fin_cases c <;>norm_num [δ,Fin.sum_univ_succ]

def rot(a:J)(p:P):P:=X 0*pderiv a p-X a*pderiv 0 p
/-- Full auxiliary-polarization representation of the original covariant
connection acting on every index of the tensor, not one scalar slot. -/
def allConn(z:ℝ)(a:J)(p:P):P:= -(∑b:J,∑c:J,C (frm z a b c:ℂ)*X b*pderiv c p)
theorem all_slot_connection(z:ℝ)(hz:0<z)(a:J)(p:P):allConn z a p=rot a p:=by
 unfold allConn rot;simp_rw [actual_frame z hz]
 fin_cases a <;>norm_num [δ,Fin.sum_univ_succ] <;>ring
lemma rot0(p:P):rot 0 p=0:=by simp [rot]
lemma rot_add(a:J)(p r:P):rot a (p+r)=rot a p+rot a r:=by simp only [rot,map_add];ring
lemma rot_scale(a:J)(k:ℂ)(p:P):rot a (C k*p)=C k*rot a p:=by simp only [rot,pderiv_C_mul];ring
lemma rot_second(a:J)(p:P)(h:pderiv 0 p=0):rot a (rot a p)=X 0^2*pderiv a (pderiv a p)-X a*pderiv a p:=by
 by_cases A:a=0
 · subst a;simp [rot0,h]
 · have E:pderiv a (X 0*pderiv a p)=X 0*pderiv a (pderiv a p):=by
     rw [pderiv_mul,pderiv_X];simp [Pi.single_apply,A,Ne.symm A]
   have F:pderiv 0 (X 0*pderiv a p)=pderiv a p:=by
     rw [pderiv_mul,pderiv_X,pderiv_comm 0 a p,h,map_zero];simp [Pi.single_apply]
   rw [show rot a p=X 0*pderiv a p by simp [rot,h],rot,E,F];ring
lemma rot_div(a:J)(p:P)(h:pderiv 0 p=0):pderiv a (rot a p)=X 0*pderiv a (pderiv a p):=by
 by_cases A:a=0
 · subst a;simp [rot0,h]
 · rw [show rot a p=X 0*pderiv a p by simp [rot,h],pderiv_mul,pderiv_X];simp [Pi.single_apply,A,Ne.symm A]
theorem rot_lap(p:P)(s:ℕ)(h:pderiv 0 p=0)(hp:p.IsHomogeneous s)(hl:(∑a:J,pderiv a (pderiv a p))=0):
 (∑a:J,rot a (rot a p))= -(s:P)*p:=by
 simp_rw [rot_second _ _ h,sum_sub_distrib,←mul_sum,hl,mul_zero,zero_sub]
 rw [hp.sum_X_mul_pderiv,nsmul_eq_mul];ring

def polar(a:J):ℂ:=if a=2 then 1 else if a=3 then Complex.I else 0
def lin:P:=∑a:J,C (polar a)*X a
def seed(s:ℕ):P:=lin^s
lemma lin_jet(a:J):pderiv a lin=C (polar a):=by unfold lin;simp [pderiv_C_mul,pderiv_X,Pi.single_apply]
lemma seed0(s:ℕ):pderiv 0 (seed s)=0:=by rw [seed,pderiv_pow,lin_jet];norm_num [polar]
lemma seed1(s:ℕ):pderiv 1 (seed s)=0:=by rw [seed,pderiv_pow,lin_jet];norm_num [polar]
lemma seed_degree(s:ℕ):(seed s).IsHomogeneous s:=by
 have H:lin.IsHomogeneous 1:=by unfold lin;exact IsHomogeneous.sum _ _ _ (fun a _=>isHomogeneous_C_mul_X _ _)
 simpa [seed] using H.pow s
lemma seed_second(a:J)(j:ℕ):pderiv a (pderiv a (seed (j+2)))=((j+2:ℕ):P)*((j+1:ℕ):P)*lin^j*(C (polar a))^2:=by
 unfold seed;rw [pderiv_pow,lin_jet]
 simp only [show j+2-1=j+1 by omega,pderiv_mul,pderiv_C,pderiv_pow,lin_jet,Nat.add_one_sub_one,mul_zero,add_zero]
 have Z:pderiv a ((j+2:ℕ):P)=0:=by rw [show ((j+2:ℕ):P)=C ((j+2:ℕ):ℂ) by exact (map_natCast C (j+2)).symm];simp
 rw [Z,zero_mul,zero_add];ring
lemma seed_harmonic(s:ℕ):(∑a:J,pderiv a (pderiv a (seed s)))=0:=by
 rcases s with _|s
 · simp [seed]
 rcases s with _|s
 · simp [seed,lin_jet]
 simp_rw [seed_second,←mul_sum]
 have H:(∑a:J,(C (polar a):P)^2)=0:=by
   simp_rw [←map_pow,←map_sum]
   have E:(∑a:J,polar a^2)=0:=by norm_num [polar,Fin.sum_univ_succ,Complex.I_sq]
   rw [E,map_zero]
 rw [H,mul_zero]
lemma seed_nonzero(s:ℕ):seed s≠0:=by
 intro H
 have E:=congrArg (eval (fun a:J=>if a=2 then (1:ℂ) else 0)) H
 norm_num [seed,lin,polar,Fin.sum_univ_succ] at E

def tang(a:J)(k:ℂ)(p:P):P:=C (if a=1 then k else 0)*p+rot a p
lemma tang_sq(a:J)(k:ℂ)(s:ℕ):tang a k (tang a k (seed s))=rot a (rot a (seed s))+(if a=1 then C (k^2)*seed s else 0):=by
 by_cases A:a=1
 · subst a
   have H:rot 1 (seed s)=0:=by simp [rot,seed0,seed1]
   simp only [tang,ite_true,H,add_zero,rot_scale,mul_zero,rot0]
   rw [←mul_assoc,←map_mul,pow_two]
   rw [show rot 1 0=0 by simp [rot],zero_add]
 · simp [tang,A]
lemma tangSum(k:ℂ)(s:ℕ):(∑a:J,tang a k (tang a k (seed s)))=C (k^2)*seed s-(s:P)*seed s:=by
 simp_rw [tang_sq,sum_add_distrib]
 rw [rot_lap _ _ (seed0 s) (seed_degree s) (seed_harmonic s)]
 simp;ring
theorem actual_tang_div(k:ℂ)(s:ℕ):(∑a:J,pderiv a (tang a k (seed s)))=0:=by
 have E(a:J):pderiv a (tang a k (seed s))=X 0*pderiv a (pderiv a (seed s)):=by
   rw [tang,map_add,pderiv_C_mul,rot_div _ _ (seed0 s)]
   by_cases A:a=1
   · subst a;simp [seed1]
   · simp [A]
 simp_rw [E,←mul_sum,seed_harmonic,mul_zero]
/-- Genuine radial orthonormal differential square, minus the four
frame-trace contributions, for an arbitrary actual twice differentiable f. -/
theorem radial_jet(f:ℝ→ℂ)(z:ℝ)(fzz:ℂ)(h:HasDerivAt (deriv f) fzz z):
 (z:ℂ)*deriv (fun t:ℝ=>(t:ℂ)*deriv f t) z-4*(z:ℂ)*deriv f z=(z:ℂ)^2*fzz-3*(z:ℂ)*deriv f z:=by
 have E:=((hasDerivAt_id z).ofReal_comp.mul h).deriv
 change deriv (fun t:ℝ=>(t:ℂ)*deriv f t) z = _ at E
 rw [E];simp;ring
lemma plane_jet(q x:ℝ):HasDerivAt (fun t:ℝ=>Complex.exp (Complex.I*((q*t:ℝ):ℂ))) (Complex.I*(q:ℂ)*Complex.exp (Complex.I*((q*x:ℝ):ℂ))) x:=by
 convert (((hasDerivAt_id x).const_mul q).ofReal_comp.const_mul Complex.I).cexp using 1 <;> (try funext t) <;>simp <;>ring
/-- Original covariant rough-wave row after literal frame and all-slot contraction.
Tangential derivative is iqz, radial row is the preceding actual derivative.
Pure radial and q contractions of the rank-s field vanish by seed0/seed1. -/
def rough(s:ℕ)(z q f fz fzz:ℂ):P:=C (z^2*fzz-3*z*fz)*seed s+C f*(∑a:J,tang a (Complex.I*q*z) (tang a (Complex.I*q*z) (seed s)))
theorem actual_TT_row(s:ℕ)(z q f fz fzz:ℂ):rough s z q f fz fzz=C (z^2*fzz-3*z*fz-q^2*z^2*f-(s:ℂ)*f)*seed s:=by
 unfold rough;rw [tangSum]
 have H:(Complex.I*q*z)^2= -(q^2*z^2):=by rw [mul_pow,mul_pow,Complex.I_sq];ring
 rw [H];simp only [map_sub,map_neg,map_mul,map_natCast];ring
/-- With physical Fronsdal/Fierz-Pauli TT curvature coefficient
M0² L²=s²−s−4 as free spin-s equation input. -/
theorem mass_label(s Δ m:ℝ): Δ*(Δ-4)-s=s^2-s-4+m ↔ m=(Δ+s-2)*(Δ-s-2):=by constructor <;>intro h <;>nlinarith only [h]
#print axioms actual_frame
#print axioms all_slot_connection
#print axioms seed_harmonic
#print axioms seed_nonzero
#print axioms actual_tang_div
#print axioms actual_TT_row
#print axioms mass_label
end AdS5CFT4.Protected.HighSpinTensorWave
