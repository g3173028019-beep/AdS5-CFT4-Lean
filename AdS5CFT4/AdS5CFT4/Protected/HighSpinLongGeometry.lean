import AdS5CFT4.Protected.HighSpinLongPolar
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-! Actual real-coordinate derivatives of the conformal inversion
tensor and scalar polarization H. The complex null polarizations
are algebraic probes, whereas the separated spacetime coordinates
are genuinely real. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.Long
open Finset Complex
open scoped BigOperators Classical
abbrev R4:=Fin 4→ℝ
def cx(x:R4):Vec:=fun a=>x a
def qR(x:R4):ℝ:=∑i:Fin 4,x i^2
def Q(x:R4):ℂ:=qR x
def step(x:R4)(a:Fin 4)(t:ℝ):R4:=fun b=>x b+if b=a then t else 0
lemma step0(x:R4)(a:Fin 4):step x a 0=x:=by ext b;simp [step]
lemma q_dot(x:R4):dot (cx x) (cx x)=Q x:=by
  unfold dot cx Q qR
  push_cast
  apply sum_congr rfl;intro i hi;ring
def de(a b:Fin 4):ℂ:=if a=b then 1 else 0
lemma coord_jet(x:R4)(a b:Fin 4):HasDerivAt (fun t=>cx (step x a t) b) (de a b) 0:=by
  have C:HasDerivAt (fun t=>step x a t b) (if a=b then 1 else 0) 0:=by
    by_cases H:a=b
    · subst b;simpa [step] using (hasDerivAt_id' (0:ℝ)).const_add (x a)
    · simpa [step,H,Ne.symm H] using (hasDerivAt_const (0:ℝ) (x b))
  simpa [cx,de,apply_ite] using C.ofReal_comp
lemma qR_jet(x:R4)(a:Fin 4):HasDerivAt (fun t=>qR (step x a t)) (2*x a) 0:=by
  unfold qR
  have H:HasDerivAt (fun t=>∑i:Fin 4,step x a t i^2)
      (∑i:Fin 4,2*x i*(if a=i then 1 else 0)) 0:=by
    apply HasDerivAt.fun_sum;intro i hi
    have E:HasDerivAt (fun t=>step x a t i) (if a=i then 1 else 0) 0:=by
      by_cases G:a=i
      · subst i;simpa [step] using (hasDerivAt_id' (0:ℝ)).const_add (x a)
      · simpa [step,G,Ne.symm G] using (hasDerivAt_const (0:ℝ) (x i))
    convert E.pow 2 using 1 <;>norm_num [step0] <;>ring
  convert H using 1
  simp_rw [mul_ite,mul_one,mul_zero]
  simp
lemma Q_jet(x:R4)(a:Fin 4):HasDerivAt (fun t=>Q (step x a t)) (2*cx x a) 0:=by
  have E:=(qR_jet x a).ofReal_comp
  push_cast at E;exact E
lemma dot_comm(v w:Vec):dot v w=dot w v:=by unfold dot;apply sum_congr rfl;intro i hi;ring
lemma dot_jet(x:R4)(a:Fin 4)(z:Vec):HasDerivAt (fun t=>dot (cx (step x a t)) z) (z a) 0:=by
  have E:HasDerivAt (fun t=>∑i:Fin 4,cx (step x a t) i*z i) (∑i:Fin 4,de a i*z i) 0:=by
    apply HasDerivAt.fun_sum;intro i hi;exact (coord_jet x a i).mul_const _
  simpa [dot,de,ite_mul] using E
def b(x:R4)(w:Vec):ℂ:=dot (cx x) w
def inv(x:R4)(w:Vec):Vec:=fun i=>w i-2*b x w*cx x i/Q x
def H(x:R4)(z w:Vec):ℂ:=dot z w-2*b x z*b x w/Q x
def dInv(x:R4)(w:Vec)(a i:Fin 4):ℂ:=
  -2*(w a*cx x i+b x w*de a i)/Q x+4*b x w*cx x i*cx x a/Q x^2
def dH(x:R4)(z w:Vec)(a:Fin 4):ℂ:=
  -2*(z a*b x w+w a*b x z)/Q x+4*b x z*b x w*cx x a/Q x^2
lemma inv_jet(x:R4)(hQ:Q x≠0)(w:Vec)(a i:Fin 4):
    HasDerivAt (fun t=>inv (step x a t) w i) (dInv x w a i) 0:=by
  have Hq:Q (step x a 0)≠0:=by rwa [step0]
  have E:=(((((dot_jet x a w).const_mul 2).mul (coord_jet x a i)).div (Q_jet x a) Hq))
  have D:=(hasDerivAt_const (0:ℝ) (w i)).sub E
  convert D using 1
  · rfl
  · simp only [step0,dInv,b,zero_sub,Pi.mul_apply,Pi.div_apply];field_simp [hQ];ring
lemma H_jet(x:R4)(hQ:Q x≠0)(z w:Vec)(a:Fin 4):
    HasDerivAt (fun t=>H (step x a t) z w) (dH x z w a) 0:=by
  have Hq:Q (step x a 0)≠0:=by rwa [step0]
  have E:=((((dot_jet x a z).const_mul 2).mul (dot_jet x a w)).div (Q_jet x a) Hq)
  have D:=(hasDerivAt_const (0:ℝ) (dot z w)).sub E
  convert D using 1
  · rfl
  · simp only [step0,dH,b,zero_sub,Pi.mul_apply,Pi.div_apply];field_simp [hQ];ring
def weight(x:R4)(a:ℝ):ℂ:=((qR x)^(-a):ℝ)
lemma Q_ne(x:R4)(h:0<qR x):Q x≠0:=by unfold Q;exact_mod_cast h.ne'
lemma weight_jet(x:R4)(h:0<qR x)(a:ℝ)(i:Fin 4):
    HasDerivAt (fun t=>weight (step x i t) a) ((-2*(a:ℂ)*cx x i/Q x)*weight x a) 0:=by
  have E:=((qR_jet x i).rpow_const (p:=-a) (Or.inl (by rw [step0];exact h.ne'))).ofReal_comp
  rw [step0] at E
  convert E using 1
  · rfl
  · simp only [weight,Q,cx]
    push_cast
    rw [show -a-1=-a+(-1) by ring,Real.rpow_add h,Real.rpow_neg_one]
    push_cast
    ring
#print axioms inv_jet
#print axioms H_jet
#print axioms weight_jet
end AdS5CFT4.Protected.HighSpin.Long
