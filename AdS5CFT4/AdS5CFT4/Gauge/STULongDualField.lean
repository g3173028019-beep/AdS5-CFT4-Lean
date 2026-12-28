import AdS5CFT4.Gauge.STULongDualMaxwell
/-! Actual local Maxwell/Bianchi interchange in Lorentzian base
normal coordinates. A fixed orientation converts charge density to
an axion gradient. The original Maxwell equations imply closed
dual one-form; local exactness uses the standard Poincare lemma.
The Bianchi equation is the dual physical scalar wave divergence. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
abbrev V2:=N→N→ℝ
def bianchi(FD:N→N→N→ℝ):ℝ:=FD 0 1 2+FD 1 2 0+FD 2 0 1
def divMaxwell(JD:N→N→N→ℝ)(j:N):ℝ:=∑i:N,JD i i j
def dualCurrent(θ:V)(i j:N):ℝ:=η i*η j*F (θ 2) (-θ 1) (-θ 0) i j
theorem actual_current{Z:ℝ}(hz:Z≠0)(θ:V)(i j:N):
    Z*η i*η j*dualF Z θ i j=dualCurrent θ i j:=by
  fin_cases i <;>fin_cases j <;>
    norm_num [dualF,dualCurrent,F,η] <;>field_simp [hz] <;>ring
def currentD(H:V2)(a i j:N):ℝ:=dualCurrent (H a) i j
theorem Maxwell_closed_iff(H:V2):(∀j,divMaxwell (currentD H) j=0)↔∀i j,H i j=H j i:=by
  constructor
  · intro E
    have A:=E 0;have B:=E 1;have C:=E 2
    norm_num [divMaxwell,currentD,dualCurrent,F,η,Fin.sum_univ_three] at A B C
    intro i j;fin_cases i <;>fin_cases j <;>norm_num <;>linarith only [A,B,C]
  · intro H j
    fin_cases j <;>norm_num [divMaxwell,currentD,dualCurrent,F,η,Fin.sum_univ_three] <;>
      first | linarith [H 1 2] | linarith [H 0 2] | linarith [H 0 1]
def Y(B X:ℝ):ℝ:=exp (-4*B+2*X)
def YD(B X:ℝ)(b x:V)(a:N):ℝ:=Y B X*(-4*b a+2*x a)
def fluxD(B X:ℝ)(b x θ:V)(H:V2)(a i j:N):ℝ:=
  F (YD B X b x a*θ 2+Y B X*H a 2)
    (-(YD B X b x a*θ 1+Y B X*H a 1))
    (-(YD B X b x a*θ 0+Y B X*H a 0)) i j
theorem dualBianchi(B X:ℝ)(b x θ:V)(H:V2):
    bianchi (fluxD B X b x θ H)=
      ∑i:N,η i*(YD B X b x i*θ i+Y B X*H i i):=by
  norm_num [bianchi,fluxD,F,η,Fin.sum_univ_three] <;>ring
theorem true_Y_jet{B X:ℝ}{b x:V}{u:ℝ}{Bf Xf:ℝ→ℝ}(a:N)
    (JB:HasDerivAt Bf (b a) u)(JX:HasDerivAt Xf (x a) u)(B0:Bf u=B)(X0:Xf u=X):
    HasDerivAt (fun t=>Y (Bf t) (Xf t)) (YD B X b x a) u:=by
  unfold Y YD
  apply (((JB.const_mul (-4)).add (JX.const_mul 2)).exp).congr_deriv
  simp only [Pi.add_apply,B0,X0,Y]
theorem reciprocal_coupling(B X:ℝ):Y B X=(coupling B X)⁻¹:=by
  rw [coupling,←exp_neg];unfold Y;congr 1;ring
theorem actual_flux_jet{B X:ℝ}{b x θ:V}{H:V2}{u:ℝ}{Bf Xf:ℝ→ℝ}{θf:ℝ→V}(a i j:N)
    (JB:HasDerivAt Bf (b a) u)(JX:HasDerivAt Xf (x a) u)
    (B0:Bf u=B)(X0:Xf u=X)(θ0:θf u=θ)
    (Jθ:∀j:N,HasDerivAt (fun t=>θf t j) (H a j) u):
    HasDerivAt (fun t=>dualF (coupling (Bf t) (Xf t)) (θf t) i j) (fluxD B X b x θ H a i j) u:=by
  have E(k:N):HasDerivAt (fun t=>Y (Bf t) (Xf t)*θf t k)
      (YD B X b x a*θ k+Y B X*H a k) u:=by
    convert ((true_Y_jet a JB JX B0 X0).mul (Jθ k)) using 1 <;>rw [B0,X0,θ0] <;>ring
  have E2(k:N):HasDerivAt (fun t=>θf t k*(Y (Bf t) (Xf t))) (YD B X b x a*θ k+Y B X*H a k) u:=by
    simpa only [mul_comm] using E k
  unfold dualF fluxD
  simp_rw [div_eq_mul_inv,←reciprocal_coupling]
  fin_cases i <;>fin_cases j <;>norm_num [F]
  all_goals first | exact hasDerivAt_const _ _ | exact E2 _ | exact (E2 _).neg |
    (convert (E2 _).neg using 1 <;> first | rfl | (funext t;ring) | ring)
#print axioms Maxwell_closed_iff
#print axioms actual_flux_jet
#print axioms dualBianchi
end AdS5CFT4.Gauge.STULongDual
