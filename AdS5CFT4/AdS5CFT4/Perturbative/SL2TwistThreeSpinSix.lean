import AdS5CFT4.Perturbative.SL2LightRay
import Mathlib.Tactic.LinearCombination
/-! # Actual spin-six twist-three scalar light-ray mixing.
Use the independently checked one-loop SL(2) scalar two-site exchange
kernel as an explicit planar SYM input. For a physical cyclic length
three trace, all three neighbouring pairs are retained. On the three
homogeneous spin-six primary structures in the two null-line
differences, calculate the true shifted integrands, remove their
apparent endpoint pole, and integrate the finite polynomial modes.
No abstract Baxter or Bethe-energy assumption. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.TwistThree
open Real Set Finset
open scoped Interval
abbrev Shape:=ℝ→ℝ→ℝ
def lift (f:Shape) (x y z:ℝ):ℝ:=f (x-y) (y-z)
def line3 (f:Shape) (a b:ℝ):ℝ:=∫t in 0..1,
  (2*f a b-f ((1-t)*a) b-f ((1-t)*a) (b+t*a))/t
def cyclicH (f:Shape) (a b:ℝ):ℝ:=line3 f a b+line3 f b (-a-b)+line3 f (-a-b) a
def colorH (f:Shape) (x y z:ℝ):ℝ:=
  SL2.lineKernel (fun x y=>lift f x y z) x y+
  SL2.lineKernel (fun y z=>lift f y z x) y z+
  SL2.lineKernel (fun z x=>lift f z x y) z x
theorem actual_line3 (f:Shape) (x y z:ℝ):
    SL2.lineKernel (fun x y=>lift f x y z) x y=line3 f (x-y) (y-z):=by
  unfold SL2.lineKernel line3 lift
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show (1-t)*x+t*y-y=(1-t)*(x-y) by ring,
      show x-((1-t)*y+t*x)=(1-t)*(x-y) by ring,
      show (1-t)*y+t*x-z=y-z+t*(x-y) by ring]
theorem actual_colorH (f:Shape) (x y z:ℝ):colorH f x y z=cyclicH f (x-y) (y-z):=by
  unfold colorH cyclicH
  rw [actual_line3 f x y z,actual_line3 f y z x,actual_line3 f z x y,
    show z-x= -(x-y)-(y-z) by ring]
def P (a b:ℝ):ℝ:=(a^2+b^2+(a+b)^2)^3
def Q (a b:ℝ):ℝ:=((a+2*b)*(-2*a-b)*(a-b))^2
def T (a b:ℝ):ℝ:=a*b*(-a-b)*(a+2*b)*(-2*a-b)*(a-b)
theorem P_cyclic (a b:ℝ):P a b=P b (-a-b):=by unfold P;ring
theorem Q_cyclic (a b:ℝ):Q a b=Q b (-a-b):=by unfold Q;ring
theorem T_cyclic (a b:ℝ):T a b=T b (-a-b):=by unfold T;ring
theorem P_even (a b:ℝ):P (-b) (-a)=P a b:=by unfold P;ring
theorem Q_even (a b:ℝ):Q (-b) (-a)=Q a b:=by unfold Q;ring
theorem T_odd (a b:ℝ):T (-b) (-a)= -T a b:=by unfold T;ring
def cP (a b:ℝ):Fin 6→ℝ:=
 ![72*a^6+144*a^5*b+216*a^4*b^2+144*a^3*b^3+72*a^2*b^4,
   -168*a^6-264*a^5*b-360*a^4*b^2-192*a^3*b^3-96*a^2*b^4,
   216*a^6+216*a^5*b+216*a^4*b^2,
   -168*a^6-96*a^5*b-96*a^4*b^2,72*a^6,-16*a^6]
def cQ (a b:ℝ):Fin 6→ℝ:=
 ![36*a^6+126*a^5*b+54*a^4*b^2-144*a^3*b^3-72*a^2*b^4,
   -57*a^6-186*a^5*b-180*a^4*b^2+12*a^3*b^3+6*a^2*b^4,
   54*a^6+54*a^5*b+54*a^4*b^2,
   -57*a^6+6*a^5*b+6*a^4*b^2,36*a^6,-8*a^6]
def cT (a b:ℝ):Fin 6→ℝ:=
 ![-2*a^6+10*a^5*b+40*a^4*b^2+20*a^3*b^3-10*a^2*b^4-4*a*b^5,
   5*a^6-30*a^4*b^2-20*a^3*b^3,0,-5*a^6-10*a^5*b,2*a^6+4*a^5*b,0]
def mode (c:Fin 6→ℝ) (t:ℝ):ℝ:=∑k:Fin 6,c k*t^k.val
theorem mode_int (c:Fin 6→ℝ):IntervalIntegrable (mode c) MeasureTheory.volume 0 1:=by
  unfold mode
  exact (show Continuous (fun t:ℝ=>∑k:Fin 6,c k*t^k.val) by fun_prop).intervalIntegrable 0 1
theorem integrate_mode (c:Fin 6→ℝ):
    (∫t in 0..1,mode c t)=∑k:Fin 6,c k/(k.val+1):=by
  unfold mode
  rw [intervalIntegral.integral_finsetSum (fun k _=>(show Continuous (fun t:ℝ=>c k*t^k.val) by fun_prop).intervalIntegrable 0 1)]
  apply sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp [div_eq_mul_inv]
theorem P_removes (a b:ℝ) {t:ℝ} (N:t≠0):
    (2*P a b-P ((1-t)*a) b-P ((1-t)*a) (b+t*a))/t=mode (cP a b) t:=by
  apply (div_eq_iff N).mpr
  simp [mode,cP,P,Fin.sum_univ_succ]
  ring
theorem Q_removes (a b:ℝ) {t:ℝ} (N:t≠0):
    (2*Q a b-Q ((1-t)*a) b-Q ((1-t)*a) (b+t*a))/t=mode (cQ a b) t:=by
  apply (div_eq_iff N).mpr
  simp [mode,cQ,Q,Fin.sum_univ_succ]
  ring
theorem T_removes (a b:ℝ) {t:ℝ} (N:t≠0):
    (2*T a b-T ((1-t)*a) b-T ((1-t)*a) (b+t*a))/t=mode (cT a b) t:=by
  apply (div_eq_iff N).mpr
  simp [mode,cT,T,Fin.sum_univ_succ]
  ring
theorem lineP (a b:ℝ):
    line3 P a b=446/15*a^6+60*a^5*b+84*a^4*b^2+48*a^3*b^3+24*a^2*b^4:=by
  unfold line3
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun t H=>P_removes a b H.1.ne'),integrate_mode]
  simp [cP,Fin.sum_univ_succ]
  ring
theorem lineQ (a b:ℝ):
    line3 Q a b=1027/60*a^6+105/2*a^5*b-33/2*a^4*b^2-138*a^3*b^3-69*a^2*b^4:=by
  unfold line3
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun t H=>Q_removes a b H.1.ne'),integrate_mode]
  simp [cQ,Fin.sum_univ_succ]
  ring
theorem lineT (a b:ℝ):
    line3 T a b= -7/20*a^6+83/10*a^5*b+25*a^4*b^2+10*a^3*b^3-10*a^2*b^4-4*a*b^5:=by
  unfold line3
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun t H=>T_removes a b H.1.ne'),integrate_mode]
  simp [cT,Fin.sum_univ_succ]
  ring
theorem actual_mix_P (a b:ℝ):cyclicH P a b=(1913/270)*P a b+(94/135)*Q a b:=by
  unfold cyclicH
  rw [lineP,lineP,lineP]
  unfold P Q
  ring
theorem actual_mix_Q (a b:ℝ):cyclicH Q a b=(-3283/2160)*P a b+(6263/540)*Q a b:=by
  unfold cyclicH
  rw [lineQ,lineQ,lineQ]
  unfold P Q
  ring
theorem actual_mix_T (a b:ℝ):cyclicH T a b=(227/20)*T a b:=by
  unfold cyclicH
  rw [lineT,lineT,lineT]
  unfold T
  ring
end AdS5CFT4.Perturbative.SL2.TwistThree
#print axioms AdS5CFT4.Perturbative.SL2.TwistThree.actual_mix_P
#print axioms AdS5CFT4.Perturbative.SL2.TwistThree.actual_mix_Q
#print axioms AdS5CFT4.Perturbative.SL2.TwistThree.actual_mix_T
