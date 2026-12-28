import AdS5CFT4.SUSY.DefectLineLongSeries
import AdS5CFT4.SUSY.DefectLineWardConverse
/-! Convergent (not merely formal) Δ=2 long defect superblock
on |x|<1. Uses the actual Mathlib Gauss sums and their actual
derivative, with the coefficient identities already derived.
The notation B20 is exactly arXiv:1806.01862 Eq.A.3,
not its sign-reversed convention. -/
noncomputable section
namespace AdS5CFT4.SUSY.DefectLine
open Blocks FormalMultilinearSeries
open scoped ENNReal

def hyp(x:ℂ):ℂ:=(gauss 3 4 8).sum x
def euler(x:ℂ):ℂ:=x*(slope (gauss 3 4 8)).sum x
def bos(h:ℕ)(x:ℂ):ℂ:=(gauss h h (2*(h:ℂ))).sum x
def g(h:ℕ)(x:ℂ):ℂ:=x^h*bos h x
def fLong(x:ℂ):ℂ:= -x^3*hyp x

lemma p_radius:1≤(gauss 3 4 8).radius:=gauss_radius _ _ _ (regular_nat 8 (by decide))
theorem actual_long_jet{x:ℂ}(rx:‖x‖ₑ<1):
 HasDerivAt fLong (-3*x^2*hyp x-x^3*(slope (gauss 3 4 8)).sum x) x:=by
 have D:=(slope_deriv (gauss 3 4 8) (rx.trans_le p_radius))
 have H:=((hasDerivAt_pow 3 x).neg).mul D
 convert H using 1
 · rfl
 · simp only [Nat.reduceSub,Nat.cast_ofNat,hyp];ring

lemma weight_sum(k:ℂ){x:ℂ}(rx:‖x‖ₑ<1):
 HasSum (fun n:ℕ=>x^n*(((n:ℂ)+k)*pR n)) (k*hyp x+euler x):=by
 have P:=powers (gauss 3 4 8) (rx.trans_le p_radius)
 have E:=euler_sum (gauss 3 4 8) (rx.trans_le p_radius)
 apply ((P.mul_left k).add E).congr
 intro n
 simp only [p_coeff]
 ring

lemma bos_sum(h:ℕ)(hh:0<h)(q:ℕ→ℂ)
 (H:∀n,(gauss h h (2*(h:ℂ))).coeff n=q n){x:ℂ}(rx:‖x‖ₑ<1):
 HasSum (fun n:ℕ=>x^n*q n) (bos h x):=by
 have R:Regular (2*(h:ℂ)):=by
  have E:=regular_nat (2*h) (by omega)
  exact_mod_cast E
 apply (powers (gauss h h (2*(h:ℂ))) (rx.trans_le (gauss_radius _ _ _ R))).congr
 intro n
 rw [H]

theorem actual_R02{x:ℂ}(rx:‖x‖ₑ<1):3*hyp x+euler x=3*bos 4 x:=by
 have L:=weight_sum 3 rx
 have H:=bos_sum 4 (by decide) (fun n=>q4 n) (fun n=>by norm_num;exact q4_coeff n) rx
 apply L.unique
 apply (H.mul_left 3).congr
 intro n
 change (3:ℂ)*(x^n*q4 n)=x^n*v n
 rw [channel02_coeff]
 ring
theorem actual_R20{x:ℂ}(rx:‖x‖ₑ<1):
 (2*hyp x+euler x)-(1/2:ℂ)*x*(3*hyp x+euler x)=
 2*bos 3 x+(5/21:ℂ)*x^2*bos 5 x:=by
 have U:HasSum (fun n=>x^n*u n) (2*hyp x+euler x):=weight_sum 2 rx
 have V:HasSum (fun n=>x^n*v n) (3*hyp x+euler x):=weight_sum 3 rx
 have Q3:=bos_sum 3 (by decide) (fun n=>q3 n) (fun n=>by norm_num;exact q3_coeff n) rx
 have Q5:=bos_sum 5 (by decide) (fun n=>q5 n) (fun n=>by norm_num;exact q5_coeff n) rx
 have L:=U.sub ((shift_summable 1 v x _ V).mul_left (1/2:ℂ))
 have H:=(Q3.mul_left 2).add ((shift_summable 2 (fun n=>q5 n) x _ Q5).mul_left (5/21:ℂ))
 have E:=L.unique (H.congr (fun n=>by
  change 2*(x^n*q3 n)+(5/21:ℂ)*(x^n*shift 2 (fun i=>q5 i) n)=
    x^n*u n-(1/2:ℂ)*(x^n*shift 1 v n)
  linear_combination -(x^n)*channel20_coeff n))
 simpa only [pow_one,mul_assoc] using E

theorem actual_R00{x:ℂ}(rx:‖x‖ₑ<1):
 (hyp x+euler x)-x*(2*hyp x+euler x)+(1/5:ℂ)*x^2*(3*hyp x+euler x)=
 bos 2 x+(1/5:ℂ)*x^2*bos 4 x+(25/1386:ℂ)*x^4*bos 6 x:=by
 have W:HasSum (fun n=>x^n*w0 n) (hyp x+euler x):=by simpa only [one_mul] using weight_sum 1 rx
 have U:HasSum (fun n=>x^n*u n) (2*hyp x+euler x):=weight_sum 2 rx
 have V:HasSum (fun n=>x^n*v n) (3*hyp x+euler x):=weight_sum 3 rx
 have Q2:=bos_sum 2 (by decide) (fun n=>q2 n) (fun n=>by norm_num;exact q2_coeff n) rx
 have Q4:=bos_sum 4 (by decide) (fun n=>q4 n) (fun n=>by norm_num;exact q4_coeff n) rx
 have Q6:=bos_sum 6 (by decide) (fun n=>q6 n) (fun n=>by norm_num;exact q6_coeff n) rx
 have L:=(W.sub (shift_summable 1 u x _ U)).add ((shift_summable 2 v x _ V).mul_left (1/5:ℂ))
 have H:=(Q2.add ((shift_summable 2 (fun n=>q4 n) x _ Q4).mul_left (1/5:ℂ))).add
   ((shift_summable 4 (fun n=>q6 n) x _ Q6).mul_left (25/1386:ℂ))
 have E:=L.unique (H.congr (fun n=>by
  change x^n*q2 n+(1/5:ℂ)*(x^n*shift 2 (fun i=>q4 i) n)+(25/1386:ℂ)*(x^n*shift 4 (fun i=>q6 i) n)=
    x^n*w0 n-x^n*shift 1 u n+(1/5:ℂ)*(x^n*shift 2 v n)
  linear_combination -(x^n)*channel00_coeff n))
 simpa only [pow_one,mul_assoc] using E

def B20(z w:ℂ):ℂ:=1-z⁻¹-w⁻¹
def B02(z w:ℂ):ℂ:=3/10-z⁻¹/2-w⁻¹/2+z⁻¹*w⁻¹
def longWard(x z w:ℂ):ℂ:=
 (2/x-z⁻¹-w⁻¹)*fLong x-x^2*(z⁻¹-x⁻¹)*(w⁻¹-x⁻¹)*deriv fLong x

/-- Corrected identical-D1 long Δ=2 decomposition in the
literal Eq.A.3 R harmonics. Both B20 coefficients are
positive, unlike the displayed Eq.2.18 signs. -/
theorem actual_long_decomposition{x:ℂ}(rx:‖x‖ₑ<1)(hx:x≠0)(z w:ℂ):
 longWard x z w=g 2 x+(1/5:ℂ)*g 4 x+(25/1386:ℂ)*g 6 x+
 B20 z w*(2*g 3 x+(5/21:ℂ)*g 5 x)+B02 z w*(3*g 4 x):=by
 rw [longWard,(actual_long_jet rx).deriv]
 unfold fLong
 have R0:=actual_R00 rx
 have R20:=actual_R20 rx
 have R02:=actual_R02 rx
 unfold g B20 B02
 calc
  _=x^2*((hyp x+euler x)-x*(2*hyp x+euler x)+(1/5:ℂ)*x^2*(3*hyp x+euler x))+
   (1-z⁻¹-w⁻¹)*x^3*((2*hyp x+euler x)-(1/2:ℂ)*x*(3*hyp x+euler x))+
   (3/10-z⁻¹/2-w⁻¹/2+z⁻¹*w⁻¹)*x^4*(3*hyp x+euler x):=by
    unfold euler;field_simp [hx];ring
  _=_:=by rw [R0,R20,R02];ring

#print axioms actual_R20
#print axioms actual_R00
#print axioms actual_R02
#print axioms actual_long_decomposition
end AdS5CFT4.SUSY.DefectLine
