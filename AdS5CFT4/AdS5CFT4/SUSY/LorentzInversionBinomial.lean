import AdS5CFT4.SUSY.LorentzInversionBeta
import AdS5CFT4.SUSY.HahnGaussMoments

/-! The integrated positive binomial sum, and the beta
product reducing the actual equal-external Gauss moments
to it. Integer collinear h=k+1 covers every physical
lowest-twist spin at external dimension two; the crossed
exponent itself is not restricted to integers. -/
noncomputable section
namespace AdS5CFT4.SUSY.LorentzInversion
open Real MeasureTheory Filter
open Hahn PositiveBlock

def height(k:ℕ):ℝ:=(k:ℝ)+1
def binTerm(k:ℕ)(a b:ℝ)(n:ℕ)(x:ℝ):ℝ:=
 bin k n*rho (a+n) (b+height k) x

lemma bin_hasSum(k:ℕ)(a b x:ℝ):
 HasSum (fun n=>binTerm k a b n x) (rho a b x):=by
 have P:=sigmoid_pos x;have Q:=sub_pos.mpr (sigmoid_lt_one x)
 have X:‖sigmoid x‖<1:=by rw [Real.norm_eq_abs,abs_of_pos P];exact sigmoid_lt_one x
 have H:=(hasSum_choose_mul_geometric_of_norm_lt_one k X).mul_left (rho a (b+height k) x)
 have S:rho a (b+height k) x*(1/(1-sigmoid x)^(k+1))=rho a b x:=by
  unfold rho height
  rw [rpow_add Q,show ((k:ℝ)+1)=((k+1:ℕ):ℝ) by push_cast;rfl,rpow_natCast]
  field_simp [Q.ne'] <;>ring
 rw [S] at H
 apply H.congr_fun
 intro n
 unfold binTerm rho bin
 rw [rpow_add P,rpow_natCast]
 ring

theorem integrated_binomial(k:ℕ){a b:ℝ}(ha:0<a)(hb:0<b):
 HasSum (fun n=>bin k n*betaMass (a+n) (b+height k)) (betaMass a b):=by
 have H:=positive_hasSum_integral
   (F:=fun n=>binTerm k a b n) (g:=rho a b)
   (fun n=>(rho_int (by positivity :0<a+(n:ℝ)) (by unfold height;positivity :0<b+height k)).const_mul _)
   (rho_int ha hb)
   (fun n x=>mul_nonneg (by unfold bin;positivity) (rho_pos _ _ x).le)
   (bin_hasSum k a b)
 rw [rho_mass ha hb] at H
 apply H.congr_fun
 intro n
 unfold binTerm
 rw [integral_const_mul,rho_mass (by positivity :0<a+(n:ℝ)) (by unfold height;positivity :0<b+height k)]

lemma beta_pos{a b:ℝ}(ha:0<a)(hb:0<b):0<betaMass a b:=by
 unfold betaMass
 exact div_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hb))
  (Gamma_pos_of_pos (add_pos ha hb))

theorem beta_rect{a b h:ℝ}(ha:0<a)(hb:0<b)(ab:a+b=h)(n:ℕ):
 betaMass (h+n) h*betaMass (a+n) b=
 betaMass h b*betaMass (a+n) (h+b):=by
 have h0:0<h:=ab ▸ add_pos ha hb
 unfold betaMass
 rw [show a+(n:ℝ)+b=h+n by linarith,show a+(n:ℝ)+(h+b)=h+n+h by linarith]
 field_simp [(Gamma_pos_of_pos h0).ne',(Gamma_pos_of_pos (by positivity:0<h+(n:ℝ))).ne',
  (Gamma_pos_of_pos (by positivity:0<h+(n:ℝ)+h)).ne',
  (Gamma_pos_of_pos (by positivity:0<h+b)).ne']

lemma measured_coeff(k n:ℕ):
 bin k n*betaMass (height k+n) (height k)=betaMass (height k) (height k)*coeff (height k) n:=by
 have H:=coefficient k n
 unfold mass at H
 unfold betaMass height
 push_cast at H
 exact H

theorem integrated_gauss_term(k n:ℕ){a b:ℝ}(ha:0<a)(hb:0<b)(ab:a+b=height k):
 coeff (height k) n*betaMass (a+n) b=
 (betaMass (height k) b/betaMass (height k) (height k))*
 bin k n*betaMass (a+n) (b+height k):=by
 have hp:0<height k:=by unfold height;positivity
 have hn:betaMass (height k) (height k)≠0:=(beta_pos hp hp).ne'
 have E:coeff (height k) n=bin k n*betaMass (height k+n) (height k)/betaMass (height k) (height k):=by
  apply (eq_div_iff hn).mpr
  simpa only [mul_comm] using (measured_coeff k n).symm
 rw [E]
 calc
  _=bin k n*(betaMass (height k+n) (height k)*betaMass (a+n) b)/betaMass (height k) (height k):=by ring
  _=_:=by rw [beta_rect ha hb ab n,add_comm (height k) b];ring

#print axioms bin_hasSum
#print axioms integrated_binomial
#print axioms beta_rect
#print axioms integrated_gauss_term
end AdS5CFT4.SUSY.LorentzInversion
