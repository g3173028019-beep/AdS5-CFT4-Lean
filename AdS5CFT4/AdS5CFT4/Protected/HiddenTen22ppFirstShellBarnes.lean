import AdS5CFT4.Protected.HiddenTenMellinShift
import AdS5CFT4.Protected.HiddenTen3333Barnes
/-! A single real separating contour at the first pp long
shell, uniformly for all external p=q+2≥2. The true 22pp
degree selector, Mellin density, Gamma factors and crossed
denominator remain those of the original generating function. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.PairShell
open Complex MeasureTheory
open AdS5CFT4.Protected.HiddenTen AdS5CFT4.Protected.HiddenTen.ThreeRow
open AdS5CFT4.SUSY.BetaContour AdS5CFT4.SUSY.Hahn

def p(q:ℕ):ℝ:=q+2
def a(q:ℕ):ℝ:=(p q+2)/2
def b(q:ℕ):ℝ:=p q/2
def line(y:ℝ):ℂ:=2*freq y
def crossed(q:ℕ)(s t:ℂ):ℂ:=
 Gamma ((q+4-t)/2)^2*Gamma ((s+t-q)/2)^2
def amp(q:ℕ)(s t:ℂ):ℂ:=
 1/((s-2)*(t-(q+2))*(2*(q+2)-s-t-(q+2)))

theorem actual_density(q:ℕ)(s t U V S T:ℂ):
 density22 q s (t-q) U V S T=
 (2/(q.factorial:ℂ))*mon22 q s t U V*commonGamma22 q s t*amp q s t:=by
 rw [literal_22pp_density,gamma22_align]
 unfold baseMon mon22 baseDen amp
 rw [show (t-(q:ℂ))/2-2=(t-q-4)/2 by ring,
     show t-(q:ℂ)-2=t-(q+2) by ring,
     show s+(t-(q:ℂ))-2= -(2*(q+2)-s-t-(q+2)) by ring]
 simp only [mul_neg,div_neg,div_eq_mul_inv,mul_inv_rev,inv_neg]
 ring

lemma ab(q:ℕ):0<a q∧0<b q∧b q+1=a q:=by
 unfold a b p
 constructor
 · positivity
 constructor
 · positivity
 · ring

theorem actual_crossed(q:ℕ)(y:ℝ):
 crossed q (2*(p q:ℂ)) (line y)=pair (a q) (a q) y ^ 2:=by
 unfold crossed line pair a p
 push_cast
 rw [show ((q:ℂ)+4-2*freq y)/2=(q+2+2)/2-freq y by ring,
   show (2*(q+2)+2*freq y-q)/2=(q+2+2)/2+freq y by ring]
 ring

theorem actual_amp(q:ℕ)(y:ℝ):
 amp q (2*(p q:ℂ)) (line y)=
 1/(8*((p q:ℂ)-1)*((b q:ℂ)+freq y)*((b q:ℂ)-freq y)):=by
 simp only [amp,line,b,p]
 push_cast
 congr 1
 ring

theorem actual_gamma_cancel(q:ℕ)(y:ℝ):
 crossed q (2*(p q:ℂ)) (line y)*amp q (2*(p q:ℂ)) (line y)=
 pair (a q) (a q) y*pair (b q) (b q) y/(8*((p q:ℂ)-1)):=by
 obtain ⟨A,B,H⟩:=ab q
 rw [actual_crossed,actual_amp,pow_two]
 have T:=shift_pair B B y
 rw [H] at T
 nth_rw 2 [T]
 have c:8*((p q:ℂ)-1)≠0:=by
   apply mul_ne_zero (by norm_num)
   intro E
   have F:=congrArg Complex.re E
   simp [p] at F
   linarith [Nat.cast_nonneg (α:=ℝ) q]
 exact cancel_pair _ _ _ _ _ (plus_ne (b q) B y) (minus_ne (b q) B y) c

def exactValue(q:ℕ):ℝ:=
 (Real.Gamma (p q+2)*Real.Gamma (p q)*Real.Gamma (p q+1)^2)/
 (8*(p q-1)*Real.Gamma (2*p q+2))

theorem actual_all_shell_integral(q:ℕ):
 (∫y,crossed q (2*(p q:ℂ)) (line y)*amp q (2*(p q:ℂ)) (line y))=(exactValue q:ℂ):=by
 obtain ⟨A,B,H⟩:=ab q
 simp_rw [actual_gamma_cancel]
 rw [integral_div,barnes A A B B]
 unfold four exactValue
 push_cast
 rw [show a q+a q=p q+2 by unfold a;ring,
   show b q+b q=p q by unfold b;ring,
   show b q+a q=p q+1 by unfold a b;ring,
   show (p q+1)+(p q+1)=2*p q+2 by ring]
 simp only [div_eq_mul_inv,mul_inv_rev]
 ring

#print axioms actual_density
#print axioms actual_gamma_cancel
#print axioms actual_all_shell_integral
end AdS5CFT4.Protected.HiddenTen.PairShell
