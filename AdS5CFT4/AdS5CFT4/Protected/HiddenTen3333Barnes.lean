import AdS5CFT4.Protected.HiddenTenMellinShift
import AdS5CFT4.SUSY.HahnResidue

/-! Independent spin-zero singlet first logarithmic row of 3333.
The previously checked hidden generating coefficient lives in
CHT variables S=1/σ,T=τ/σ; the ordinary reduced R-polynomial is
A+τ B+σ C. The degree-one SU4 harmonics are proportional to
1,σ−τ,σ+τ−1/3, so the constant singlet coefficient is A+(B+C)/6.
Use the actual four-Gamma Barnes integral at V=1, with strictly
positive arguments after each explicit shift. No Mellin contour
deformation or higher-twist extraction is asserted. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.ThreeRow
open Complex MeasureTheory Filter FourierTransform
open scoped FourierTransform
open AdS5CFT4.SUSY AdS5CFT4.SUSY.BetaContour AdS5CFT4.SUSY.StrongIntegrated
open AdS4CFT3.MellinContactDoubleFourier
open AdS5CFT4.SUSY.Hahn

def u(s t:ℂ):ℂ:=8-s-t
def A(s t:ℂ):ℂ:=1/((s-2)*(t-4)*(u s t-4))
def B(s t:ℂ):ℂ:=1/((s-4)*(t-2)*(u s t-4))
def ampC(s t:ℂ):ℂ:=1/((s-4)*(t-4)*(u s t-2))
def singlet(s t:ℂ):ℂ:=A s t+(B s t+ampC s t)/6
def line(y:ℝ):ℂ:=1+2*freq y
def base(y:ℝ):ℂ:=(pair (5/2) (5/2) y)^2

lemma physical_R(s t σ τ:ℂ)(h:σ≠0):
 (1/(σ⁻¹))*rz33 s t σ⁻¹ (τ/σ)=A s t+τ*B s t+σ*ampC s t:=by
 unfold rz33 A B ampC u rzU33
 rw [one_div,inv_inv]
 field_simp [h]

lemma singlet_project(s t σ τ:ℂ):
 A s t+τ*B s t+σ*ampC s t=
 singlet s t+(ampC s t-B s t)/2*(σ-τ)+(B s t+ampC s t)/2*(σ+τ-1/3):=by
 unfold singlet
 ring

lemma plus_ne(a:ℝ)(h:0<a)(y:ℝ):(a:ℂ)+freq y≠0:=by
 intro E;have R:=congrArg Complex.re E;simp [freq] at R;linarith
lemma minus_ne(a:ℝ)(h:0<a)(y:ℝ):(a:ℂ)-freq y≠0:=by
 intro E;have R:=congrArg Complex.re E;simp [freq] at R;linarith

lemma actual_t_gamma(y:ℝ):
 Gamma (3-line y/2)^2*Gamma ((6+line y-2)/2)^2=base y:=by
 unfold line base pair
 rw [show 3-(1+2*freq y)/2=(5/2:ℂ)-freq y by ring,
     show (6+(1+2*freq y)-2)/2=(5/2:ℂ)+freq y by ring]
 norm_num
 ring

lemma rational_A(y:ℝ):A 6 (line y)=1/(16*((3/2:ℂ)+freq y)*((3/2:ℂ)-freq y)):=by
 unfold A u line
 congr 1
 ring
lemma rational_B(y:ℝ):B 6 (line y)=1/(8*((3/2:ℂ)+freq y)*((1/2:ℂ)-freq y)):=by
 unfold B u line
 congr 1
 ring
lemma rational_C(y:ℝ):ampC 6 (line y)=1/(8*((1/2:ℂ)+freq y)*((3/2:ℂ)-freq y)):=by
 unfold ampC u line
 congr 1
 ring

def core(y:ℝ):ℂ:=pair (5/2) (5/2) y*pair (3/2) (3/2) y
def lowerB(y:ℝ):ℂ:=pair (5/2) (5/2) y*pair (3/2) (1/2) y
def lowerC(y:ℝ):ℂ:=pair (5/2) (5/2) y*pair (1/2) (3/2) y


/- The light-cone lanes previously derived these real Fourier glue
lemmas. Reuse the small existing Hahn/Beta Fourier dependency, rather
than rebuilding the full older twist-six/one-loop proof closure. -/
lemma shift_pair {a b:ℝ}(A:0<a)(B:0<b)(y:ℝ):
 pair (a+1) (b+1) y=(((a:ℂ)+freq y)*((b:ℂ)-freq y))*pair a b y:=by
 rw [(shifted (a:=a+1) (b:=b) (by linarith) B y).2,(shifted A B y).1]
 ring

def four(a b c d:ℝ):ℝ:=Real.Gamma (a+b)*Real.Gamma (c+d)*Real.Gamma (c+b)*Real.Gamma (d+a)/Real.Gamma ((c+b)+(d+a))
theorem barnes {a b c d:ℝ}(A:0<a)(B:0<b)(C:0<c)(D:0<d):
 (∫y,pair a b y*pair c d y)=(four a b c d:ℂ):=by
 have H:=translated (modF a b 0) (profile c d) (mod_cont A B 0) (cp _ _) (mod_int A B 0) (ip C D) 0
 simp only [add_zero,phase,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul] at H
 simp_rw [mod_transform A B,add_zero,combine] at H
 calc _=(Real.Gamma (a+b):ℂ)*(Real.Gamma (c+d):ℂ)*∫y,modF a b 0 y*𝓕 (profile c d) y:=by
       rw [←integral_const_mul]
       apply integral_congr_ae
       filter_upwards with y
       rw [pair_ft A B,pair_ft C D]
       simp [modF,phase]
       ring
      _=_:=by
       rw [H,integral_profile (add_pos C B) (add_pos D A)]
       unfold four
       push_cast
       ring

theorem pair_product_int {a b c d:ℝ}(A:0<a)(B:0<b)(C:0<c)(D:0<d)(v:ℝ):
 Integrable (fun y=>phase y v*pair a b y*pair c d y):=by
 let K:=‖(Real.Gamma (c+d):ℂ)‖*(∫t,‖profile c d t‖)
 have E(y:ℝ):‖pair c d y‖≤K:=by
  rw [pair_ft C D,norm_mul]
  exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)
 apply ((pair_int A B).norm.mul_const K).mono' (Continuous.aestronglyMeasurable
  (((by unfold phase;fun_prop:Continuous (fun y:ℝ=>phase y v)).mul (pair_cont A B)).mul (pair_cont C D)))
 filter_upwards with y
 change ‖phase y v*pair a b y*pair c d y‖≤‖pair a b y‖*K
 rw [norm_mul,norm_mul,phase_norm,one_mul]
 exact mul_le_mul_of_nonneg_left (E _) (norm_nonneg _)

lemma cancel_pair (p r a b c:ℂ)(A:a≠0)(B:b≠0)(C:c≠0):
 p*(a*b*r)*(1/(c*a*b))=p*r/c:=by field_simp [A,B,C] <;>ring

lemma cancel_pair_add (p r t a b c:ℂ)(A:a≠0)(B:b≠0)(C:c≠0):
 p*(a*b*(r+t))*(1/(c*a*b))=(p*r+p*t)/c:=by
 rw [cancel_pair p (r+t) a b c A B C,mul_add]

lemma measured_A(y:ℝ):base y*A 6 (line y)=core y/16:=by
 rw [rational_A]
 unfold base core
 have E:=shift_pair (a:=3/2) (b:=3/2) (by norm_num) (by norm_num) y
 norm_num at E
 -- Shift exactly one pair, retaining the other original pair.
 rw [pow_two]
 nth_rw 2 [E]
 apply cancel_pair
 · intro E;have H:=congrArg Complex.re E;norm_num [freq,Complex.div_re,Complex.normSq_apply] at H
 · intro E;have H:=congrArg Complex.re E;norm_num [freq,Complex.div_re,Complex.normSq_apply] at H
 · norm_num

lemma measured_B(y:ℝ):base y*B 6 (line y)=(core y+lowerB y)/8:=by
 rw [rational_B]
 unfold base core lowerB
 have E:=AdS5CFT4.SUSY.Hahn.shifted (a:=3/2) (b:=3/2) (by norm_num) (by norm_num) y
 have F:=AdS5CFT4.SUSY.Hahn.shifted (a:=3/2) (b:=1/2) (by norm_num) (by norm_num) y
 norm_num at E F
 rw [pow_two]
 have G:pair (5/2) (5/2) y=((3/2:ℂ)+freq y)*((1/2:ℂ)-freq y)*
   (pair (3/2) (3/2) y+pair (3/2) (1/2) y):=by
  have D:=shift_pair (a:=3/2) (b:=3/2) (by norm_num) (by norm_num) y
  norm_num at D
  rw [D]
  linear_combination ((3/2:ℂ)+freq y)*(F.2)
 nth_rw 2 [G]
 apply cancel_pair_add
 · intro E;have H:=congrArg Complex.re E;norm_num [freq,Complex.div_re,Complex.normSq_apply] at H
 · intro E;have H:=congrArg Complex.re E;norm_num [freq,Complex.div_re,Complex.normSq_apply] at H
 · norm_num

lemma measured_C(y:ℝ):base y*ampC 6 (line y)=(core y+lowerC y)/8:=by
 rw [rational_C]
 unfold base core lowerC
 have E:=AdS5CFT4.SUSY.Hahn.shifted (a:=3/2) (b:=3/2) (by norm_num) (by norm_num) y
 have F:=AdS5CFT4.SUSY.Hahn.shifted (a:=1/2) (b:=3/2) (by norm_num) (by norm_num) y
 norm_num at E F
 rw [pow_two]
 have G:pair (5/2) (5/2) y=((1/2:ℂ)+freq y)*((3/2:ℂ)-freq y)*
   (pair (3/2) (3/2) y+pair (1/2) (3/2) y):=by
  have D:=shift_pair (a:=3/2) (b:=3/2) (by norm_num) (by norm_num) y
  norm_num at D
  rw [D]
  linear_combination ((3/2:ℂ)-freq y)*(F.1)
 nth_rw 2 [G]
 apply cancel_pair_add
 · intro E;have H:=congrArg Complex.re E;norm_num [freq,Complex.div_re,Complex.normSq_apply] at H
 · intro E;have H:=congrArg Complex.re E;norm_num [freq,Complex.div_re,Complex.normSq_apply] at H
 · norm_num



lemma core_int:Integrable core:=by
 change Integrable (fun y=>pair (5/2) (5/2) y*pair (3/2) (3/2) y)
 simpa [phase] using (pair_product_int (a:=5/2) (b:=5/2) (c:=3/2) (d:=3/2)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0)
lemma lowerB_int:Integrable lowerB:=by
 change Integrable (fun y=>pair (5/2) (5/2) y*pair (3/2) (1/2) y)
 simpa [phase] using (pair_product_int (a:=5/2) (b:=5/2) (c:=3/2) (d:=1/2)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0)
lemma lowerC_int:Integrable lowerC:=by
 change Integrable (fun y=>pair (5/2) (5/2) y*pair (1/2) (3/2) y)
 simpa [phase] using (pair_product_int (a:=5/2) (b:=5/2) (c:=1/2) (d:=3/2)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0)

lemma gf(n:ℕ):Real.Gamma ((n+1:ℕ):ℝ)=n.factorial:=by
 rw [Nat.cast_succ,Real.Gamma_nat_eq_factorial]

theorem core_value:(∫y,core y)=12/35:=by
 unfold core
 rw [barnes (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
 unfold four
 norm_num [show Real.Gamma (5:ℝ)=24 by rw [show (5:ℝ)=((4:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial],
    show Real.Gamma (3:ℝ)=2 by rw [show (3:ℝ)=((2:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial],
    show Real.Gamma (4:ℝ)=6 by rw [show (4:ℝ)=((3:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial],
    show Real.Gamma (8:ℝ)=5040 by rw [show (8:ℝ)=((7:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial]]

theorem lowerB_value:(∫y,lowerB y)=2/5:=by
 unfold lowerB
 rw [barnes (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
 unfold four
 norm_num [show Real.Gamma (5:ℝ)=24 by rw [show (5:ℝ)=((4:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial],
    show Real.Gamma (2:ℝ)=1 by rw [show (2:ℝ)=((1:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial],
    show Real.Gamma (3:ℝ)=2 by rw [show (3:ℝ)=((2:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial],
    show Real.Gamma (4:ℝ)=6 by rw [show (4:ℝ)=((3:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial],
    show Real.Gamma (7:ℝ)=720 by rw [show (7:ℝ)=((6:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial]]
theorem lowerC_value:(∫y,lowerC y)=2/5:=by
 unfold lowerC
 rw [barnes (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
 unfold four
 norm_num [show Real.Gamma (5:ℝ)=24 by rw [show (5:ℝ)=((4:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial],
    show Real.Gamma (2:ℝ)=1 by rw [show (2:ℝ)=((1:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial],
    show Real.Gamma (3:ℝ)=2 by rw [show (3:ℝ)=((2:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial],
    show Real.Gamma (4:ℝ)=6 by rw [show (4:ℝ)=((3:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial],
    show Real.Gamma (7:ℝ)=720 by rw [show (7:ℝ)=((6:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial];norm_num [Nat.factorial]]

/-- Actual separated t-contour integral of the sum of all singlet
pieces, with no assumed value from the CFT mixing matrix. -/
theorem singlet_integral:
 (∫y,base y*singlet 6 (line y))=11/210:=by
 have E(y:ℝ):base y*singlet 6 (line y)=5*core y/48+(lowerB y+lowerC y)/48:=by
  unfold singlet
  rw [mul_add,←mul_div_assoc,mul_add,measured_A,measured_B,measured_C]
  ring
 simp_rw [E]
 have H:Integrable (fun y=>5*core y/48):=(core_int.const_mul _).div_const _
 have J:Integrable (fun y=>(lowerB y+lowerC y)/48):=(lowerB_int.add lowerC_int).div_const _
 rw [integral_add H J,integral_div,integral_div,
     integral_add lowerB_int lowerC_int,integral_const_mul,core_value,lowerB_value,lowerC_value]
 norm_num

#print axioms physical_R
#print axioms actual_t_gamma
#print axioms singlet_integral
end AdS5CFT4.Protected.HiddenTen.ThreeRow
