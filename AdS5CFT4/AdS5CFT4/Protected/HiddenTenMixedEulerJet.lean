import AdS5CFT4.Protected.HiddenTen3333Barnes
import AdS5CFT4.SUSY.HahnEulerWave
/-! A genuine unequal Beta Fourier gluing integral for the 3333
first-shell descendants. The individual Γ exponents can be
half-integral on the separating vertical line; the two summed
Euler exponents and denominator order are positive integers.
This identity does not shift that line across any physical pole. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.ThreeRow
open Complex MeasureTheory FourierTransform
open scoped FourierTransform
open AdS5CFT4.SUSY.BetaContour AdS5CFT4.SUSY.Hahn AdS5CFT4.SUSY.StrongIntegrated
open AdS4CFT3.MellinContactDoubleFourier

def denom(V x:ℝ):ℝ:=1-(1-V)*Real.sigmoid x
def unequalEuler(i j n:ℕ)(V x:ℝ):ℝ:=density i j x/denom V x^n

lemma denom_pos{V:ℝ}(v:0<V)(x:ℝ):0<denom V x:=by
 have H:=Real.sigmoid_lt_one x
 have J:=mul_pos v (Real.sigmoid_pos x)
 unfold denom;linarith

lemma shifted_sigmoids{V:ℝ}(v:0<V)(x:ℝ):
 Real.sigmoid (x+Real.log V)=V*Real.sigmoid x/denom V x ∧
 1-Real.sigmoid (x+Real.log V)=(1-Real.sigmoid x)/denom V x:=by
 rw [sigmoid_shift,Real.exp_log v]
 change V*Real.sigmoid x/denom V x=V*Real.sigmoid x/denom V x ∧
 1-V*Real.sigmoid x/denom V x=(1-Real.sigmoid x)/denom V x
 refine ⟨rfl,?_⟩
 field_simp [(denom_pos v x).ne'];unfold denom;ring

theorem unequal_moved (a b c d:ℝ)(i j n:ℕ)
 (I:c+b=(i:ℝ))(J:d+a=(j:ℝ))(N:a+b=(n:ℝ)){V:ℝ}(v:0<V)(x:ℝ):
 profile c d x*profile b a (x+Real.log V)=
   Complex.exp ((b*Real.log V:ℝ):ℂ)*(unequalEuler i j n V x:ℝ):=by
 have s:0<Real.sigmoid x:=Real.sigmoid_pos _
 have t:0<1-Real.sigmoid x:=sub_pos.mpr (Real.sigmoid_lt_one _)
 have D:=denom_pos v x
 obtain ⟨S,T⟩:=shifted_sigmoids v x
 have E:profile c d x*profile b a (x+Real.log V)=
  Complex.exp ((b*Real.log V:ℝ):ℂ)*profile i j x*
   (Complex.exp ((Real.log (denom V x):ℂ)*(n:ℂ)))⁻¹:=by
   unfold profile L X Y
   rw [T,S,Real.log_div (mul_pos v s).ne' D.ne',Real.log_mul v.ne' s.ne',
       Real.log_div t.ne' D.ne',←Complex.exp_add,←Complex.exp_neg]
   rw [←Complex.exp_add,←Complex.exp_add]
   have I':(c:ℂ)+(b:ℂ)=i:=by exact_mod_cast I
   have J':(d:ℂ)+(a:ℂ)=j:=by exact_mod_cast J
   have N':(a:ℂ)+(b:ℂ)=n:=by exact_mod_cast N
   congr 1
   push_cast
   linear_combination ((Real.log (Real.sigmoid x):ℂ))*I'+
     ((Real.log (1-Real.sigmoid x):ℂ))*J'-
     ((Real.log (denom V x):ℂ))*N'
 rw [E,nat_profile,log_power D]
 unfold unequalEuler
 push_cast
 ring

def mixed4(a b c d v:ℝ):ℂ:=∫y,phase y v*pair a b y*pair c d y
theorem actual_mixed_glue{a b c d:ℝ}(A:0<a)(B:0<b)(C:0<c)(D:0<d)(v:ℝ):
 mixed4 a b c d v=(Real.Gamma (a+b):ℂ)*(Real.Gamma (c+d):ℂ)*
  ∫x,profile c d x*profile b a (x+v):=by
 have H:=translated (modF a b v) (profile c d) (mod_cont A B v) (cp _ _) (mod_int A B v) (ip C D) 0
 simp only [add_zero,phase,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul] at H
 simp_rw [mod_transform A B] at H
 unfold mixed4
 calc _=(Real.Gamma (a+b):ℂ)*(Real.Gamma (c+d):ℂ)*
          ∫y,modF a b v y*𝓕 (profile c d) y:=by
            rw [←integral_const_mul]
            apply integral_congr_ae
            filter_upwards with y
            rw [pair_ft A B,pair_ft C D]
            unfold modF
            ring
      _=_:=by rw [H]
 
theorem unequal_glued(a b c d:ℝ)(A:0<a)(B:0<b)(C:0<c)(D:0<d)
 (i j n:ℕ)(I:c+b=(i:ℝ))(J:d+a=(j:ℝ))(N:a+b=(n:ℝ)){V:ℝ}(v:0<V):
 Complex.exp ((-b*Real.log V:ℝ):ℂ)*mixed4 a b c d (Real.log V)=
  ((Real.Gamma (a+b)*Real.Gamma (c+d)*(∫x,unequalEuler i j n V x):ℝ):ℂ):=by
 rw [actual_mixed_glue A B C D]
 simp_rw [unequal_moved a b c d i j n I J N v]
 rw [integral_const_mul,integral_complex_ofReal]
 push_cast
 have H:Complex.exp ((-b*Real.log V:ℝ):ℂ)*Complex.exp ((b*Real.log V:ℝ):ℂ)=1:=by
   rw [←Complex.exp_add,show (((-b*Real.log V:ℝ):ℂ)+((b*Real.log V:ℝ):ℂ))=0 by push_cast;ring,Complex.exp_zero]
 push_cast at H
 linear_combination ((Real.Gamma (a+b):ℂ)*(Real.Gamma (c+d):ℂ)*(∫x,unequalEuler i j n V x:ℝ))*H

#print axioms unequal_moved
#print axioms unequal_glued
end AdS5CFT4.Protected.HiddenTen.ThreeRow
