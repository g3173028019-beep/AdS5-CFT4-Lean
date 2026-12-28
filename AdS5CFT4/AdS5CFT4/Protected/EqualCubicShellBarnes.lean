import AdS5CFT4.Protected.HiddenTen3333Barnes
noncomputable section
namespace AdS5CFT4.Protected.EqualCubicShell
open Complex MeasureTheory
open AdS5CFT4.SUSY.BetaContour AdS5CFT4.SUSY.Hahn AdS5CFT4.SUSY.StrongIntegrated
open AdS5CFT4.Protected.HiddenTen.ThreeRow (four barnes plus_ne minus_ne pair_product_int)
open AdS4CFT3.MellinContactDoubleFourier (phase)
def a(d:ℝ):ℝ:=d/2
def base(d y:ℝ):ℂ:=pair (a d) (a d) y^2
def zPlus(d y:ℝ):ℂ:=(a d:ℂ)-1+freq y
def zMinus(d y:ℝ):ℂ:=(a d:ℂ)-1-freq y
/-- Original shifted δ12=0 shell: minus the sum of inverse δij−1 poles. -/
def shell(d y:ℝ):ℂ:=base d y*(1-(zPlus d y)⁻¹-(zMinus d y)⁻¹)
def i0(d:ℝ):ℝ:=Real.Gamma d^4/Real.Gamma (2*d)
def it(d:ℝ):ℝ:=Real.Gamma (d-1)^2*Real.Gamma d^2/Real.Gamma (2*d-1)
lemma a_big{d:ℝ}(hd:3≤d):0<a d-1:=by unfold a;linarith
lemma cancel_plus{d:ℝ}(hd:3≤d)(y:ℝ):base d y*(zPlus d y)⁻¹=pair (a d) (a d) y*pair (a d-1) (a d) y:=by
 have A:=a_big hd
 have B:0<a d:=by linarith
 have H:pair (a d) (a d) y=zPlus d y*pair (a d-1) (a d) y:=by
   have T:=(shifted A B y).1
   rw [show a d-1+1=a d by ring] at T
   simpa [zPlus] using T
 have nz:zPlus d y≠0:=by simpa [zPlus] using plus_ne (a d-1) A y
 unfold base
 calc _=(pair (a d) (a d) y*(zPlus d y*pair (a d-1) (a d) y))*(zPlus d y)⁻¹:=by rw [←H,pow_two]
      _=_:=by field_simp [nz]
lemma cancel_minus{d:ℝ}(hd:3≤d)(y:ℝ):base d y*(zMinus d y)⁻¹=pair (a d) (a d) y*pair (a d) (a d-1) y:=by
 have A:=a_big hd
 have B:0<a d:=by linarith
 have H:pair (a d) (a d) y=zMinus d y*pair (a d) (a d-1) y:=by
   have T:=(shifted B A y).2
   rw [show a d-1+1=a d by ring] at T
   simpa [zMinus] using T
 have nz:zMinus d y≠0:=by simpa [zMinus] using minus_ne (a d-1) A y
 unfold base
 calc _=(pair (a d) (a d) y*(zMinus d y*pair (a d) (a d-1) y))*(zMinus d y)⁻¹:=by rw [←H,pow_two]
      _=_:=by field_simp [nz]
theorem actual_barnes_values{d:ℝ}(hd:3≤d):
 (∫y,base d y)=(i0 d:ℂ) ∧
 (∫y,pair (a d) (a d) y*pair (a d-1) (a d) y)=(it d:ℂ) ∧
 (∫y,pair (a d) (a d) y*pair (a d) (a d-1) y)=(it d:ℂ):=by
 have A:=a_big hd
 have B:0<a d:=by linarith
 have E:a d+a d=d:=by unfold a;ring
 have F:a d-1+a d=d-1:=by unfold a;ring
 have G:a d+(a d-1)=d-1:=by unfold a;ring
 constructor
 · simp only [base,pow_two];rw [barnes B B B B]
   unfold four i0;rw [E,show d+d=2*d by ring];push_cast;ring
 constructor
 · rw [barnes B B A B];unfold four it;rw [E,F,show (d-1)+d=2*d-1 by ring];push_cast;ring
 · rw [barnes B B B A];unfold four it;rw [E,G,F,show d+(d-1)=2*d-1 by ring];push_cast;ring
lemma ratio{d:ℝ}(hd:3≤d):it d=i0 d*((2*d-1)/(d-1)^2):=by
 have h:0<d-1:=by linarith
 have k:0<2*d-1:=by linarith
 unfold it i0
 rw [show Real.Gamma d=(d-1)*Real.Gamma (d-1) by convert Real.Gamma_add_one h.ne' using 1 <;>congr 1 <;>ring,
     show Real.Gamma (2*d)=(2*d-1)*Real.Gamma (2*d-1) by convert Real.Gamma_add_one k.ne' using 1 <;>congr 1 <;>ring]
 simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
 field_simp [h.ne',k.ne',(Real.Gamma_pos_of_pos h).ne',(Real.Gamma_pos_of_pos k).ne'] <;>ring_nf
 rw [show d*Real.Gamma (-1+d*2)*2-Real.Gamma (-1+d*2)=(2*d-1)*Real.Gamma (-1+d*2) by ring,mul_inv_rev]
 have H:Real.Gamma (-1+d*2)≠0:=(Real.Gamma_pos_of_pos (by linarith:0< -1+d*2)).ne'
 field_simp [k.ne',H] <;>ring_nf
 field_simp [show (-1+d*2)≠0 by linarith] <;>ring
theorem actual_shell_integral{d:ℝ}(hd:3≤d):
 (∫y,shell d y)=(i0 d:ℂ)*(1-2*((2*d-1)/(d-1)^2:ℝ)):=by
 have A:=a_big hd
 have B:0<a d:=by linarith
 have C:Integrable (base d):=by
  have EC:base d=(fun y:ℝ=>pair (a d) (a d) y*pair (a d) (a d) y):=by funext y;rw [base,pow_two]
  rw [EC];simpa [phase] using pair_product_int B B B B 0
 have D:Integrable (fun y=>pair (a d) (a d) y*pair (a d-1) (a d) y):=by simpa [phase] using pair_product_int B B A B 0
 have F:Integrable (fun y=>pair (a d) (a d) y*pair (a d) (a d-1) y):=by simpa [phase] using pair_product_int B B B A 0
 have H(y:ℝ):shell d y=base d y-pair (a d) (a d) y*pair (a d-1) (a d) y-pair (a d) (a d) y*pair (a d) (a d-1) y:=by
   unfold shell;rw [mul_sub,mul_sub,mul_one,cancel_plus hd,cancel_minus hd]
 have HE:shell d=(base d-(fun y:ℝ=>pair (a d) (a d) y*pair (a d-1) (a d) y))-(fun y:ℝ=>pair (a d) (a d) y*pair (a d) (a d-1) y):=by funext y;exact H y
 rw [HE]
 change (∫y:ℝ, (base d-(fun y:ℝ=>pair (a d) (a d) y*pair (a d-1) (a d) y)) y - (pair (a d) (a d) y*pair (a d) (a d-1) y)) = _
 rw [integral_sub (C.sub D) F]
 change (∫y:ℝ, base d y - pair (a d) (a d) y*pair (a d-1) (a d) y) - (∫y:ℝ,pair (a d) (a d) y*pair (a d) (a d-1) y)=_
 rw [integral_sub C D,(actual_barnes_values hd).1,(actual_barnes_values hd).2.1,(actual_barnes_values hd).2.2,ratio hd];push_cast;ring
#print axioms actual_barnes_values
#print axioms actual_shell_integral
end AdS5CFT4.Protected.EqualCubicShell
