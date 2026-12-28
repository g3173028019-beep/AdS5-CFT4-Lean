import AdS5CFT4.SUSY.ExchangeTwistFour
import AdS5CFT4.SUSY.AllChargeStringSquare

/-! # Scalar Barnes integral on the first logarithmic 22pp shell
The off-diagonal tree for arbitrary p=r+2 first develops a double
s-pole at s=2p. At V=1 consider an honest vertical t' = r−2freq y;
its two crossed Γ arguments have positive real parts 2 and r+2.
Comparing the SG denominator with the R⁴ contact shifts one copy of
each Γ down by one, all still in the positive domain. Evaluate both
integrals by four Γ factors of the true Barnes first lemma. -/
open Real MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.ChargeEdge
open ExchangeLC Hahn StringTowers StrongIntegrated BetaContour AdS4CFT3.MellinContactDoubleFourier

def four (a b c d:ℝ):=Gamma (a+b)*Gamma (c+d)*Gamma (c+b)*Gamma (d+a)/Gamma ((c+b)+(d+a))

theorem barnes {a b c d:ℝ}(A:0<a)(B:0<b)(C:0<c)(D:0<d):
    (∫y,pair a b y*pair c d y)=(four a b c d:ℂ):=by
  have H:=glue4 A B C D 0
  unfold mixed4 at H;simp only [phase,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul,add_zero] at H
  simp_rw [combine] at H
  rw [integral_profile (add_pos C B) (add_pos D A)] at H
  rw [H];unfold four;push_cast;ring

/-- Set t' to r−2ξ in the original correlator; u'=−t' on this shell. -/
def line (r:ℕ)(y:ℝ):ℂ:=(r:ℂ)-2*freq y
def numer (r:ℕ):ℝ:=4*(r+2:ℝ)/TwistFour.fac r
def amp (r:ℕ)(s t:ℂ):=(numer r:ℂ)/((s-2)*(t-(r+2))*((2*r+4-s-t)-(r+2)))
def exchange (r:ℕ):ℂ:=∫y,(pair 2 (r+2) y)^2*amp r (4+2*r) (line r y)
def contact (r:ℕ):ℂ:=∫y,(pair 2 (r+2) y)^2*(vertex r:ℂ)

theorem shift_pair {a b:ℝ}(A:0<a)(B:0<b)(y:ℝ):
    pair (a+1) (b+1) y=(((a:ℂ)+freq y)*((b:ℂ)-freq y))*pair a b y:=by
  have m:((a:ℂ)+freq y)≠0:=fun e↦by have H:=congrArg Complex.re e;simp [freq] at H;linarith
  have n:((b:ℂ)-freq y)≠0:=fun e↦by have H:=congrArg Complex.re e;simp [freq] at H;linarith
  unfold pair;push_cast
  rw [show (a:ℂ)+1+freq y=(a+freq y)+1 by ring,show (b:ℂ)+1-freq y=(b-freq y)+1 by ring,
    Complex.Gamma_add_one _ m,Complex.Gamma_add_one _ n];ring

theorem local_kernel (r:ℕ)(y:ℝ):
    (pair 2 (r+2) y)^2*amp r (4+2*r) (line r y)=
    (numer r/(8*((r:ℂ)+1)))*(pair 2 (r+2) y*pair 1 (r+1) y):=by
  have I:=shift_pair (a:=1) (b:=(r:ℝ)+1) (by norm_num) (by positivity) y
  norm_num only [show (1:ℝ)+1=2 by norm_num,Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_natCast] at I
  rw [show (r:ℝ)+1+1=r+2 by ring] at I
  have nz1:(1:ℂ)+freq y≠0:=fun e↦by have H:=congrArg Complex.re e;simp [freq] at H
  have nz2:((r:ℂ)+1)-freq y≠0:=fun e↦by
    have H:=congrArg Complex.re e;simp [freq] at H;exact (by positivity:(0:ℝ)<(r:ℝ)+1).ne' H
  unfold amp line;rw [show (4+2*(r:ℂ)-2)*(r-2*freq y-(r+2))*((2*r+4-(4+2*r)-(r-2*freq y))-(r+2))=
    8*(r+1)*(1+freq y)*(r+1-freq y) by ring,I]
  field_simp [nz1,nz2] <;>ring

theorem integrals (r:ℕ):
    exchange r=(numer r/(8*((r:ℂ)+1)))*(four 2 (r+2) 1 (r+1):ℂ) ∧
    contact r=(vertex r:ℂ)*(four 2 (r+2) 2 (r+2):ℂ):=by
  unfold exchange contact;simp_rw [local_kernel,show ∀ z:ℂ,z^2*(vertex r:ℂ)=(vertex r:ℂ)*(z*z) by intro z;ring]
  rw [integral_const_mul,integral_const_mul,barnes (by norm_num) (by positivity) (by norm_num) (by positivity),
    barnes (by norm_num) (by positivity) (by norm_num) (by positivity)]
  exact ⟨rfl,rfl⟩

#print axioms integrals
end AdS5CFT4.SUSY.ChargeEdge
