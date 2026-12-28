import AdS5CFT4.Gauge.LensScalarZeta
import Mathlib.Analysis.PSeries
/-! Absolutely convergent high-s side of the same spectral zeta. This
bridges the actual scalar state count to ordinary positive Hurwitz series;
the meromorphic continuation/special values are invoked, not reproven. -/
noncomputable section
namespace AdS5CFT4.Gauge.LensScalar
open Real
open scoped BigOperators
def hurwitzSeries(x z:ℝ):ℝ:=∑' n:ℕ,1/((n:ℝ)+x)^z
def rawShell(p s z:ℝ)(n:ℕ):ℝ:=
    ((n:ℝ)+1)*(p*n+2*s+1)/(p*n+2*s+1)^z
def reweighted(p s z:ℝ)(n:ℕ):ℝ:=
    p^(1-z)*(1/((n:ℝ)+(2*s+1)/p)^(z-2))+
    (p-(2*s+1))*p^(-z)*(1/((n:ℝ)+(2*s+1)/p)^(z-1))
theorem actual_series_term {p s:ℝ}(pp:0<p)(sp:0≤s)(z:ℝ)(n:ℕ):
    rawShell p s z n=reweighted p s z n:=by
  let x:ℝ:=n+(2*s+1)/p
  have X:0<x:=by dsimp [x];positivity
  have h:p*(n:ℝ)+2*s+1=p*x:=by dsimp [x];field_simp [pp.ne'];ring
  have N:(n:ℝ)+1=x+(p-(2*s+1))/p:=by dsimp [x];field_simp [pp.ne'];ring
  unfold rawShell reweighted
  change _=p^(1-z)*(1/x^(z-2))+(p-(2*s+1))*p^(-z)*(1/x^(z-1))
  rw [h,N,mul_rpow pp.le X.le,rpow_sub pp,rpow_sub X,rpow_sub X,rpow_neg pp.le]
  rw [rpow_one,rpow_one,rpow_ofNat]
  have P:0<p^z:=rpow_pos_of_pos pp _
  have Q:0<x^z:=rpow_pos_of_pos X _
  field_simp [pp.ne',X.ne',P.ne',Q.ne'] <;>ring
theorem summable_hurwitz {x z:ℝ}(xp:0<x)(z1:1<z):
    Summable (fun n:ℕ=>1/((n:ℝ)+x)^z):=by
  have H:Summable (fun n:ℕ=>1/|(n:ℝ)+x|^z):=(summable_one_div_nat_add_rpow x z).mpr z1
  exact H.congr (fun n=>by rw [abs_of_pos (by positivity)])
theorem actual_spectral_hurwitz {p s z:ℝ}(pp:0<p)(sp:0≤s)(zp:3<z):
    Summable (rawShell p s z)∧
    (∑' n:ℕ,rawShell p s z n)=
      p^(1-z)*hurwitzSeries ((2*s+1)/p) (z-2)+
      (p-(2*s+1))*p^(-z)*hurwitzSeries ((2*s+1)/p) (z-1):=by
  have X:0<(2*s+1)/p:=by positivity
  have A:= (summable_hurwitz X (show 1<z-2 by linarith)).mul_left (p^(1-z))
  have B:= (summable_hurwitz X (show 1<z-1 by linarith)).mul_left ((p-(2*s+1))*p^(-z))
  constructor
  · exact (A.add B).congr (fun n=>(actual_series_term pp sp z n).symm)
  · calc
      _=∑' n:ℕ,reweighted p s z n:=tsum_congr (actual_series_term pp sp z)
      _=_:=by unfold reweighted hurwitzSeries;rw [A.tsum_add B,tsum_mul_left,tsum_mul_left]
theorem continuation_value {p:ℝ}(pp:0<p)(s:ℝ):
    p^(1-(-1:ℝ))*(-B4 ((2*s+1)/p)/4)+
      (p-(2*s+1))*p^(-(-1:ℝ))*(-B3 ((2*s+1)/p)/3)=residueZeta p s:=by
  rw [show (1-(-1:ℝ))=2 by norm_num,neg_neg,rpow_ofNat,rpow_one]
  unfold residueZeta
  ring
#print axioms actual_spectral_hurwitz
#print axioms continuation_value
end AdS5CFT4.Gauge.LensScalar
