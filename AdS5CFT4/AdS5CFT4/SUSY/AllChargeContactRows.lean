import AdS5CFT4.SUSY.AllChargeGravityRows
import AdS5CFT4.SUSY.EdgeChargeSpin

/-! # Physical contact rows, held independent of the exchange rows
For any 22pp charge, integrate the actual crossed Gamma kernel of the
constant R⁴ vertex before double-variable primary projection. The
unspecialized result is a single collinear Gauss function at each raw
Mellin shell, but not generally a single primary after subtraction. -/
open Real MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.ChargeRows
open ChargeEdge StringTowers Hahn PositiveBlock StrongIntegrated BetaContour ExchangeLC AdS4CFT3.MellinContactDoubleFourier

def rawC (r j:ℕ)(V:ℝ):ℂ:=(V:ℂ)⁻¹^2*∫y,phase y (log V)*(crossed r j y*(vertex r:ℂ))
def weightC (r j:ℕ):ℝ:=vertex r*Gamma ((j:ℝ)+4)^2*mass (j+4) (j+4)

theorem shifted_density {V:ℝ}(v:0<V)(j:ℕ)(x:ℝ):
    profile ((j:ℝ)+2) 2 x*profile 2 ((j:ℝ)+2) (x+log V)=((V^2*eu (j+4) (1-V) x:ℝ):ℂ):=by
  rw [show (j:ℝ)+2=((j+2:ℕ):ℝ) by push_cast;rfl]
  change profile ((j+2:ℕ):ℝ) ((2:ℕ):ℝ) x*profile ((2:ℕ):ℝ) ((j+2:ℕ):ℝ) (x+log V)=_
  rw [nat_profile,nat_profile,←Complex.ofReal_mul];congr 1
  let d:=1-(1-V)*sigmoid x
  have n:d≠0:=by have h:=sigmoid_lt_one x;have p:=mul_pos v (sigmoid_pos x);unfold d;exact (by linarith:0<1-(1-V)*sigmoid x).ne'
  have S:sigmoid (x+log V)=V*sigmoid x/d:=by rw [sigmoid_shift,exp_log v]
  have U:1-sigmoid (x+log V)=(1-sigmoid x)/d:=by rw [S];apply (eq_div_iff n).mpr;rw [sub_mul,one_mul,div_mul_cancel₀ _ n];unfold d;ring
  unfold eu Hahn.density;rw [U,S];change _=V^2*(sigmoid x^(j+4)*(1-sigmoid x)^(j+4)/d^(j+4))
  simp only [pow_add,mul_pow,div_pow];field_simp [n] <;>ring

theorem contact_angular (r j:ℕ){V:ℝ}(v:0<V)(h:V≤1):
    rawC r j V=((weightC r j*series ((j:ℝ)+4) (1-V):ℝ):ℂ):=by
  have H:=glue4 (a:=(j:ℝ)+2) (b:=2) (c:=(j:ℝ)+2) (d:=2) (by positivity) (by norm_num) (by positivity) (by norm_num) (log V)
  simp_rw [shifted_density v] at H
  have E:(∫x,(V^2*eu (j+4) (1-V) x:ℝ):ℂ)=((V^2*mass (j+4) (j+4)*series ((j:ℝ)+4) (1-V):ℝ):ℂ):=by
    have Z:(∫x,(V^2*eu (j+4) (1-V) x:ℝ):ℂ)=((∫x,V^2*eu (j+4) (1-V) x:ℝ):ℂ):=integral_ofReal
    rw [Z,integral_const_mul]
    have K:=eu_int (j+3) (sub_nonneg.mpr h) (by linarith:1-V<1)
    rw [show j+3+1=j+4 by omega] at K
    rw [K];push_cast;rw [show (j:ℝ)+3+1=j+4 by ring];ring
  unfold rawC;simp_rw [crossed_pairs];unfold weightC
  have F:(∫y,phase y (log V)*((pair ((j:ℝ)+2) 2 y)^2*(vertex r:ℂ)))=
      (vertex r:ℂ)*mixed4 ((j:ℝ)+2) 2 ((j:ℝ)+2) 2 (log V):=by
    unfold mixed4;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with y;ring
  rw [F,H,E,show (j:ℝ)+2+2=j+4 by ring];push_cast;field_simp [Complex.ofReal_ne_zero.mpr v.ne'] <;>ring

#print axioms contact_angular
end AdS5CFT4.SUSY.ChargeRows
