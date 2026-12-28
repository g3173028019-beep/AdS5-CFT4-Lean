import AdS5CFT4.SUSY.EdgeChargeBarnes
import AdS5CFT4.SUSY.TwistSix2233Checked

/-! # The full first-pole angular profile for arbitrary external charge
We do not retain only the V=1 scalar sample: evalute the true shifted
Barnes line at 0<V≤1. It gives a positive Euler density with exponents
r+3,r+3 and denominator degree r+4. The angle and all factors are
fixed by the original 22pp momentum conservation and gamma pairs. -/
open Real MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.ChargeEdge
open StringTowers MixedRow Hahn StrongIntegrated BetaContour ExchangeLC AdS4CFT3.MellinContactDoubleFourier

def euler (r:ℕ)(z x:ℝ):=Hahn.density (r+3) (r+3) x/(1-z*sigmoid x)^(r+4)
def row (r:ℕ)(V:ℝ):ℂ:=(V:ℂ)⁻¹^2*
  ∫y,phase y (log V)*((pair ((r:ℝ)+2) 2 y)^2*ChargeEdge.amp r (4+2*r) (r+2*freq y))
def strength (r:ℕ):ℝ:=numer r/(8*(r+1:ℝ))*Gamma ((r:ℝ)+4)*Gamma ((r:ℝ)+2)

theorem flip_pair (a b y:ℝ):pair a b (-y)=pair b a y:=by
  unfold pair;rw [show freq (-y)= -freq y by unfold freq;push_cast;ring];simp [sub_eq_add_neg,mul_comm]

theorem row_kernel (r:ℕ)(V:ℝ):row r V=(V:ℂ)⁻¹^2*(numer r/(8*((r:ℂ)+1)))*
      mixed4 ((r:ℝ)+2) 2 ((r:ℝ)+1) 1 (log V):=by
  have E (y:ℝ):=(local_kernel r (-y))
  simp_rw [flip_pair] at E;unfold line at E
  simp_rw [show ∀y:ℝ,freq (-y)= -freq y by intro y;unfold freq;push_cast;ring,
    show ∀y:ℂ,(r:ℂ)-2*(-y)=r+2*y by intros;ring] at E
  unfold row mixed4;simp_rw [E];rw [mul_assoc]
  congr 1;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with y;ring

theorem moved {V:ℝ}(v:0<V)(r:ℕ)(x:ℝ):
    profile ((r:ℝ)+1) 1 x*profile 2 ((r:ℝ)+2) (x+log V)=((V^2*euler r (1-V) x:ℝ):ℂ):=by
  rw [show (r:ℝ)+1=((r+1:ℕ):ℝ) by push_cast;rfl,show (r:ℝ)+2=((r+2:ℕ):ℝ) by push_cast;rfl]
  change profile ((r+1:ℕ):ℝ) ((1:ℕ):ℝ) x*profile ((2:ℕ):ℝ) ((r+2:ℕ):ℝ) (x+log V)=_
  rw [nat_profile,nat_profile,←Complex.ofReal_mul];congr 1
  let d:=1-(1-V)*sigmoid x
  have n:d≠0:=by have h:=sigmoid_lt_one x;have p:=mul_pos v (sigmoid_pos x);unfold d;exact (by linarith:0<1-(1-V)*sigmoid x).ne'
  have S:sigmoid (x+log V)=V*sigmoid x/d:=by rw [sigmoid_shift,exp_log v]
  have U:1-sigmoid (x+log V)=(1-sigmoid x)/d:=by rw [S];apply (eq_div_iff n).mpr;rw [sub_mul,one_mul,div_mul_cancel₀ _ n];unfold d;ring
  unfold euler Hahn.density;rw [U,S];change _=V^2*(sigmoid x^(r+3)*(1-sigmoid x)^(r+3)/d^(r+4))
  simp only [pow_add,mul_pow,div_pow,pow_one];field_simp [n] <;>ring

theorem original_row {V:ℝ}(v:0<V)(r:ℕ):
    row r V=((strength r*(∫x,euler r (1-V) x):ℝ):ℂ):=by
  rw [row_kernel,glue4 (by positivity) (by norm_num) (by positivity) (by norm_num)]
  simp_rw [moved v]
  rw [show (∫x,(V^2*euler r (1-V) x:ℝ):ℂ)=((V^2*(∫x,euler r (1-V) x):ℝ):ℂ) by rw [←integral_const_mul];exact integral_ofReal]
  unfold strength;push_cast
  rw [show (r:ℝ)+2+2=r+4 by ring,show (r:ℝ)+1+1=r+2 by ring]
  field_simp [Complex.ofReal_ne_zero.mpr v.ne'] <;>ring

#print axioms original_row
end AdS5CFT4.SUSY.ChargeEdge
