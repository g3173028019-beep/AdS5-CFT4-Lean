import AdS5CFT4.SUSY.ExchangePositionLimit
import AdS5CFT4.SUSY.TwistFourSpinTower

/-! # Full bulk tree exchange to the complete even-spin twist-four CFT data
The U-order protected term is subtracted, not mistaken for a log or
dropped in a formal contour closure. The surviving vertical q-line is
translated using four distinct positive beta exponents. The resulting
true position-space limit is the infinite positive-block spin sum. -/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.ExchangeLC
open Schwinger Lightcone StrongIntegrated BetaContour AdS4CFT3.MellinContactDoubleFourier Hahn TwistFour

def mixed4 (a b c d v:ℝ):ℂ:=∫y,phase y v*pair a b y*pair c d y
theorem glue4 {a b c d:ℝ}(A:0<a)(B:0<b)(C:0<c)(D:0<d)(v:ℝ):
    mixed4 a b c d v=(Gamma (a+b):ℂ)*(Gamma (c+d):ℂ)*∫t,profile c d t*profile b a (t+v):=by
  have H:=ComplexBeta.glue4 (A:=(a:ℂ)) (C:=(c:ℂ)) A B C D v
  rw [←Complex.ofReal_add,←Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal] at H
  exact H

theorem tilt_product (a b c d h v t:ℝ):
    profile (c+h) (d-h) t*profile (b-h) (a+h) (t+v)=
      Complex.exp ((-h*v:ℝ):ℂ)*(profile c d t*profile b a (t+v)):=by
  rw [Lightcone.tilt,show profile (b-h) (a+h) (t+v)=Complex.exp ((-h*(t+v):ℝ):ℂ)*profile b a (t+v) by
    simpa only [←sub_eq_add_neg,sub_neg_eq_add] using Lightcone.tilt b a (-h) (t+v)]
  rw [show Complex.exp ((-h*v:ℝ):ℂ)=Complex.exp ((h*t:ℝ):ℂ)*Complex.exp ((-h*(t+v):ℝ):ℂ) by
      rw [←Complex.exp_add];congr 1;push_cast;ring];ring

theorem shift4 {a b c d h:ℝ}(A:0<a)(B:0<b)(C:0<c)(D:0<d)
    (A':0<a+h)(B':0<b-h)(C':0<c+h)(D':0<d-h)(v:ℝ):
    mixed4 (a+h) (b-h) (c+h) (d-h) v=Complex.exp ((-h*v:ℝ):ℂ)*mixed4 a b c d v:=by
  rw [glue4 A' B' C' D',glue4 A B C D,show a+h+(b-h)=a+b by ring,show c+h+(d-h)=c+d by ring]
  simp_rw [tilt_product];rw [integral_const_mul];ring

theorem q_to_wave (a b c d V:ℝ):∫y,weighted a b c d V y=Complex.exp ((log V*(p₀-2):ℝ):ℂ)*mixed4 a b c d (log V):=by
  unfold mixed4;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with y;unfold weighted;rw [powPhase];ring
theorem normV {V:ℝ}(v:0<V):
    Complex.exp ((log V*(p₀-2):ℝ):ℂ)*Complex.exp ((-p₀*log V:ℝ):ℂ)=(V:ℂ)⁻¹^2:=by
  rw [←Complex.exp_add,show (((log V*(p₀-2):ℝ):ℂ)+((-p₀*log V:ℝ):ℂ))= -((log V:ℂ)+(log V:ℂ)) by push_cast;ring,
      Complex.exp_neg,Complex.exp_add,←Complex.ofReal_exp,exp_log v,mul_inv_rev,pow_two]

theorem log_eq {V:ℝ}(v:0<V):logged V=sgWave V:=by
  unfold logged logQ;rw [q_to_wave,show (p₀:ℝ)+1=1+p₀ by ring,show (b₀:ℝ)=2-p₀ by norm_num]
  rw [shift4 (a:=2) (b:=2) (c:=1) (d:=1) (h:=p₀) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),←mul_assoc,normV v]
  unfold sgWave mixed4;simp_rw [sg_reduced]
  rw [show (fun y↦phase y (log V)*pair 2 2 y*pair 1 1 y)=(fun y↦phase y (log V)*(pair 1 1 y*pair 2 2 y)) from
    funext (fun y↦by ring)];ring

theorem full_spin {V:ℝ}(v:0<V)(h:V≤1):
    Tendsto (quotient V) (𝓝[>] 0) (𝓝 (sgWave V)) ∧
    HasSum (fun i:ℕ↦disconnected (2*i)*gammaSG (2*i)/2*spin (2*i) (1-V)) (sgWave V).re:=by
  exact ⟨log_eq v ▸ original_limit v,all_spin v h⟩

theorem first_protected (V:ℝ):leading V= -Complex.exp ((log V*(p₀-2):ℝ):ℂ)*
    mixed4 (1+p₀) (1-p₀) p₀ b₀ (log V):=by
  unfold leading lowQ;rw [q_to_wave]
  have E:mixed4 (1+p₀) b₀ p₀ (1-p₀) (log V)=mixed4 (1+p₀) (1-p₀) p₀ b₀ (log V):=by
    unfold mixed4;apply integral_congr_ae;filter_upwards with y;unfold pair;ring
  rw [E];ring

#print axioms full_spin
end AdS5CFT4.SUSY.ExchangeLC
