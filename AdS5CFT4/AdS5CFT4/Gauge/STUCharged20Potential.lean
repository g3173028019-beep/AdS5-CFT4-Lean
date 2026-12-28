import AdS5CFT4.Gauge.STUCharged20Matrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Actual original SL(6) potential V=Tr T²−(Tr T)²/2
(gauge coupling g=1) and its true directional second derivative
at arbitrary positive STU X. No round-sphere expansion used. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCharged20
open Matrix Real Finset
open scoped BigOperators
def sumX(X:Vec):ℝ:=X 0+X 1+X 2
def sumX2(X:Vec):ℝ:=X 0^2+X 1^2+X 2^2
def potential(X:Vec)(i:Fin 3)(s t:ℝ):ℝ:=((T X i s t)^2).trace-(T X i s t).trace^2/2

theorem chart_trace(s t:ℝ):(Q s t).trace=2*a s t:=by norm_num [Q,chart,Matrix.trace,Fin.sum_univ_two];ring
theorem chart_square_trace(s t:ℝ):((Q s t)^2).trace=2*(1+2*(s^2+t^2)):=by
  norm_num [Q,chart,Matrix.trace,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
  nlinarith [a_square s t]
theorem chart_leading(s t:ℝ):0<a s t+s:=by
  have A:0≤a s t:=sqrt_nonneg _
  by_contra! H
  have B:0≤a s t-s:=by linarith
  have C:=mul_nonpos_of_nonpos_of_nonneg H B
  nlinarith [a_square s t,sq_nonneg t]

theorem actual_Tdet(X:Vec)(i:Fin 3)(s t:ℝ)(prod:X 0*X 1*X 2=1):
    (T X i s t).det=1:=by
  unfold T
  rw [Matrix.det_blockDiagonal]
  have D(j:Fin 3):(X j • (if j=i then Q s t else 1)).det=X j^2:=by
    rw [Matrix.det_smul]
    by_cases H:j=i <;>simp [H,chart_det]
  simp_rw [D,Fin.prod_univ_three]
  rw [←mul_pow,←mul_pow,prod,one_pow]

theorem actual_trace(X:Vec)(i:Fin 3)(s t:ℝ):
    (T X i s t).trace=2*(sumX X+X i*(a s t-1)):=by
  unfold T
  rw [Matrix.trace_blockDiagonal]
  fin_cases i <;>
    norm_num [Fin.sum_univ_three,Matrix.trace_smul,smul_eq_mul,chart_trace,Matrix.trace_one,sumX] <;>ring

theorem actual_trace_square(X:Vec)(i:Fin 3)(s t:ℝ):
    ((T X i s t)^2).trace=2*(sumX2 X+2*X i^2*(s^2+t^2)):=by
  unfold T
  rw [←Matrix.blockDiagonal_pow,Matrix.trace_blockDiagonal]
  simp only [Pi.pow_apply,smul_pow,Matrix.trace_smul,smul_eq_mul]
  fin_cases i <;>
    norm_num [Fin.sum_univ_three,chart_square_trace,Matrix.trace_one,sumX2] <;>ring

theorem actual_potential(X:Vec)(i:Fin 3)(s t:ℝ):
    potential X i s t=2*(sumX2 X+2*X i^2*(s^2+t^2))-
      2*(sumX X+X i*(a s t-1))^2:=by
  unfold potential;rw [actual_trace,actual_trace_square];ring

def d(s t:ℝ):ℝ:=s^2+t^2
def aRay(s t e:ℝ):ℝ:=sqrt (1+e^2*d s t)
def aD(s t e:ℝ):ℝ:=e*d s t/aRay s t e

theorem ray_factor(s t e:ℝ):a (e*s) (e*t)=aRay s t e:=by
  unfold a aRay d;congr 1;ring
theorem a_ray_pos(s t e:ℝ):0<aRay s t e:=by unfold aRay d;positivity
theorem ray_jet(s t e:ℝ):HasDerivAt (aRay s t) (aD s t e) e:=by
  have H:HasDerivAt (fun e:ℝ=>1+e^2*d s t) (2*e*d s t) e:=by
    convert ((((hasDerivAt_id e).pow 2).mul_const (d s t)).const_add 1) using 1
    · funext z;simp [Pi.pow_apply] <;>ring
    · norm_num <;>ring
  have N:1+e^2*d s t≠0:=by unfold d;positivity
  apply (H.sqrt N).congr_deriv
  unfold aD aRay
  field_simp [(sqrt_pos.mpr (show 0<1+e^2*d s t by unfold d;positivity)).ne'] <;>ring
theorem aD_jet_zero(s t:ℝ):HasDerivAt (aD s t) (d s t) 0:=by
  have H:=((hasDerivAt_id (0:ℝ)).mul_const (d s t)).div (ray_jet s t 0) (a_ray_pos s t 0).ne'
  apply H.congr_deriv
  norm_num [aD,aRay]

def potRay(X:Vec)(i:Fin 3)(s t e:ℝ):ℝ:=potential X i (e*s) (e*t)
def potD(X:Vec)(i:Fin 3)(s t e:ℝ):ℝ:=
    8*X i^2*e*d s t-4*(sumX X+X i*(aRay s t e-1))*X i*aD s t e

theorem potRay_exact(X:Vec)(i:Fin 3)(s t e:ℝ):
    potRay X i s t e=2*(sumX2 X+2*X i^2*e^2*d s t)-
      2*(sumX X+X i*(aRay s t e-1))^2:=by
  unfold potRay;rw [actual_potential,ray_factor];unfold d;ring

theorem actual_pot_jet(X:Vec)(i:Fin 3)(s t e:ℝ):
    HasDerivAt (potRay X i s t) (potD X i s t e) e:=by
  have A:=(((hasDerivAt_id e).pow 2).const_mul (2*X i^2*(d s t))).const_add (sumX2 X)
  have B:=(((ray_jet s t e).sub_const 1).const_mul (X i)).const_add (sumX X)
  have H:HasDerivAt (fun e:ℝ=>2*(sumX2 X+(2*X i^2*d s t)*e^2)-
      2*(sumX X+X i*(aRay s t e-1))^2)
      (2*(0+(2*X i^2*d s t)*(2*e^(2-1)*1))-2*(2*(sumX X+X i*(aRay s t e-1))^(2-1)*(0+X i*aD s t e))) e:=by
    convert ((A.const_mul 2).sub ((B.pow 2).const_mul 2)) using 1
    · funext z;simp [Pi.pow_apply] <;>ring
    · norm_num <;>ring
  have E:(fun e=>2*(sumX2 X+(2*X i^2*d s t)*e^2)-
      2*(sumX X+X i*(aRay s t e-1))^2)=potRay X i s t:=by
      funext z;rw [potRay_exact];ring
  rw [E] at H
  apply H.congr_deriv
  norm_num [potD];ring

def mass2(X:Vec)(i:Fin 3):ℝ:=4*X i*(2*X i-sumX X)
theorem actual_mass_jet(X:Vec)(i:Fin 3)(s t:ℝ):
    potD X i s t 0=0 ∧ HasDerivAt (potD X i s t) (mass2 X i*d s t) 0:=by
  constructor
  · norm_num [potD,aD]
  · have A:=((hasDerivAt_id (0:ℝ)).const_mul (8*X i^2*d s t))
    have B:=(((ray_jet s t 0).sub_const 1).const_mul (X i)).const_add (sumX X)
    have C:=((B.mul (hasDerivAt_const (0:ℝ) (X i))).mul (aD_jet_zero s t)).const_mul 4
    convert (A.sub C) using 1
    · funext e;unfold potD;simp [Pi.mul_apply,Pi.sub_apply];ring
    · norm_num [aD,aRay,mass2]
      ring

theorem equal_mass(i:Fin 3):mass2 (fun _=>1) i= -4:=by norm_num [mass2,sumX]

#print axioms actual_Tdet
#print axioms actual_potential
#print axioms actual_mass_jet
end AdS5CFT4.Gauge.STUCharged20
