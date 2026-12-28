import AdS5CFT4.Gauge.GlobalGravitonJacobi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
/-! Actual angle derivative and physical Pöschl–Teller master
equation, followed by normalizable branch control. At x=0 (center)
Φ/x^α→1; x=1 (UV) Φ/(1−x)^β→P(1). Specifically ν=0,
β=1/4: this eliminates the additional log branch, which cannot be
excluded by mere L² integrability. The measured master norm
dρ=dx/[2√x√(1−x)] reduces to an integrable polynomial weight. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalGraviton
open Real Set Filter Polynomial MeasureTheory
open scoped Topology Polynomial
open AdS5CFT4.Moduli.GlobalKG (normalized_mode)

def angleX(ρ:ℝ):ℝ:=sin ρ^2
def angleD(ρ:ℝ):ℝ:=2*sin ρ*cos ρ
def angleDD(ρ:ℝ):ℝ:=2*(cos ρ^2-sin ρ^2)
theorem angle_first(ρ:ℝ):HasDerivAt angleX (angleD ρ) ρ:=by
  convert (Real.hasDerivAt_sin ρ).pow 2 using 1
  · rfl
  · unfold angleD;ring
theorem angle_second(ρ:ℝ):HasDerivAt angleD (angleDD ρ) ρ:=by
  have D:=((Real.hasDerivAt_sin ρ).fun_mul (Real.hasDerivAt_cos ρ)).const_mul 2
  convert D using 1
  · funext t;unfold angleD;ring
  · unfold angleDD;ring
theorem angle_D_sq(ρ:ℝ):(angleD ρ)^2=4*angleX ρ*(1-angleX ρ):=by
  unfold angleX angleD
  nlinarith [sin_sq_add_cos_sq ρ,
    congrArg (fun t:ℝ=>4*sin ρ^2*t) (sin_sq_add_cos_sq ρ)]
theorem angle_DD_eq(ρ:ℝ):angleDD ρ=2*(1-2*angleX ρ):=by
  unfold angleDD angleX
  linarith [sin_sq_add_cos_sq ρ]

def actualPhi(s:Kind)(l n:ℕ)(ρ:ℝ):ℝ:=mode s l n (angleX ρ)
theorem actual_phi_first(s:Kind)(l n:ℕ){ρ:ℝ}(xp:0<angleX ρ)(xh:angleX ρ<1):
    HasDerivAt (actualPhi s l n) (modeD s l n (angleX ρ)*angleD ρ) ρ:=
  (mode_first s l n xp xh).comp ρ (angle_first ρ)
theorem ordinary_modeD(s:Kind)(l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    HasDerivAt (modeD s l n) (modeDD s l n x) x:=by
  apply (mode_second s l n xp xh).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show x∈Ioo (0:ℝ) 1 from ⟨xp,xh⟩)] with y yy
  exact (mode_first s l n yy.1 yy.2).deriv.symm
theorem actual_phi_second(s:Kind)(l n:ℕ){ρ:ℝ}(xp:0<angleX ρ)(xh:angleX ρ<1):
    HasDerivAt (deriv (actualPhi s l n)) (modeDD s l n (angleX ρ)*(angleD ρ)^2+
        modeD s l n (angleX ρ)*angleDD ρ) ρ:=by
  have H:=((ordinary_modeD s l n xp xh).comp ρ (angle_first ρ)).fun_mul (angle_second ρ)
  have D:HasDerivAt (fun t=>modeD s l n (angleX t)*angleD t)
      (modeDD s l n (angleX ρ)*(angleD ρ)^2+modeD s l n (angleX ρ)*angleDD ρ) ρ:=by
    convert H using 1
    · rfl
    · simp only [Function.comp_apply];ring
  apply D.congr_of_eventuallyEq
  have E:Continuous angleX:=by unfold angleX;fun_prop
  filter_upwards [(E.continuousAt (x:=ρ)).preimage_mem_nhds (Ioo_mem_nhds xp xh)] with t ht
  exact (actual_phi_first s l n ht.1 ht.2).deriv

/-- Literal master-wave operator from IW (126), with the angle
convention switched. No full self-adjoint spectral claim. -/
theorem actual_KI_mode(s:Kind)(l n:ℕ){ρ:ℝ}(xp:0<angleX ρ)(xh:angleX ρ<1):
    deriv (deriv (actualPhi s l n)) ρ+
      ((frequency s l n)^2-(((l:ℝ)+1)^2-1/4)/(sin ρ)^2-
        ((nu s:ℝ)^2-1/4)/(cos ρ)^2)*actualPhi s l n ρ=0:=by
  rw [(actual_phi_second s l n xp xh).deriv,angle_D_sq,angle_DD_eq,
    show (sin ρ)^2=angleX ρ from rfl,show (cos ρ)^2=1-angleX ρ by
      unfold angleX;linarith [sin_sq_add_cos_sq ρ]]
  have H:=actual_master_mode s l n xp xh
  unfold masterJet at H
  unfold actualPhi
  linear_combination H

theorem actual_center(s:Kind)(l n:ℕ):
    Tendsto (fun x=>mode s l n x/x^(alpha l)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have C:ContinuousAt (fun x:ℝ=>(1-x)^(beta s)*(P s l n).eval x) 0:=
    ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num:(1:ℝ)-0≠0))).mul
      (P s l n).differentiable.continuous.continuousAt
  have E:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simp only [sub_zero,one_rpow,one_mul,←Polynomial.coeff_zero_eq_eval_zero,P,normalized_mode] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with x xp
  unfold mode shape
  have hp:0<x:=xp
  field_simp [(rpow_pos_of_pos hp _).ne']
  rfl
theorem actual_UV_ratio(s:Kind)(l n:ℕ):
    Tendsto (fun x=>mode s l n x/(1-x)^(beta s)) (𝓝[<] (1:ℝ)) (𝓝 ((P s l n).eval 1)):=by
  have C:ContinuousAt (fun x:ℝ=>x^(alpha l)*(P s l n).eval x) 1:=
    (continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul (P s l n).differentiable.continuous.continuousAt
  have E:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  simp only [one_rpow,one_mul] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with x xh
  unfold mode shape
  have h:x<1:=xh
  field_simp [(rpow_pos_of_pos (sub_pos.mpr h) _).ne']

def normDensity(s:Kind)(l n:ℕ)(x:ℝ):ℝ:=1/2*x^(-1/2:ℝ)*(1-x)^(-1/2:ℝ)*(mode s l n x)^2
private theorem square_weight {x:ℝ}(xp:0<x)(a:ℕ):
    x^(-1/2:ℝ)*(x^((a:ℝ)/2+1/4))^2=x^a:=by
  rw [pow_two,←mul_assoc,←rpow_add xp,←rpow_add xp]
  rw [show (-1/2:ℝ)+((a:ℝ)/2+1/4)+((a:ℝ)/2+1/4)=(a:ℝ) by ring,rpow_natCast]
theorem exact_norm_density(s:Kind)(l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    normDensity s l n x=1/2*x^(l+1)*(1-x)^(nu s)*((P s l n).eval x)^2:=by
  unfold normDensity mode shape
  rw [mul_pow,mul_pow]
  have A:alpha l=((l+1:ℕ):ℝ)/2+1/4:=by unfold alpha;push_cast;ring
  rw [A,beta]
  calc
    _=1/2*(x^(-1/2:ℝ)*(x^(((l+1:ℕ):ℝ)/2+1/4))^2)*
      ((1-x)^(-1/2:ℝ)*((1-x)^((nu s:ℝ)/2+1/4))^2)*((P s l n).eval x)^2:=by ring
    _=_:=by rw [square_weight xp,square_weight (sub_pos.mpr xh)]
theorem finite_actual_master_norm(s:Kind)(l n:ℕ):
    IntegrableOn (normDensity s l n) (Ioo (0:ℝ) 1):=by
  have C:Continuous (fun x:ℝ=>1/2*x^(l+1)*(1-x)^(nu s)*((P s l n).eval x)^2):=by
    exact (((continuous_const.mul (continuous_id.pow _)).mul ((continuous_const.sub continuous_id).pow _)).mul
      ((P s l n).differentiable.continuous.pow 2))
  exact C.integrableOn_Icc.mono_set Ioo_subset_Icc_self |>.congr_fun
    (fun x xp=>(exact_norm_density s l n xp.1 xp.2).symm) measurableSet_Ioo
#print axioms actual_KI_mode
#print axioms actual_center
#print axioms actual_UV_ratio
#print axioms finite_actual_master_norm
end AdS5CFT4.Gauge.GlobalGraviton
