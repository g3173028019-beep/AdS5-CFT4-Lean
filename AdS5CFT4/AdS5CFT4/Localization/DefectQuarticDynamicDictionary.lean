import AdS5CFT4.Localization.DefectQuarticDynamicPrim
import AdS5CFT4.Localization.DefectQuarticDynamicDom
/-! # Non-topological actual tree contact at every 0<χ<1
Real Bochner Fubini is justified by global L¹ on the separated
half-plane. We integrate z first (a.e. horizontal coordinate),
then all four horizontal intervals via the literal primitives.
The full signed contact is not inferred from Ward or crossing.
The tree source normalization is the same physical tension
T=L/(2π) and four factors 1/π used for the topological contact.
-/
open Real Set Filter MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticDynamicDictionary
open DefectQuarticDynamic DefectQuarticDynamicZ DefectQuarticDynamicDom
  DefectQuarticDynamicPrim DefectQuarticDynamicPieces

set_option maxHeartbeats 1500000 in
theorem radial_L1{t:ℝ}(T0:0<t)(T1:t<1):Integrable (radialAbs t):=by
  have G:=actual_L1 T0 T1
  unfold μ at G
  have I:Integrable (fun x:ℝ ↦∫z in Ioi (0:ℝ),original t z x):=G.integral_prod_left
  have E:=ae_z T0 T1
  change (fun x:ℝ ↦∫z in Ioi (0:ℝ),original t z x)=ᵐ[volume] (fun x ↦π*radialAbs t x) at E
  have H:Integrable (fun x:ℝ ↦π*radialAbs t x):=I.congr E
  apply (H.const_mul π⁻¹).congr
  refine Eventually.of_forall (fun x ↦?_ )
  change π⁻¹*(π*radialAbs t x)=radialAbs t x
  rw [←mul_assoc,inv_mul_cancel₀ pi_ne_zero,one_mul]

theorem left_integral{t:ℝ}(T0:0<t)(T1:t<1):
    (∫x in Iic (0:ℝ),radialAbs t x)=leftPrim t 0:=by
  have I:IntegrableOn (left t) (Iic 0):=
    (radial_L1 T0 T1).integrableOn.congr_fun (fun x X ↦eq_left T0 T1 (mem_Iic.mp X)) measurableSet_Iic
  rw [setIntegral_congr_fun measurableSet_Iic (fun x X ↦eq_left T0 T1 (mem_Iic.mp X))]
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x X ↦left_jet T0 T1 (mem_Iic.mp X)) I (left_limit T0 T1),sub_zero]
theorem right_integral{t:ℝ}(T0:0<t)(T1:t<1):
    (∫x in Ioi (1:ℝ),radialAbs t x)= -rightPrim t 1:=by
  have I:IntegrableOn (right t) (Ioi 1):=
    (radial_L1 T0 T1).integrableOn.congr_fun (fun x X ↦eq_right T0 T1 (mem_Ioi.mp X).le) measurableSet_Ioi
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x X ↦eq_right T0 T1 (mem_Ioi.mp X).le)]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x X ↦right_jet T0 T1 (mem_Ici.mp X)) I (right_limit T0 T1),zero_sub]

theorem midL_integral{t:ℝ}(T0:0<t)(T1:t<1):
    (∫x in (0:ℝ)..t,radialAbs t x)=midLPrim t t-midLPrim t 0:=by
  have E:EqOn (radialAbs t) (midL t) (uIcc 0 t):=by
    rw [uIcc_of_le T0.le]
    intro x X;exact eq_midL T0 T1 X.1 X.2
  have I:IntervalIntegrable (midL t) volume 0 t:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T0.le]
    exact (radial_L1 T0 T1).integrableOn.congr_fun (fun x X ↦eq_midL T0 T1 X.1.le X.2) measurableSet_Ioc
  rw [intervalIntegral.integral_congr E]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x X ↦by
    rw [uIcc_of_le T0.le] at X;exact midL_jet T0 T1 X.1 X.2) I
theorem midR_integral{t:ℝ}(T0:0<t)(T1:t<1):
    (∫x in t..(1:ℝ),radialAbs t x)=midRPrim t 1-midRPrim t t:=by
  have E:EqOn (radialAbs t) (midR t) (uIcc t 1):=by
    rw [uIcc_of_le T1.le]
    intro x X;exact eq_midR T0 T1 X.1 X.2
  have I:IntervalIntegrable (midR t) volume t 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T1.le]
    exact (radial_L1 T0 T1).integrableOn.congr_fun (fun x X ↦eq_midR T0 T1 X.1.le X.2) measurableSet_Ioc
  rw [intervalIntegral.integral_congr E]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x X ↦by
    rw [uIcc_of_le T1.le] at X;exact midR_jet T0 T1 X.1 X.2) I

def endpoint(t:ℝ):ℝ:=leftPrim t 0+midLPrim t t-midLPrim t 0+midRPrim t 1-midRPrim t t-rightPrim t 1
theorem measured_endpoint{t:ℝ}(T0:0<t)(T1:t<1):(∫x:ℝ,radialAbs t x)=endpoint t:=by
  have I:=radial_L1 T0 T1
  have E:=intervalIntegral.integral_Iic_add_Ioi (b:=0) I.integrableOn I.integrableOn
  have A:=intervalIntegral.integral_Ioi_sub_Ioi (a:=0) (b:=t) I.integrableOn T0.le
  have B:=intervalIntegral.integral_Ioi_sub_Ioi (a:=t) (b:=1) I.integrableOn T1.le
  rw [left_integral T0 T1] at E
  rw [midL_integral T0 T1] at A
  rw [midR_integral T0 T1,right_integral T0 T1] at B
  unfold endpoint
  linarith only [E,A,B]

def closed(t:ℝ):ℝ:= -(t^2-2*t+2)/(2*t^2*(1-t))-a1 t*log t+w1 t*log (1-t)
set_option maxHeartbeats 1500000 in
theorem endpoint_closed{t:ℝ}(T0:0<t)(T1:t<1):endpoint t=closed t:=by
  unfold endpoint leftPrim midLPrim midRPrim rightPrim T P closed
  simp only [neg_zero,mul_zero,zero_add,zero_sub,add_zero,mul_one,
    sub_zero,show t+1-2*t=1-t by ring,show 2*t-t=t by ring,show (2:ℝ)+ -t=2-t by ring,
    show (2:ℝ)+(-t-1)=1-t by ring,show (2:ℝ)+ -1=1 by ring,log_one]
  unfold a1 a2 a3 v2 v3 w1 w2 w3 kL kR
  have A:0<1-t:=by linarith
  have B:0<1+t:=by linarith
  have C:0<2-t:=by linarith
  rw [show t+1=1+t by ring]
  field_simp [T0.ne',A.ne',B.ne',C.ne'] <;>ring

theorem actual_contact{t:ℝ}(T0:0<t)(T1:t<1):
    (∫p:ℝ×ℝ,original t p.2 p.1 ∂μ)=π*closed t:=by
  rw [μ,integral_prod _ (actual_L1 T0 T1)]
  have E:=ae_z T0 T1
  rw [integral_congr_ae E,integral_const_mul]
  change π*(∫x:ℝ,radialAbs t x)=_
  rw [measured_endpoint T0 T1,endpoint_closed T0 T1]

def tree(L t:ℝ):ℝ:=L/(2*π)/π^4*(∫p:ℝ×ℝ,original t p.2 p.1 ∂μ)
def norm(L:ℝ):ℝ:=L/(2*π^2)
theorem normalized_tree{L t:ℝ}(L0:0<L)(T0:0<t)(T1:t<1):
    tree L t*t^2/(norm L)^2=2*t^2*closed t/L:=by
  unfold tree norm;rw [actual_contact T0 T1]
  field_simp [L0.ne',pi_ne_zero] <;>ring

/- Independent comparison with Giombi–Roiban–Tseytlin,
   arXiv:1706.00756 eqs.4.18–19, on 0<t<1; not used above. -/
def statedS(t:ℝ):ℝ:= -2*(t^4-4*t^3+9*t^2-10*t+5)/(5*(t-1)^2)+
  t^2*(2*t^4-11*t^3+21*t^2-20*t+10)/(5*(t-1)^3)*log t-
  (2*t^4-5*t^3-5*t+10)/(5*t)*log (1-t)
def statedT(t:ℝ):ℝ:= -t^2*(2*t^2-3*t+3)/(2*(t-1)^2)+
  t^4*(t^2-3*t+3)/(t-1)^3*log t-t^3*log (1-t)
theorem stated_combination{t:ℝ}(T0:0<t)(T1:t<1):
    2*t^2*closed t=statedS t-(2/5)*statedT t:=by
  unfold closed statedS statedT a1 w1
  rw [show t-1= -(1-t) by ring]
  field_simp [T0.ne',(sub_pos.mpr T1).ne'] <;>ring
theorem measured_published{L t:ℝ}(L0:0<L)(T0:0<t)(T1:t<1):
    tree L t*t^2/(norm L)^2=(statedS t-(2/5)*statedT t)/L:=by
  rw [normalized_tree L0 T0 T1,stated_combination T0 T1]
#print axioms measured_published

#print axioms radial_L1
#print axioms measured_endpoint
#print axioms actual_contact
#print axioms normalized_tree
end AdS5CFT4.Localization.DefectQuarticDynamicDictionary
