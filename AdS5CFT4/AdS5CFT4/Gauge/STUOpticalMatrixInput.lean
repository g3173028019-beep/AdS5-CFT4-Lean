import AdS5CFT4.Gauge.STUOpticalMatrixStatic
import AdS5CFT4.Gauge.STUOpticalMatrixVolterra
/-! The actual physical continuous matrix coefficients on u∈[0,1].
The new numerator (A(u)−uA(1))/(1−u) is built by the genuine
right-hand average of A′. No formal singular quotient is placed
in the Banach operator, including the horizon endpoint. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUOptical
open Real Complex Set Filter Matrix Finset MeasureTheory
open BulkSound (S extn ext_val rightOp right_integral)
open ShearVolterra (Seg)
open scoped Topology BigOperators
theorem Hbcont(P:Params)(i:I):Continuous (fun u=>Hb P u i):=
  continuous_iff_continuousAt.mpr (fun u=>(Hbjet P u i).continuousAt)
theorem vcont(P:Params)(i:I):Continuous (fun u=>v P u i):=
  continuous_iff_continuousAt.mpr (fun u=>(v_jet P u i).continuousAt)
theorem Scont(P:Params)(i j:I):Continuous (fun u=>STUOptical.S P u i j):=
  continuous_iff_continuousAt.mpr (fun u=>(S_jet P u i j).continuousAt)
theorem SDcont(P:Params)(i j:I):Continuous (fun u=>SD P u i j):=by
  unfold SD
  have N:Continuous (fun u:ℝ=> -b P i*P.h^2*u*b P j):=by fun_prop
  exact N.div ((Hbcont P i).pow _) (fun u=>pow_ne_zero _ (Hbpos P u i).ne')
theorem Gcont(P:Params):Continuous (G P):=
  continuous_iff_continuousAt.mpr (fun u=>(Gjet P u).continuousAt)
theorem GDcont(P:Params):Continuous (GD P):=by unfold GD;fun_prop
theorem weightBarD_cont(P:Params)(i:I):Continuous (fun u=>weightBarD P u i):=by
  have N:Continuous (fun u=>4*P.Q i*u*Hb P u i):=(continuous_const.mul continuous_id).mul (Hbcont P i)
  have N2:Continuous (fun u=>Hb P u i^2*GD P u):=((Hbcont P i).pow _).mul (GDcont P)
  have G0:Continuous (fun u=>sqrt (G P u)):=continuous_sqrt.comp (Gcont P)
  unfold weightBarD
  exact (N.div (continuous_const.mul G0) (fun u=>mul_ne_zero (pow_ne_zero _ P.hp.ne')
    (sqrt_pos.mpr (Gpos P u)).ne')).sub
      (N2.div (show Continuous (fun u:ℝ => (2*P.h^3)*(sqrt (G P u))^3) from continuous_const.mul (G0.pow 3)) (fun u=>mul_ne_zero (by have H:=P.hp;positivity)
        (pow_ne_zero _ (sqrt_pos.mpr (Gpos P u)).ne')))
theorem AbarD_cont(P:Params)(i j:I):Continuous (fun u=>AbarD P u i j):=by
  unfold AbarD
  apply continuous_finsetSum
  intro l hl
  exact (((SDcont P l i).mul (weightBar_cont P l)).mul (Scont P l j) |>.add
    (((Scont P l i).mul (weightBarD_cont P l)).mul (Scont P l j)) |>.add
    (((Scont P l i).mul (weightBar_cont P l)).mul (SDcont P l j)))
theorem den_cont(P:Params):Continuous (den P):=by
  unfold den
  have H:Continuous (fun u:ℝ=>∑i:I,b P i*v P u i):=by
    apply continuous_finsetSum;intro i _
    exact continuous_const.mul (vcont P i)
  exact continuous_const.sub H
theorem Sinv_contSeg(P:Params)(i j:I):Continuous (fun u:Seg=>Sinv P (u:ℝ) i j):=by
  unfold Sinv
  exact continuous_const.add (((vcont P i).comp continuous_subtypeVal |>.mul continuous_const).div
    ((den_cont P).comp continuous_subtypeVal) (fun u=>(den_pos P u.property).ne'))
theorem AbarInv_entries(P:Params)(u:ℝ)(i j:I):
    AbarInv P u i j=∑l:I,Sinv P u i l*(weightBar P u l)⁻¹*Sinv P u j l:=by
  unfold AbarInv Winv
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal,Matrix.transpose_apply]
theorem AbarInv_contSeg(P:Params)(i j:I):Continuous (fun u:Seg=>AbarInv P (u:ℝ) i j):=by
  simp_rw [AbarInv_entries]
  apply continuous_finsetSum
  intro l hl
  exact ((Sinv_contSeg P i l).mul (((weightBar_cont P l).comp continuous_subtypeVal).inv₀
    (fun u=>(weightBar_pos P u l).ne'))).mul (Sinv_contSeg P j l)
def Amap(P:Params):Volterra.MS:=fun i j=>⟨fun u=>(Abar P (u:ℝ) i j:ℂ),
  Complex.continuous_ofReal.comp ((continuous_iff_continuousAt.mpr (fun u=>(Abar_jet P u i j).continuousAt)).comp continuous_subtypeVal)⟩
def Invmap(P:Params):Volterra.MS:=fun i j=>⟨fun u=>(AbarInv P (u:ℝ) i j:ℂ),
  Complex.continuous_ofReal.comp (AbarInv_contSeg P i j)⟩
def Dmap(P:Params):Volterra.MS:=fun i j=>⟨fun u=>(AbarD P (u:ℝ) i j:ℂ),
  Complex.continuous_ofReal.comp ((AbarD_cont P i j).comp continuous_subtypeVal)⟩
def BP(P:Params)(u:ℝ):ℝ:=STUTensor.lapseC P.Q 1 P.h u
theorem BPpos(P:Params){u:ℝ}(hu:u∈Set.Icc 0 1):0<BP P u:=by
  unfold BP STUTensor.lapseC
  have B:=STUTensor.b_pos P.qp P.h P.temp hu.1 hu.2
  have Z:=Gpos P u
  exact div_pos (mul_pos (mul_pos (div_pos P.hp (by norm_num)) (by linarith [hu.1])) B) (sqrt_pos.mpr Z)
theorem BPcont(P:Params):Continuous (BP P):=by
  unfold BP STUTensor.lapseC
  have N:Continuous (fun u:ℝ=>P.h*(1+u)*STUTensor.b P.Q P.h u):=by unfold STUTensor.b;fun_prop
  have D:Continuous (fun u:ℝ=>sqrt (STUTensor.g P.Q P.h u)):=continuous_sqrt.comp (Gcont P)
  convert N.div D (fun u=>(sqrt_pos.mpr (Gpos P u)).ne') using 1
  ext u; simp
def invBmap(P:Params):BulkSound.S:=⟨fun u=>(BP P (u:ℝ):ℂ)⁻¹,by
  apply Continuous.inv₀ (Complex.continuous_ofReal.comp ((BPcont P).comp continuous_subtypeVal))
  intro u;exact ofReal_ne_zero.mpr (BPpos P u.property).ne'⟩
def numerator(P:Params):Volterra.MS:=fun i j=>
  ContinuousMap.const Seg (Abar P 1 i j:ℂ)-rightOp 0 (Dmap P i j)
def input(P:Params):Volterra.Input where
  A:=Amap P
  Ainv:=Invmap P
  numerator:=numerator P
  invB:=invBmap P
theorem numerator_identity(P:Params)(i j:I)(u:Seg):
    (1-(u:ℝ):ℂ)*numerator P i j u=Amap P i j u-((u:ℝ):ℂ)*Abar P 1 i j:=by
  have E:∫t in (u:ℝ)..1,extn (Dmap P i j) t=(∫t in (u:ℝ)..1,(AbarD P t i j:ℂ)):=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le u.property.2] at ht
    have H:t∈Set.Icc 0 1:=⟨u.property.1.trans ht.1,ht.2⟩
    exact ext_val (Dmap P i j) ⟨t,H⟩
  have F:∫t in (u:ℝ)..1,(AbarD P t i j:ℂ)=(Abar P 1 i j:ℂ)-(Abar P u i j:ℂ):=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _=>(Abar_jet P t i j).ofReal_comp)
      ((Complex.continuous_ofReal.comp (AbarD_cont P i j)).intervalIntegrable _ _)
  unfold numerator
  have H:=right_integral 0 (Dmap P i j) u
  simp only [pow_zero,one_mul] at H
  change (1-(u:ℝ):ℂ)*((Abar P 1 i j:ℂ)-rightOp 0 (Dmap P i j) u) =_
  rw [mul_sub,H,E,F]
  change _ = (Abar P u i j:ℂ)-((u:ℝ):ℂ)*Abar P 1 i j
  ring
#print axioms input
#print axioms numerator_identity
end AdS5CFT4.Gauge.STUOptical
