import AdS5CFT4.Perturbative.QSCOmegaPVResidual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Exact integral of the constant-source component of the
regular Cauchy kernel. Its true finite-cut logarithm is
essential for the PV value; a formal subtraction alone
would omit this boundary contribution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def logPrimitive(e x y:ℝ):ℝ:= -Real.log ((x-y)^2+e^2)/2

set_option backward.isDefEq.respectTransparency true in
theorem logPrimitive_jet(e x y:ℝ)(E:0<e):
    HasDerivAt (logPrimitive e x) (regKernel e x y) y:=by
  have A:HasDerivAt (fun v:ℝ=>x-v) (-1) y:=HasDerivAt.const_sub x (hasDerivAt_id' (x:=y))
  have B:HasDerivAt (fun v:ℝ=>(x-v)^2+e^2) (2*(x-y)*(-1)) y:=by
    simpa using (A.pow 2).add_const (e^2)
  have N:(x-y)^2+e^2≠0:=by positivity
  have H:HasDerivAt (logPrimitive e x) (-(2*(x-y)*(-1)/((x-y)^2+e^2))/2) y:=
    (B.log N).neg.div_const 2
  apply H.congr_deriv
  unfold regKernel
  ring

theorem regKernel_integral(a b x e:ℝ)(A:a≤b)(E:0<e):
    ∫y in Icc a b,regKernel e x y=
      (Real.log ((x-a)^2+e^2)-Real.log ((x-b)^2+e^2))/2:=by
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun y _=>logPrimitive_jet e x y E) ((regKernel_cont e x E).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le A,←integral_Icc_eq_integral_Ioc] at H
  rw [H]
  unfold logPrimitive
  ring

def PVlog(a b x:ℝ):ℝ:=(Real.log ((x-a)^2)-Real.log ((x-b)^2))/2

theorem regKernel_limit(a b x:ℝ)(X:x∈Ioo a b):
    Tendsto (fun e:ℝ=>∫y in Icc a b,regKernel e x y) (𝓝[>] 0) (𝓝 (PVlog a b x)):=by
  have N:(x-a)^2≠0:=by positivity [sub_pos.mpr X.1]
  have M:(x-b)^2≠0:=pow_ne_zero 2 (sub_ne_zero.mpr X.2.ne)
  have DA:ContinuousAt (fun e:ℝ=>(x-a)^2+e^2) 0:=by fun_prop
  have DB:ContinuousAt (fun e:ℝ=>(x-b)^2+e^2) 0:=by fun_prop
  have A:ContinuousAt (fun e:ℝ=>Real.log ((x-a)^2+e^2)) 0:=DA.log (by simpa using N)
  have B:ContinuousAt (fun e:ℝ=>Real.log ((x-b)^2+e^2)) 0:=DB.log (by simpa using M)
  have K:=((A.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)).sub
    (B.tendsto.mono_left nhdsWithin_le_nhds)).div_const 2
  have H:Tendsto (fun e:ℝ=>(Real.log ((x-a)^2+e^2)-Real.log ((x-b)^2+e^2))/2)
      (𝓝[>] 0) (𝓝 (PVlog a b x)):=by
    simpa [PVlog] using K
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  exact (regKernel_integral a b x e (X.1.le.trans X.2.le) E).symm

def PVvalue(a b x:ℝ)(f:ℝ→ℂ):ℂ:=
  (∫y in Icc a b,(f y-f x)/((x:ℂ)-(y:ℂ)))+f x*(PVlog a b x:ℂ)

theorem cut_regular_limit(a b x M:ℝ)(X:x∈Ioo a b)(f:ℝ→ℂ)(F:ContinuousOn f (Icc a b))
    (M0:0≤M)(H:∀y∈Icc a b,‖f y-f x‖≤M*|y-x|):
    Tendsto (fun e:ℝ=>∫y in Icc a b,f y*(regKernel e x y:ℂ))
      (𝓝[>] 0) (𝓝 (PVvalue a b x f)):=by
  have A:=pv_residual_limit a b x M f F M0 H
  have B:=(regKernel_limit a b x X).ofReal.const_mul (f x)
  have J:=A.add B
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  have C:Continuous (fun y:ℝ=>(regKernel e x y:ℂ)):=Complex.continuous_ofReal.comp (regKernel_cont e x E)
  have D:IntegrableOn (fun y:ℝ=>(f y-f x)*(regKernel e x y:ℂ)) (Icc a b):=
    ((F.sub continuous_const.continuousOn).mul C.continuousOn).integrableOn_Icc
  have K:IntegrableOn (fun y:ℝ=>f x*(regKernel e x y:ℂ)) (Icc a b):=
    (continuous_const.mul C).continuousOn.integrableOn_Icc
  rw [←integral_complex_ofReal,←MeasureTheory.integral_const_mul,←integral_add D K]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  dsimp only
  ring

#print axioms regKernel_integral
#print axioms cut_regular_limit
end AdS5CFT4.Perturbative.QSC.Omega
