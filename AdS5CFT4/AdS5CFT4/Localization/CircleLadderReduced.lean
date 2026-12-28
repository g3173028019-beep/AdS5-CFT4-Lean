import AdS5CFT4.Localization.CircleLadderOrdered
/-! The sum of the literal two planar noncrossing ladder contractions
on a circle reduces to a finite primitive-square integral. This reduction
requires the reflection symmetry of the actual periodic kernel. -/
noncomputable section
open Real Set MeasureTheory intervalIntegral
namespace AdS5CFT4.Localization.CircleLadder
theorem reflection_primitive {f:ℝ→ℝ}(C:Continuous f)(T x:ℝ)(R:∀y,f (T-y)=f y):
    prim f (T-x)=prim f T-prim f x:=by
  have J:(∫y in T-x..T,f y)=prim f x:=by
    have H:=integral_comp_sub_left f (a:=0) (b:=x) T
    simp only [sub_zero] at H
    rw [←H]
    unfold prim
    simp_rw [R]
  have H:=integral_add_adjacent_intervals (μ:=volume) (C.intervalIntegrable (0:ℝ) (T-x)) (C.intervalIntegrable (T-x) T)
  unfold prim at *
  linarith
theorem integral_FG {f:ℝ→ℝ}(C:Continuous f)(T:ℝ):
    (∫x in (0:ℝ)..T,prim f x*prim (prim f) x)=(prim (prim f) T)^2/2:=by
  have G:∀x,HasDerivAt (fun x↦(prim (prim f) x)^2/2) (prim f x*prim (prim f) x) x:=by
    intro x
    convert ((prim_D (prim_cont C) x).pow 2).div_const 2 using 1 <;>ring
  have H:=integral_eq_sub_of_hasDerivAt (fun x _↦G x)
    (((prim_cont C).mul (prim_cont (prim_cont C))).intervalIntegrable 0 T)
  rw [prim_zero] at H
  simpa using H
theorem pair12_closed {f:ℝ→ℝ}(C:Continuous f){T:ℝ}(T0:0≤T)(R:∀x,f (T-x)=f x):
    pair12 f T=prim f T*prim (prim (prim f)) T-(prim (prim f) T)^2/2:=by
  rw [pair12_reduce C T0]
  simp_rw [reflection_primitive C T _ R,sub_mul]
  have A:Continuous (fun x:ℝ↦prim f T * prim (prim f) x):=continuous_const.mul (prim_cont (prim_cont C))
  have B:Continuous (fun x:ℝ↦prim f x*prim (prim f) x):=(prim_cont C).mul (prim_cont (prim_cont C))
  rw [intervalIntegral.integral_sub (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_FG C]
  rfl
theorem pair14_closed {f:ℝ→ℝ}(C:Continuous f){T:ℝ}(T0:0≤T):
    pair14 f T=(prim (prim f) T)^2/2-(∫x in (0:ℝ)..T,(T-x)*(prim f x)^2):=by
  rw [pair14_reduce C T0]
  have G:∀x:ℝ,HasDerivAt (fun x↦(T-x)*prim f x*prim (prim f) x)
      (-(prim f x*prim (prim f) x)+(T-x)*f x*prim (prim f) x+(T-x)*(prim f x)^2) x:=by
    intro x
    convert (((hasDerivAt_id' x).const_sub T).mul (prim_D C x)).mul (prim_D (prim_cont C) x) using 1 <;>simp only [Pi.mul_apply] <;>ring
  have C1:Continuous (fun x:ℝ↦prim f x*prim (prim f) x):=(prim_cont C).mul (prim_cont (prim_cont C))
  have C2:Continuous (fun x:ℝ↦(T-x)*f x*prim (prim f) x):=((continuous_const.sub continuous_id).mul C).mul (prim_cont (prim_cont C))
  have C3:Continuous (fun x:ℝ↦(T-x)*(prim f x)^2):=(continuous_const.sub continuous_id).mul ((prim_cont C).pow 2)
  have C4:Continuous (fun x:ℝ↦-(prim f x*prim (prim f) x)):=C1.neg
  have C5:Continuous (fun x:ℝ↦-(prim f x*prim (prim f) x)+(T-x)*f x*prim (prim f) x):=C4.add C2
  have H:=integral_eq_sub_of_hasDerivAt (fun x _↦G x) ((C5.add C3).intervalIntegrable 0 T)
  rw [intervalIntegral.integral_add (C5.intervalIntegrable _ _) (C3.intervalIntegrable _ _),
    intervalIntegral.integral_add (C4.intervalIntegrable _ _) (C2.intervalIntegrable _ _),intervalIntegral.integral_neg,
    integral_FG C,sub_self,zero_mul,zero_mul,prim_zero, mul_zero,zero_mul,sub_self] at H
  linarith
theorem both_reduced {f:ℝ→ℝ}(C:Continuous f){T:ℝ}(T0:0≤T)(R:∀x,f (T-x)=f x):
    pair12 f T+pair14 f T=prim f T*prim (prim (prim f)) T-(∫x in (0:ℝ)..T,(T-x)*(prim f x)^2):=by
  rw [pair12_closed C T0 R,pair14_closed C T0];ring
#print axioms both_reduced
end AdS5CFT4.Localization.CircleLadder
