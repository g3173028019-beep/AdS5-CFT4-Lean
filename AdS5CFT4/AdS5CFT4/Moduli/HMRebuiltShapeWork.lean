import AdS5CFT4.Moduli.HMRebuiltShapeJet
import AdS5CFT4.Moduli.HMSurfaceClock
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
/-! Actual local first variation of the full 5-coordinate embedded
surface against independently prescribed C¹ perturbations on a
3-dimensional regular worldvolume box. Derivative is taken before
restricting the test to the extremal background. -/
noncomputable section
namespace AdS5CFT4.Moduli.HM
open Real Set MeasureTheory Filter
open scoped Topology
abbrev World:=Fin 3→ℝ
abbrev Pert:=Fin 5→World→ℝ
def partialJ(f:World→ℝ)(q:World)(i:Fin 3):ℝ:=fderiv ℝ f q (Pi.single i 1)
def longitudinal(f:ℝ→ℝ)(q:World):ℝ:=f (q 0)
def jetField(Y:Pert)(q:World):J5:=fun i k=>partialJ (Y k) q i
theorem long_diff {f:ℝ→ℝ}{q:World}{d:ℝ}(h:HasDerivAt f d (q 0)):
    HasFDerivAt (longitudinal f) (d • (ContinuousLinearMap.proj 0 : World→L[ℝ] ℝ)) q:=by
  let p:World→L[ℝ] ℝ:=ContinuousLinearMap.proj 0
  have H:=h.hasFDerivAt.comp q p.hasFDerivAt
  convert H using 1 <;>try rfl
  ext x;change d*x 0=x 0*d;ring
theorem long_part {f:ℝ→ℝ}{q:World}{d:ℝ}(h:HasDerivAt f d (q 0))(i:Fin 3):
    partialJ (longitudinal f) q i=if i=0 then d else 0:=by
  unfold partialJ;rw [(long_diff h).fderiv]
  by_cases e:i=0 <;>simp [Pi.single_apply,e,eq_comm]
theorem part_product {f g:World→ℝ}{q:World}(h:DifferentiableAt ℝ f q)(k:DifferentiableAt ℝ g q)(i:Fin 3):
    partialJ (fun p=>f p*g p) q i=partialJ f q i*g q+f q*partialJ g q i:=by
  have v:=(h.hasFDerivAt.mul k.hasFDerivAt).fderiv
  have j:=congrArg (fun (A:World→L[ℝ] ℝ)=>A (Pi.single i 1)) v
  change (fderiv ℝ (fun p=>f p*g p) q) (Pi.single i 1)=_ at j
  simpa [partialJ,mul_comm,add_comm] using j
theorem part_sum {f g:World→ℝ}{q:World}(h:DifferentiableAt ℝ f q)(k:DifferentiableAt ℝ g q)(i:Fin 3):
    partialJ (fun p=>f p+g p) q i=partialJ f q i+partialJ g q i:=by
  unfold partialJ;rw [fderiv_fun_add h k];rfl
theorem real_spacelike {a y:ℝ}(h:a∈Ioo critical 1)(ch:chart a y):
    0<normF (unscaledF (depth a y)) (clockElement a y) (2*y):=by
  have A:=curve_regular h ch
  have P:=area_pos h.1 y
  unfold action at A
  have q:0<sqrt (normF (unscaledF (depth a y)) (clockElement a y) (2*y)):=by
    by_contra! n
    have mp:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (depth a y)) n
    linarith only [A.1,P,mp]
  exact sqrt_pos.mp q
theorem area_diff {a:ℝ}(h:critical<a)(y:ℝ):DifferentiableAt ℝ (areaElement a) y:=by
  apply DifferentiableAt.div (c:=fun y=>2*depth a y^4) (d:=tipD a)
  · unfold depth;fun_prop
  · apply DifferentiableAt.sqrt _ (d_positive h y).ne';unfold d2 depth;fun_prop
  · exact (tipD_pos h y).ne'
def actualDensity(a:ℝ)(Y:Pert)(q:World):ℝ:=
  deriv (fullArea (depth a (q 0)) (clockElement a (q 0)) (2*(q 0)) (Y 1 q) (jetField Y q)) 0
def flux(a:ℝ)(Y:Pert)(i:Fin 3)(q:World):ℝ:=
  ![longitudinal (clockMomentum a) q*Y 0 q+longitudinal (normalMomentum a) q*Y 1 q,
    longitudinal (areaElement a) q*Y 2 q,
    longitudinal (areaElement a) q*Y 3 q] i
theorem flux_diff {a:ℝ}{q:World}(h:a∈Ioo critical 1)(ch:chart a (q 0)){Y:Pert}
    (d:∀k,DifferentiableAt ℝ (Y k) q)(i:Fin 3):DifferentiableAt ℝ (flux a Y i) q:=by
  have c:=(long_diff (both_euler h ch).1).differentiableAt
  have r:=(long_diff (both_euler h ch).2).differentiableAt
  have ar:=(long_diff (area_diff h.1 (q 0)).hasDerivAt).differentiableAt
  fin_cases i
  · exact (c.mul (d 0)).add (r.mul (d 1))
  · exact ar.mul (d 2)
  · exact ar.mul (d 3)
theorem local_variation {a:ℝ}{q:World}(h:a∈Ioo critical 1)(ch:chart a (q 0)){Y:Pert}
    (d:∀k,DifferentiableAt ℝ (Y k) q):
    actualDensity a Y q=∑i:Fin 3,partialJ (flux a Y i) q i:=by
  let x:=depth a (q 0);let V:=clockElement a (q 0);let R:=2*(q 0)
  have c:=(both_euler h ch).1
  have r:=(both_euler h ch).2
  have ar:=(area_diff h.1 (q 0)).hasDerivAt
  have C:=(long_diff c).differentiableAt
  have M:=(long_diff r).differentiableAt
  have A:=(long_diff ar).differentiableAt
  unfold actualDensity
  rw [(density_jet (depth_pos h.1 _) (real_spacelike h ch) _ _).deriv]
  simp only [Fin.sum_univ_three]
  change _=partialJ (fun p=>longitudinal (clockMomentum a) p*Y 0 p+longitudinal (normalMomentum a) p*Y 1 p) q 0+
    partialJ (fun p=>longitudinal (areaElement a) p*Y 2 p) q 1+
    partialJ (fun p=>longitudinal (areaElement a) p*Y 3 p) q 2
  have S:=part_sum (f:=fun p=>longitudinal (clockMomentum a) p*Y 0 p) (g:=fun p=>longitudinal (normalMomentum a) p*Y 1 p) (C.mul (d 0)) (M.mul (d 1)) 0
  rw [S,part_product C (d 0),part_product M (d 1),part_product A (d 2),part_product A (d 3),
    long_part c,long_part r,long_part ar,long_part ar]
  simp [jetField,longitudinal,clockMomentum,normalMomentum,(curve_regular h ch).1];ring
theorem weak_stationarity {a:ℝ}(h:a∈Ioo critical 1)(l u:World)(box:l≤u)
    (reg:∀q∈Icc l u,chart a (q 0))(Y:Pert)(d:∀k,Differentiable ℝ (Y k))
    (zero:∀q:World,∀i:Fin 3,q i=l i ∨ q i=u i→∀k,Y k q=0)
    (integrable:IntegrableOn (actualDensity a Y) (Icc l u)):
    (∫q in Icc l u,actualDensity a Y q)=0:=by
  let J:=flux a Y
  let J':=fun (i:Fin 3)(q:World)=>fderiv ℝ (J i) q
  have diff(q:World)(hq:q∈Icc l u)(i:Fin 3):DifferentiableAt ℝ (J i) q:=flux_diff h (reg q hq) (fun k=>d k q) i
  have eq(q:World)(hq:q∈Icc l u):actualDensity a Y q=∑ i:Fin 3,J' i q (Pi.single i 1):=local_variation h (reg q hq) (fun k=>d k q)
  have integ:IntegrableOn (fun q=>∑ i:Fin 3,J' i q (Pi.single i 1)) (Icc l u):=integrable.congr_fun eq measurableSet_Icc
  have cont(i:Fin 3):ContinuousOn (J i) (Icc l u):=fun q hq=>(diff q hq i).continuousAt.continuousWithinAt
  have D:=integral_divergence_of_hasFDerivAt_off_countable' (n:=2) l u box J J' ∅ countable_empty cont
    (fun q hq i=>(diff q ⟨fun k=>(hq.1 k trivial).1.le,fun k=>(hq.1 k trivial).2.le⟩ i).hasFDerivAt) integ
  have vac(i:Fin 3)(q:World)(on:q i=l i ∨ q i=u i):J i q=0:=by
    have z:=zero q i on
    fin_cases i <;> simp [J,flux,z]
  have F(i:Fin 3)(v:ℝ)(av:v=l i ∨ v=u i)(x:Fin 2→ℝ):J i (i.insertNth v x)=0:=by
    apply vac;simpa using av
  rw [setIntegral_congr_fun measurableSet_Icc eq,D]
  simp only [F _ _ (Or.inr rfl),F _ _ (Or.inl rfl),integral_zero,sub_self,Finset.sum_const_zero]
#print axioms local_variation
#print axioms weak_stationarity
end AdS5CFT4.Moduli.HM
