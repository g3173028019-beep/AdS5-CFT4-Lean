import AdS5CFT4.Perturbative.SL2FiniteDirectJets
import AdS5CFT4.Perturbative.BESWeakJointPhase

/-! Actual weak-origin strict directional jets of all terms of the
complete factorized SL(2) phase. Exterior Z ratio and the infinite
physical BES phase have zero first jet, the noncompact bare root
difference has the positive arctangent derivative. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Finite
open Real Filter BES MagnonRep BetheFiniteG

variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
variable {x:X}{g p q t s:X→ℝ}{dg dp dq dt ds:X→L[ℝ]ℝ}

theorem extra_strict_zero (G:HasStrictFDerivAt g dg x)(G0:g x=0)
    (P:HasStrictFDerivAt p dp x)(Q:HasStrictFDerivAt q dq x):
    HasStrictFDerivAt (fun z=>extra (g z) (p z,q z)) (0:X→L[ℝ]ℝ) x:=by
  obtain ⟨d1,A⟩:=amplitude_strict_jet G G0 P
  obtain ⟨d2,B⟩:=amplitude_strict_jet G G0 Q
  have A0:amplitude (g x) (p x)=0:=by simp [G0,amplitude]
  have B0:amplitude (g x) (q x)=0:=by simp [G0,amplitude]
  have D:=weak_product_zero A A0 B B0
  have D0:amplitude (g x) (p x)*amplitude (g x) (q x)=0:=by rw [A0,B0,mul_zero]
  have H:HasStrictFDerivAt (fun z=>(p z-q z)/2) ((1/2:ℝ) • (dp-dq)) x:=by
    convert (P.fun_sub Q).const_mul (1/2:ℝ) using 1
    funext y;ring
  have U:=weak_zero_mul D D0 H.cos
  have V:=weak_zero_mul D D0 H.sin
  have R:HasStrictFDerivAt (fun z=>Wr (g z) (p z,q z)) (0:X→L[ℝ]ℝ) x:=by simpa only [Wr,neg_zero] using U.const_sub 1
  have I:HasStrictFDerivAt (fun z=>Wi (g z) (p z,q z)) (0:X→L[ℝ]ℝ) x:=by simpa only [Wi,neg_zero] using V.fun_neg
  have N:Wr (g x) (p x,q x)≠0:=by simp [G0,Wr,amplitude]
  have I0:Wi (g x) (p x,q x)=0:=by simp [G0,Wi,amplitude]
  have J:=((hasStrictDerivAt_inv N).comp_hasStrictFDerivAt x R)
  have Z:HasStrictFDerivAt (fun z=>Wi (g z) (p z,q z)/Wr (g z) (p z,q z)) (0:X→L[ℝ]ℝ) x:=by
    simpa only [div_eq_mul_inv,Function.comp_apply] using weak_zero_mul I I0 J
  simpa only [extra,smul_zero] using Z.arctan.const_mul 4

theorem dressing_strict_zero (G:HasStrictFDerivAt g dg x)(G0:g x=0)
    (P:HasStrictFDerivAt p dp x)(Q:HasStrictFDerivAt q dq x):
    HasStrictFDerivAt (fun z=>BES.theta (g z) (p z) (q z)) (0:X→L[ℝ]ℝ) x:=by
  let f:=fun z:X=>(g z,(p z,q z))
  have F:HasStrictFDerivAt f (dg.prod (dp.prod dq)) x:=G.prodMk (P.prodMk Q)
  have A:HasStrictFDerivAt (fun z:ℝ×(ℝ×ℝ)=>BES.theta z.1 z.2.1 z.2.2) (0:(ℝ×(ℝ×ℝ))→L[ℝ]ℝ) (f x):=by
    unfold f
    rw [G0]
    exact actual_theta_strict_zero (p x) (q x)
  have H:=A.comp x F
  have Z:(0:(ℝ×(ℝ×ℝ))→L[ℝ]ℝ).comp (dg.prod (dp.prod dq))=0:=by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [Z] at H
  exact H

theorem scatter_strict_jet (G:HasStrictFDerivAt g dg x)(G0:g x=0)
    (T:HasStrictFDerivAt t dt x)(S:HasStrictFDerivAt s ds x):
    HasStrictFDerivAt (fun z=>scatterLog (g z) (t z) (s z))
      ((1/(1+(t x-s x)^2)) • (dt-ds)) x:=by
  have A:=((physicalU_strict_jet G G0 T).sub (physicalU_strict_jet G G0 S)).arctan
  have B:HasStrictFDerivAt (fun z=>Real.arctan (physicalU (g z) (t z)-physicalU (g z) (s z)))
      ((1/(1+(t x-s x)^2)) • (dt-ds)) x:=by
    simpa only [G0,physicalU_zero,Pi.sub_apply] using A
  obtain ⟨dp,P⟩:=momentum_strict_jet T
  obtain ⟨dq,Q⟩:=momentum_strict_jet S
  have C:=dressing_strict_zero G G0 P Q
  have D:=extra_strict_zero G G0 P Q
  have E:HasStrictFDerivAt (fun z=>extra (g z) (momentum (t z),momentum (s z))/2) (0:X→L[ℝ]ℝ) x:=by
    convert D.const_mul (1/2:ℝ) using 1
    · funext y;ring
    · simp
  simpa only [scatterLog,add_zero,sub_zero] using (B.fun_add C).fun_sub E

#print axioms scatter_strict_jet
end AdS5CFT4.Perturbative.SL2.Finite
