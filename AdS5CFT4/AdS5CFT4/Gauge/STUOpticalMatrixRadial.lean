import AdS5CFT4.Gauge.STUOpticalMatrixInput
/-! The actual physical Volterra fixed point is equivalent to the
screened three-component first-order EF flux equation on the whole
open exterior. The only inverse radial moment is integrated for
u>0, with its bounded normalized operator already valid at both
endpoints. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUOptical
open Complex Set Filter Matrix Finset MeasureTheory
open ShearVolterra (Seg)
open BulkSound (extn ext_cont ext_val rightOp right_integral primitive_exact)
open scoped Topology BigOperators
abbrev BV:=Volterra.VS
abbrev CV:=Volterra.V
def evalMat(M:Volterra.MS)(u:Seg):Matrix I I ℂ:=fun i j=>M i j u
def evalVec(X:BV)(u:Seg):CV:=fun i=>X i u
theorem eval_act(M:Volterra.MS)(X:BV)(u:Seg):
    evalVec (Volterra.act M X) u=evalMat M u *ᵥ evalVec X u:=by
  ext i;exact Volterra.act_apply M X i u
theorem eval_inverse(P:Params)(u:Seg):
    evalMat (Amap P) u*evalMat (Invmap P) u=1:=by
  ext i j
  have E:=congrArg (fun (M:Mat)=>M i j) (Abar_inverse P u.property).1
  change (∑l:I,Abar P u i l*AbarInv P u l j)=(1:Mat) i j at E
  change (∑l:I,(Abar P u i l:ℂ)*(AbarInv P u l j:ℂ))=(1:Matrix I I ℂ) i j
  fin_cases i <;>fin_cases j <;>norm_num [Matrix.one_apply,Fin.sum_univ_three] at E ⊢ <;>exact_mod_cast E
theorem act_inverse(P:Params)(X:BV):Volterra.act (Amap P) (Volterra.act (Invmap P) X)=X:=by
  ext i u
  change evalVec (Volterra.act (Amap P) (Volterra.act (Invmap P) X)) u i=evalVec X u i
  rw [eval_act,eval_act,Matrix.mulVec_mulVec,eval_inverse,Matrix.one_mulVec]
def Bmap(P:Params):BulkSound.S:=⟨fun u=>(BP P (u:ℝ):ℂ),
  continuous_ofReal.comp ((BPcont P).comp continuous_subtypeVal)⟩
theorem scale_inverse(P:Params)(X:BV):Volterra.scale (Bmap P) (Volterra.scale (invBmap P) X)=X:=by
  ext i u
  rw [Volterra.scalar_apply,Volterra.scalar_apply]
  change (BP P u:ℂ)*((BP P u:ℂ)⁻¹*X i u)=X i u
  rw [←mul_assoc,mul_inv_cancel₀ (ofReal_ne_zero.mpr (BPpos P u.property).ne'),one_mul]
theorem act_scale(M:Volterra.MS)(g:BulkSound.S)(X:BV):
    Volterra.act M (Volterra.scale g X)=Volterra.scale g (Volterra.act M X):=by
  ext i u
  rw [Volterra.act_apply,Volterra.scalar_apply,Volterra.act_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Volterra.scalar_apply];ring
set_option maxHeartbeats 400000 in
theorem fixed_physical(P:Params){s:ℂ}(hs:Volterra.good (input P) s)(a:CV):
    let w:=Volterra.slope (input P) s a
    Volterra.scale (Bmap P) (Volterra.act (Amap P) w)=
      s•(Volterra.act (numerator P) (Volterra.constV a)-
        Volterra.act (Amap P) (Volterra.compwise (BulkSound.rightOp 0) w)-
        Volterra.compwise (RadialRatio.op 1) (Volterra.act (Amap P) w)):=by
  dsimp only
  let w:=Volterra.slope (input P) s a
  have F:=Volterra.fixed (input P) hs a
  change w=s•Volterra.scale (invBmap P) (Volterra.act (Invmap P) (Volterra.act (numerator P) (Volterra.constV a)))+
    s•(-(Volterra.scale (invBmap P) (Volterra.compwise (rightOp 0) w+
      Volterra.act (Invmap P) (Volterra.compwise (RadialRatio.op 1) (Volterra.act (Amap P) w))))) at F
  have B:=congrArg (Volterra.scale (Bmap P)) F
  rw [map_add,map_smul,map_smul,map_neg,scale_inverse,scale_inverse] at B
  have A:=congrArg (Volterra.act (Amap P)) B
  rw [map_add,map_smul,map_smul,map_neg,map_add,act_inverse,act_inverse,act_scale] at A
  exact A.trans (by rw [smul_neg,←sub_eq_add_neg,smul_sub,smul_sub,smul_add];abel)
def Y(P:Params)(s:ℂ)(a:CV)(u:ℝ)(i:I):ℂ:=
  a i-∫t in u..1,extn (Volterra.slope (input P) s a i) t
def wt(P:Params)(s:ℂ)(a:CV):BV:=Volterra.act (Amap P) (Volterra.slope (input P) s a)
def Z(P:Params)(s:ℂ)(a:CV)(u:ℝ)(i:I):ℂ:=
  (∑j:I,(Abar P 1 i j:ℂ)*a j)+∫t in u..1,extn (wt P s a i) t/(t:ℂ)
theorem valueY(P:Params)(s:ℂ)(a:CV)(u:Seg)(i:I):
    Y P s a u i=Volterra.family (input P) s a i u:=by
  unfold Y
  change _=Volterra.constV a i u+Volterra.compwise BulkSound.primitive (Volterra.slope (input P) s a) i u
  simp only [
    Volterra.constant_apply,Volterra.compwise_apply,primitive_exact]
  ring
theorem Yjet(P:Params)(s:ℂ)(a:CV)(u:ℝ)(i:I):
    HasDerivAt (fun t=>Y P s a t i) (extn (Volterra.slope (input P) s a i) u) u:=by
  have C:=ext_cont (Volterra.slope (input P) s a i)
  have D:=intervalIntegral.integral_hasDerivAt_left (a:=u) (b:=1) (C.intervalIntegrable _ _)
    (C.stronglyMeasurableAtFilter ..) C.continuousAt
  apply ((hasDerivAt_const u (a i)).sub D).congr_deriv;ring
theorem Zjet(P:Params)(s:ℂ)(a:CV){u:ℝ}(hu:u∈Set.Ioc 0 1)(i:I):
    HasDerivAt (fun t=>Z P s a t i) (-extn (wt P s a i) u/(u:ℂ)) u:=by
  let f:=fun t:ℝ=>extn (wt P s a i) t/(t:ℂ)
  have M:Measurable f:=(ext_cont _).measurable.div continuous_ofReal.measurable
  have C (t:ℝ) (ht:0<t):ContinuousAt f t:=(ext_cont _).continuousAt.div continuous_ofReal.continuousAt
    (ofReal_ne_zero.mpr ht.ne')
  have J:IntervalIntegrable f volume u 1:=by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hu.2] at ht
    exact (C t (hu.1.trans_le ht.1)).continuousWithinAt
  apply ((intervalIntegral.integral_hasDerivAt_left J M.aestronglyMeasurable.stronglyMeasurableAtFilter (C u hu.1)).const_add _).congr_deriv
  unfold f;ring
theorem actual_radial(P:Params){s:ℂ}(hs:Volterra.good (input P) s)(a:CV)(u:Seg)(hu:0<(u:ℝ))(i:I):
    (black P.Q P.h u:ℝ)*wt P s a i u=
      s*((∑j:I,(Abar P u i j:ℂ)*Y P s a u j)-((u:ℝ):ℂ)*Z P s a u i):=by
  have F:=congrArg (fun W:BV=>W i u) (fixed_physical P hs a)
  simp only [Volterra.scalar_apply,Volterra.act_apply,Pi.smul_apply,Pi.sub_apply,
    ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply,Volterra.compwise_apply,
    Volterra.constant_apply] at F
  have N(j:I):((1-(u:ℝ)):ℂ)*numerator P i j u=Amap P i j u-((u:ℝ):ℂ)*(Abar P 1 i j:ℂ):=
    numerator_identity P i j u
  have R0(j:I):((1-(u:ℝ)):ℂ)*rightOp 0 (Volterra.slope (input P) s a j) u=
      ∫t in (u:ℝ)..1,extn (Volterra.slope (input P) s a j) t:=by
    simpa using right_integral 0 (Volterra.slope (input P) s a j) u
  have R1:((1-(u:ℝ)):ℂ)*RadialRatio.op 1 (wt P s a i) u=
      ((u:ℝ):ℂ)*(∫t in (u:ℝ)..1,extn (wt P s a i) t/(t:ℂ)):=by
    simpa using RadialRatio.genuine 1 (wt P s a i) u hu
  change ((1-(u:ℝ)):ℂ)*RadialRatio.op 1 (wt P s a i) u=_ at R1
  have B:(black P.Q P.h u:ℂ)=((1-(u:ℝ)):ℂ)*(BP P u:ℂ):=by
    change (((1-(u:ℝ))*BP P u:ℝ):ℂ)=_
    push_cast;rfl
  rw [B]
  have WT:wt P s a i u=∑j:I,Amap P i j u*(Volterra.slope (input P) s a j) u:=Volterra.act_apply _ _ _ _
  rw [WT]
  simp only [Y,Z,Bmap,Amap] at F N ⊢
  simp only [ContinuousMap.coe_mk,Fin.sum_univ_three] at F N ⊢
  change (1-(u:ℝ):ℂ)*RadialRatio.op 1 (Volterra.act (Amap P) (Volterra.slope (input P) s a) i) u=_ at R1
  linear_combination ((1-(u:ℝ)):ℂ)*F+s*a 0*N 0+s*a 1*N 1+s*a 2*N 2-
    s*(Abar P u i 0:ℂ)*R0 0-s*(Abar P u i 1:ℂ)*R0 1-s*(Abar P u i 2:ℂ)*R0 2-s*R1
#print axioms fixed_physical
#print axioms actual_radial
end AdS5CFT4.Gauge.STUOptical
