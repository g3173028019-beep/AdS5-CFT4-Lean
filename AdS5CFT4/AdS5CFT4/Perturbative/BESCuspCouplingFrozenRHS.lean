import AdS5CFT4.Perturbative.BESCuspCouplingFixedSource

/-! The complete physical BES right-hand side with the actual state
frozen. Its derivative is in L², not assumed bounded. Actual moving
state derivative will then follow by the resolvent estimate. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false

def frozenSource(a:ℝ)(b:B)(t:ℝ):ℝ:=Kfull a t 0-4*a^2*fixedApply a b t
def frozenJet(a:ℝ)(b:B)(t:ℝ):ℝ:=KfullJet a t 0-8*a*fixedApply a b t-4*a^2*fixedApplyJet a b t

theorem actual_frozen_source_jet(a:ℝ)(b:B)(t:ℝ):
    HasDerivAt (fun g=>frozenSource g b t) (frozenJet a b t) a:=by
  have U:HasDerivAt (fun g:ℝ=>4*g^2) (8*a) a:=by
    convert ((hasDerivAt_id' a).pow 2).const_mul 4 using 1 <;>ring
  have J:=(actual_Kfull_g_jet a t 0).sub (U.mul (actual_fixedApply_g_jet a b t))
  unfold frozenSource frozenJet
  convert J using 1 <;>ring

set_option backward.isDefEq.respectTransparency true in
theorem frozenJet_meas(a:ℝ)(b:B):Measurable (frozenJet a b):=by
  unfold frozenJet fixedApply
  have D:Measurable (fun t:ℝ=>(t,(0:ℝ))):=measurable_id.prodMk measurable_const
  have C:= (KfullJet_meas a).comp D
  change Measurable (fun t:ℝ=>KfullJet a t 0) at C
  exact (C.sub (measurable_const.mul (Happly_cont _ _).measurable)).sub
    (measurable_const.mul (fixedApplyJet_meas a b))

def frozenCap(g:ℝ)(b:B):ℝ:=couplingJetCap (|g|+1)+
  8*(|g|+1)*localCap g*massHalf*‖BtoH b‖+
  4*(|g|+1)^2*couplingJetCap (|g|+1)*‖b‖*linearThermalMoment

theorem frozenCap_nonneg(g:ℝ)(b:B):0≤frozenCap g b:=by
  unfold frozenCap
  positivity [couplingJetCap_nonneg (show 0≤|g|+1 by positivity),localCap_nonneg g,massHalf_nonneg,linearThermalMoment_nonneg]

theorem frozenJet_bound{g a:ℝ}(A:|a|≤|g|+1)(b:B)(t:ℝ):
    |frozenJet a b t|≤frozenCap g b*(1+|t|):=by
  let G:=|g|+1
  have G0:0≤G:=by positivity
  have C0:0≤couplingJetCap G:=couplingJetCap_nonneg G0
  have P:|fixedApply a b t|≤localCap g*massHalf*‖BtoH b‖:=
    (Happly_bound _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (localCap_bound g a A) massHalf_nonneg) (norm_nonneg _))
  have Q:|8*a*fixedApply a b t|≤8*G*localCap g*massHalf*‖BtoH b‖:=by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<8)]
    calc
      _≤(8*G)*(localCap g*massHalf*‖BtoH b‖):=
        mul_le_mul (mul_le_mul_of_nonneg_left A (by norm_num)) P (abs_nonneg _) (by positivity)
      _=_:=by ring
  have U:|4*a^2*fixedApplyJet a b t|≤
      4*G^2*couplingJetCap G*‖b‖*linearThermalMoment*(1+|t|):=by
    rw [abs_mul,abs_of_nonneg (by positivity:0≤4*a^2)]
    have J:a^2≤G^2:=by rw [←sq_abs a];exact pow_le_pow_left₀ (abs_nonneg _) A _
    have D:=fixedApplyJet_bound A b t
    calc
      _≤(4*G^2)*(couplingJetCap G*‖b‖*linearThermalMoment*(1+|t|)):=
        mul_le_mul (mul_le_mul_of_nonneg_left J (by norm_num)) D (abs_nonneg _) (by positivity [linearThermalMoment_nonneg])
      _=_:=by ring
  have R:=KfullJet_bound A t 0
  rw [abs_zero,add_zero] at R
  unfold frozenJet
  have T:|KfullJet a t 0-8*a*fixedApply a b t-4*a^2*fixedApplyJet a b t|≤
    couplingJetCap G*(1+|t|)+8*G*localCap g*massHalf*‖BtoH b‖+
      4*G^2*couplingJetCap G*‖b‖*linearThermalMoment*(1+|t|):=by
    have X:=abs_sub (KfullJet a t 0) (8*a*fixedApply a b t)
    have Y:=abs_sub (KfullJet a t 0-8*a*fixedApply a b t) (4*a^2*fixedApplyJet a b t)
    linarith only [X,Y,R,Q,U]
  apply T.trans
  have Z:0≤(8*G*localCap g*massHalf*‖BtoH b‖)*|t|:=by positivity [localCap_nonneg g,massHalf_nonneg]
  unfold frozenCap
  change _≤(couplingJetCap G+8*G*localCap g*massHalf*‖BtoH b‖+
      4*G^2*couplingJetCap G*‖b‖*linearThermalMoment)*(1+|t|)
  linarith only [Z]

theorem frozenJet_memLp(g:ℝ)(b:B):MemLp (frozenJet g b) 2 thermalMeasure:=by
  apply (memLp_two_iff_integrable_sq (frozenJet_meas g b).aestronglyMeasurable).mpr
  apply (thermal_abs_square_L1.const_mul ((frozenCap g b)^2)).mono'
  · exact ((frozenJet_meas g b).pow_const 2).aestronglyMeasurable
  · apply ae_of_all
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    have H:=pow_le_pow_left₀ (abs_nonneg _) (frozenJet_bound (show |g|≤|g|+1 by linarith) b t) 2
    exact H.trans_eq (by ring)

def frozenJetH(g:ℝ)(b:B):H:=(frozenJet_memLp g b).toLp (frozenJet g b)

def frozenH(g:ℝ)(b:B):H:=weightedForcing g-(4*g^2)•HOp (fullKernel g) (BtoH b)

theorem frozenH_rep(g:ℝ)(b:B):frozenH g b=ᵐ[thermalMeasure] frozenSource g b:=by
  unfold frozenH
  filter_upwards [Lp.coeFn_sub (weightedForcing g) ((4*g^2)•HOp (fullKernel g) (BtoH b)),
    Lp.coeFn_smul (4*g^2) (HOp (fullKernel g) (BtoH b)),HOp_ae (fullKernel g) (BtoH b),
    BoundedContinuousFunction.coeFn_toLp 2 thermalMeasure ℝ (potential (fullKernel g))] with t A B C D
  rw [A]
  change weightedForcing g t-((4*g^2)•HOp (fullKernel g) (BtoH b)) t=_
  unfold weightedForcing
  change (BtoH (potential (fullKernel g))) t=(potential (fullKernel g)) t at D
  rw [B,D]
  change (potential (fullKernel g)) t-4*g^2*(HOp (fullKernel g) (BtoH b)) t=_
  rw [C]
  rfl

#print axioms frozenJet_memLp
#print axioms frozenH_rep
end AdS5CFT4.Perturbative.BES.Cusp
