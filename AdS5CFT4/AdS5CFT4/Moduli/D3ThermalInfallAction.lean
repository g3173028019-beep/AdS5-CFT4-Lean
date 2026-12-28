import AdS5CFT4.Moduli.D3ThermalInfallEF
/-! Actual un-gauge-fixed ingoing DBI+WZ action and its first variations,
regular at the finite horizon. Time and radial tangents are independent
here; proper-time normalization is used only after differentiating. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalProbe
open Real Filter Set Matrix Black.Ix
open scoped Topology BigOperators

def efTangent(a b:ℝ)(i:W)(j:Black.Ix):ℝ:=match i,j with
  | Sum.inl _,v=>a
  | Sum.inl _,r=>b
  | Sum.inr i,x j=>if i=j then 1 else 0
  | _,_=>0

def efGram(L H R a b:ℝ):Matrix W W ℝ:=fun i j=>Black.sum5 (fun k=>Black.sum5 (fun l=>
    efTangent a b i k*Black.metric L R (Black.lapse L H R) k l*efTangent a b j l))

def efNorm(L H R a b:ℝ):ℝ:=Black.lapse L H R*a^2-2*a*b

theorem ef_gram_blocks(L H R a b:ℝ):
    efGram L H R a b=Matrix.fromBlocks ((-efNorm L H R a b)•(1:Matrix (Fin 1) (Fin 1) ℝ))
      0 0 ((R^2/L^2)•(1:Matrix (Fin 3) (Fin 3) ℝ)):=by
  ext i j
  rcases i with i|i<;>rcases j with j|j
  · fin_cases i;fin_cases j;simp [efGram,efTangent,Black.sum5,Black.metric,efNorm];ring
  · fin_cases i;simp [efGram,efTangent,Black.sum5,Black.metric]
  · fin_cases j;simp [efGram,efTangent,Black.sum5,Black.metric]
  · simp [efGram,efTangent,Black.sum5,Black.metric,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
    split_ifs <;>simp_all [Matrix.one_apply]

theorem ef_volume {L H R a b:ℝ}(lp:0<L)(rp:0<R):
    sqrt (-(efGram L H R a b).det)=R^3/L^3*sqrt (efNorm L H R a b):=by
  rw [ef_gram_blocks,Matrix.det_fromBlocks_zero₂₁,Matrix.det_smul,Matrix.det_smul,
      Matrix.det_one,Matrix.det_one,Fintype.card_fin,Fintype.card_fin]
  have e: -((-efNorm L H R a b)^1*1*((R^2/L^2)^3*1))=(R^3/L^3)^2*efNorm L H R a b:=by ring
  rw [e,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]

def originalEFAction(T L H R a b:ℝ):ℝ:= -T*sqrt (-(efGram L H R a b).det)+potentialOffset T L H R*a
def efAction(T L H R a b:ℝ):ℝ:= -areaMass T L R*sqrt (efNorm L H R a b)+potentialOffset T L H R*a

theorem true_EF_action {L R:ℝ}(lp:0<L)(rp:0<R)(T H a b:ℝ):
    originalEFAction T L H R a b=efAction T L H R a b:=by
  rw [originalEFAction,ef_volume lp rp,efAction,areaMass]
  ring

def areaMassD(T L R:ℝ):ℝ:=3*T*R^2/L^3
def offsetD(T L R:ℝ):ℝ:=4*T*R^3/L^4

theorem areaMass_jet(T L R:ℝ):HasDerivAt (areaMass T L) (areaMassD T L R) R:=by
  unfold areaMass areaMassD
  apply (((hasDerivAt_pow 3 R).const_mul T).div_const (L^3)).congr_deriv
  ring

theorem offset_jet(T L H R:ℝ):HasDerivAt (potentialOffset T L H) (offsetD T L R) R:=by
  unfold potentialOffset C4 offsetD
  apply ((((hasDerivAt_pow 4 R).sub_const (H^4)).div_const (L^4)).const_mul T).congr_deriv
  ring

def efConjV(T L H R a b:ℝ):ℝ:= -areaMass T L R*(Black.lapse L H R*a-b)/sqrt (efNorm L H R a b)+potentialOffset T L H R
def efConjR(T L H R a b:ℝ):ℝ:=areaMass T L R*a/sqrt (efNorm L H R a b)
def efRadPartial(T L H R a b:ℝ):ℝ:= -areaMassD T L R*sqrt (efNorm L H R a b)-
  areaMass T L R*Black.lapseD L H R*a^2/(2*sqrt (efNorm L H R a b))+offsetD T L R*a

theorem actual_EF_V_momentum {L H R a b:ℝ}(lp:0<L)(rp:0<R)(normp:0<efNorm L H R a b)(T:ℝ):
    HasDerivAt (fun a=>originalEFAction T L H R a b) (efConjV T L H R a b) a:=by
  have jet:HasDerivAt (fun a=>efNorm L H R a b) (2*(Black.lapse L H R*a-b)) a:=by
    unfold efNorm
    apply ((((hasDerivAt_pow 2 a).const_mul (Black.lapse L H R)).sub
      (((hasDerivAt_id a).const_mul 2).mul_const b))).congr_deriv
    simp;ring
  have d:=((jet.sqrt normp.ne').const_mul (-areaMass T L R)).add ((hasDerivAt_id a).const_mul (potentialOffset T L H R))
  have ev:(fun a=>originalEFAction T L H R a b)=fun a=>efAction T L H R a b:=funext (fun a=>true_EF_action lp rp T H a b)
  rw [ev]
  apply d.congr_deriv
  change _=efConjV T L H R a b
  unfold efConjV
  field_simp [(sqrt_pos.mpr normp).ne']
  <;>ring

theorem actual_EF_R_momentum {L H R a b:ℝ}(lp:0<L)(rp:0<R)(normp:0<efNorm L H R a b)(T:ℝ):
    HasDerivAt (originalEFAction T L H R a) (efConjR T L H R a b) b:=by
  have jet:HasDerivAt (efNorm L H R a) (-2*a) b:=by
    unfold efNorm
    apply ((((hasDerivAt_id b).const_mul (2*a)).const_sub (Black.lapse L H R*a^2))).congr_deriv
    ring
  have d:=((jet.sqrt normp.ne').const_mul (-areaMass T L R)).add_const (potentialOffset T L H R*a)
  have ev:originalEFAction T L H R a=efAction T L H R a:=funext (fun b=>true_EF_action lp rp T H a b)
  rw [ev]
  apply d.congr_deriv
  unfold efConjR
  field_simp [(sqrt_pos.mpr normp).ne']
  <;>ring

theorem actual_EF_R_partial {L H R a b:ℝ}(lp:0<L)(rp:0<R)(normp:0<efNorm L H R a b)(T:ℝ):
    HasDerivAt (fun R=>originalEFAction T L H R a b) (efRadPartial T L H R a b) R:=by
  have jet:HasDerivAt (fun R=>efNorm L H R a b) (Black.lapseD L H R*a^2) R:=by
    unfold efNorm
    exact ((Black.lapse_derivative L H rp).mul_const (a^2)).sub_const (2*a*b)
  have d:=((areaMass_jet T L R).neg.mul (jet.sqrt normp.ne')).add ((offset_jet T L H R).mul_const a)
  have ev:(fun R=>originalEFAction T L H R a b)=ᶠ[𝓝 R] (fun R=>efAction T L H R a b):=by
    filter_upwards [eventually_gt_nhds rp] with t tpos
    exact true_EF_action lp tpos T H a b
  apply (d.congr_of_eventuallyEq ev).congr_deriv
  unfold efRadPartial
  simp only [Pi.neg_apply]
  ring
#print axioms true_EF_action
#print axioms actual_EF_V_momentum
#print axioms actual_EF_R_momentum
#print axioms actual_EF_R_partial
end AdS5CFT4.Moduli.ThermalProbe
