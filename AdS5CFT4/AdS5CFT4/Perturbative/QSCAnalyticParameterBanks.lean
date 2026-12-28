import AdS5CFT4.Perturbative.QSCAnalyticCutNonzero
import AdS5CFT4.Perturbative.QSCParameterCutBank

/-! The analytic Laurent family need not extend outside
its actual radius. Clamp the auxiliary real coordinate
to the physical cut only; this leaves every physical
boundary value unchanged and keeps both bank roots on
the real unit circle. Joint continuity therefore uses
the genuine analytic f-disk, not a polynomial extension
beyond its domain. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Metric
open AdS5CFT4.Perturbative.QSC.ShortCut (upperRoot)

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def cutClamp(s:ℝ):ℝ:=max (-1) (min 1 s)

theorem cutClamp_bounds(s:ℝ):-1≤cutClamp s ∧ cutClamp s≤1:=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem cutClamp_eq(s:ℝ)(A:-1≤s)(B:s≤1):cutClamp s=s:=by
  unfold cutClamp
  rw [min_eq_right B,max_eq_right A]
theorem cutClamp_cont:Continuous cutClamp:=continuous_const.max (continuous_const.min continuous_id)

theorem upperRoot_scaled_unit(s:ℝ)(A:-1≤s)(B:s≤1):‖upperRoot 1 (2*s)‖=1:=by
  have re0:(upperRoot 1 (2*s)).re=s:=by change 2*s/(2*1)=s;ring
  have im0:(upperRoot 1 (2*s)).im=Real.sqrt (1-s^2):=by
    change Real.sqrt (1-(2*s/(2*1))^2)=Real.sqrt (1-s^2)
    congr 1
    ring
  have N:0≤1-s^2:=by nlinarith
  have V:Complex.normSq (upperRoot 1 (2*s))=1:=by
    rw [Complex.normSq_apply,re0,im0,Real.mul_self_sqrt N]
    ring
  rw [Complex.normSq_eq_norm_sq] at V
  nlinarith [norm_nonneg (upperRoot 1 (2*s))]

theorem fixedBankRoot_norm(b:Bool)(s:ℝ)(A:-1≤s)(B:s≤1):‖fixedBankRoot b s‖=1:=by
  cases b
  · exact upperRoot_scaled_unit s A B
  · change ‖(upperRoot 1 (2*s))⁻¹‖=1
    rw [norm_inv,upperRoot_scaled_unit s A B,inv_one]

theorem AnalyticTrialFamily.clampedBankP_cont(T:AnalyticTrialFamily E)(b:Bool):
    Continuous (fun q:E × ℝ => analyticBankP (T.g q.1) (T.f q.1) b (2*T.g q.1*cutClamp q.2)):=by
  let x:E × ℝ  →  ℂ:=fun q => fixedBankRoot b (cutClamp q.2)
  have XC:Continuous x:=(fixedBankRoot_cont b).comp (cutClamp_cont.comp continuous_snd)
  have X0:∀q,x q≠0:=fun q => fixedBankRoot_ne b (cutClamp q.2)
  have X1:∀q,‖x q‖=1:=fun q => fixedBankRoot_norm b _ (cutClamp_bounds q.2).1 (cutClamp_bounds q.2).2
  let v:E × ℝ  →  ℂ:=fun q => (x q)⁻¹
  have VC:Continuous v:=XC.inv₀ X0
  have V0:∀q,v q≠0:=fun q => inv_ne_zero (X0 q)
  have V1:∀q,‖v q‖=1:=by intro q;unfold v;rw [norm_inv,X1,inv_one]
  apply continuous_pi
  intro a
  have A:Continuous (fun q:E × ℝ => v q^(kinMInt a)):=VC.zpow₀ _ (fun q => Or.inl (V0 q))
  let w:E × ℝ  →  ℂ:=fun q => v q^2
  have W:Continuous w:=VC.pow 2
  let f:E × ℂ  →  ℂ:=fun q => T.f q.1 a q.2
  let map:E × ℝ  →  E × ℂ:=fun q => (q.1,w q)
  have FC:ContinuousOn f (paramDisk E T.radius):=T.fCont a
  have MC:Continuous map:=continuous_fst.prodMk W
  have M:MapsTo map Set.univ (paramDisk E T.radius):=by
    intro q _
    refine ⟨Set.mem_univ _,?_⟩
    change w q∈closedBall 0 T.radius
    rw [mem_closedBall,dist_eq_norm,sub_zero]
    unfold w
    rw [norm_pow,V1,one_pow]
    exact T.radiusOne.le
  have B0:ContinuousOn (f ∘ map) Set.univ:=FC.comp MC.continuousOn M
  have B:Continuous (f ∘ map):=continuousOn_univ.mp B0
  have H:Continuous (fun q:E × ℝ => v q^(kinMInt a)*(f ∘ map) q):=A.mul B
  have J:(fun q:E × ℝ => analyticBankP (T.g q.1) (T.f q.1) b (2*T.g q.1*cutClamp q.2) a)=
      (fun q:E × ℝ => v q^(kinMInt a)*(f ∘ map) q):=by
    funext q
    unfold analyticBankP laurentAtRoot v x fixedBankRoot f map w
    rw [upperRoot_scaled _ (T.gPos q.1)]
    rfl
  rw [J]
  exact H

theorem ContinuousAnalyticTrials.clampedHalf_cont {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T):
    Continuous (fun q:E × ℝ => (S.trial q.1).mixed.Q (((2*T.g q.1*cutClamp q.2:ℝ):ℂ)+I/2)):=by
  let v:E × ℝ  →  E × ℂ:=fun q => (q.1,((2*T.g q.1*cutClamp q.2:ℝ):ℂ)+I/2)
  have V0:Continuous (fun q:E × ℝ => 2*T.g q.1*cutClamp q.2):=
    (continuous_const.mul (T.gCont.comp continuous_fst)).mul (cutClamp_cont.comp continuous_snd)
  have V:Continuous v:=continuous_fst.prodMk ((Complex.continuous_ofReal.comp V0).add continuous_const)
  have M:MapsTo v Set.univ (paramUpper E):=by
    intro q _
    exact ⟨Set.mem_univ _,by norm_num [v,Complex.add_im]⟩
  rw [←continuousOn_univ]
  exact S.mixedCont.comp V.continuousOn M

def ContinuousAnalyticTrials.scaledCutQ {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)(b:Bool)(x:E)(s:ℝ):Vec4:=
  analyticTrialCutQ (S.trial x) b (2*T.g x*cutClamp s)

theorem ContinuousAnalyticTrials.scaledCut_cont {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)(b:Bool):
    Continuous (fun q:E × ℝ => S.scaledCutQ b q.1 q.2):=by
  let P:E × ℝ  →  Vec4:=fun q => analyticBankP (T.g q.1) (T.f q.1) b (2*T.g q.1*cutClamp q.2)
  let R:E × ℝ  →  Vec4:=fun q => chiAction (P q)
  let Q:E × ℝ  →  Mat4:=fun q => (S.trial q.1).mixed.Q (((2*T.g q.1*cutClamp q.2:ℝ):ℂ)+I/2)
  have PC:Continuous P:=T.clampedBankP_cont b
  have RC:Continuous R:=chiAction_continuous.comp PC
  have QC:Continuous Q:=S.clampedHalf_cont
  let map:E × ℝ  →  Vec4 × Mat4:=fun q => (R q,Q q)
  let f:Vec4 × Mat4  →  Vec4:=fun p => downQ p.1 p.2
  have M:Continuous map:=RC.prodMk QC
  have F:Continuous f:=actual_downQ_continuous
  have C:Continuous (f ∘ map):=F.comp M
  exact C

theorem ContinuousAnalyticTrials.scaledCut_entry_cont {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)(b:Bool)(i:Fin 4):
    Continuous (fun q:E × ℝ => S.scaledCutQ b q.1 q.2 i):=
  (continuous_apply i).comp (S.scaledCut_cont b)

#print axioms AnalyticTrialFamily.clampedBankP_cont
#print axioms ContinuousAnalyticTrials.scaledCut_cont
end AdS5CFT4.Perturbative.QSC.MixedQ
