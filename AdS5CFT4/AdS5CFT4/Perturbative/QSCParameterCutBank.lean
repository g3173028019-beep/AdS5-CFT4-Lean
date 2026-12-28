import AdS5CFT4.Perturbative.QSCParameterPolynomialUpper
import AdS5CFT4.Perturbative.QSCGluingActualPacket

/-! Actual cut boundary Q profiles in a common scaled
coordinate s=t/(2g). The physical rapidity and
coupling vary together; the constructed mixed matrix
is evaluated on the true upper domain throughout. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set
open AdS5CFT4.Perturbative.QSC.ShortCut (upperRoot)
open AdS5CFT4.Perturbative.QSC.Gluing

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem upperRoot_scaled(g:ℝ)(G:0<g)(s:ℝ):upperRoot g (2*g*s)=upperRoot 1 (2*s):=by
  have J:2*g*s/(2*g)=2*s/(2*1):=by field_simp [G.ne']
  apply Complex.ext
  · exact J
  · change Real.sqrt (1-(2*g*s/(2*g))^2)=Real.sqrt (1-(2*s/(2*1))^2)
    rw [J]

def fixedBankRoot(b:Bool)(s:ℝ):ℂ:=
  if b then (upperRoot 1 (2*s))⁻¹ else upperRoot 1 (2*s)

theorem fixedBankRoot_ne(b:Bool)(s:ℝ):fixedBankRoot b s≠0:=by
  cases b
  · exact upperRoot_ne_all 1 zero_lt_one _
  · exact inv_ne_zero (upperRoot_ne_all 1 zero_lt_one _)

theorem fixedBankRoot_cont(b:Bool):Continuous (fixedBankRoot b):=by
  have C:Continuous (fun s:ℝ   =>   upperRoot 1 (2*s)):=(upperRoot_continuous_all 1).comp (continuous_const.mul continuous_id)
  cases b
  · exact C
  · exact C.inv₀ (fun s   =>   upperRoot_ne_all 1 zero_lt_one _)

theorem KonishiTrialFamily.fixedBankP_cont(T:KonishiTrialFamily E)(b:Bool):
    Continuous (fun q:E × ℝ   =>   trialBankP (T.g q.1) (T.d q.1) (T.c q.1) b (2*T.g q.1*q.2)):=by
  let x:E × ℝ → ℂ:=fun q  =>  fixedBankRoot b q.2
  have XC:Continuous x:=(fixedBankRoot_cont b).comp continuous_snd
  have X0:∀q,x q≠0:=fun q  =>  fixedBankRoot_ne b q.2
  let v:E × ℝ → ℂ:=fun q  =>  (x q)⁻¹
  have VC:Continuous v:=XC.inv₀ X0
  have V0:∀q,v q≠0:=fun q  =>  inv_ne_zero (X0 q)
  apply continuous_pi
  intro a
  have A:Continuous (fun q:E × ℝ  =>  v q^(kinMInt a)):=VC.zpow₀ _ (fun q  =>  Or.inl (V0 q))
  let w:E × ℝ → ℂ:=fun q  =>  v q^2
  have W:Continuous w:=VC.pow 2
  let f:E × ℂ → ℂ:=fun q  =>  trialLaurent (T.g q.1) (T.d q.1) (T.c q.1) a q.2
  let map:E × ℝ → E × ℂ:=fun q  =>  (q.1,w q)
  have FC:Continuous f:=T.fCont a
  have MC:Continuous map:=continuous_fst.prodMk W
  have B:Continuous (f ∘ map):=FC.comp MC
  have H:Continuous (fun q:E × ℝ  =>  v q^(kinMInt a)*(f ∘ map) q):=A.mul B
  have J:(fun q:E × ℝ  =>  trialBankP (T.g q.1) (T.d q.1) (T.c q.1) b (2*T.g q.1*q.2) a)=
      (fun q:E × ℝ  =>  v q^(kinMInt a)*(f ∘ map) q):=by
    funext q
    unfold trialBankP laurentAtRoot v x fixedBankRoot f map w
    rw [upperRoot_scaled _ (T.gPos q.1)]
    rfl
  rw [J]
  exact H

theorem ContinuousPhysicalTrials.fixedHalf_cont {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T):
    Continuous (fun q:E × ℝ   =>   (S.trial q.1).mixed.Q (((2*T.g q.1*q.2:ℝ):ℂ)+I/2)):=by
  let v:E × ℝ  →  E × ℂ:=fun q   =>   (q.1,((2*T.g q.1*q.2:ℝ):ℂ)+I/2)
  have V0:Continuous (fun q:E × ℝ   =>   2*T.g q.1*q.2):=
    (continuous_const.mul (T.gCont.comp continuous_fst)).mul continuous_snd
  have V:Continuous v:=continuous_fst.prodMk ((Complex.continuous_ofReal.comp V0).add continuous_const)
  have M:MapsTo v Set.univ (paramUpper E):=by
    intro q _
    exact ⟨Set.mem_univ _,by norm_num [v,Complex.add_im]⟩
  rw [←continuousOn_univ]
  exact S.mixedCont.comp V.continuousOn M

def ContinuousPhysicalTrials.scaledCutQ {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T)(b:Bool)(x:E)(s:ℝ):Vec4:=
  trialCutQ (S.trial x) b (2*T.g x*s)

theorem ContinuousPhysicalTrials.fixedCut_cont {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T)(b:Bool):
    Continuous (fun q:E × ℝ   =>   S.scaledCutQ b q.1 q.2):=by
  let P:E × ℝ → Vec4:=fun q  =>  trialBankP (T.g q.1) (T.d q.1) (T.c q.1) b (2*T.g q.1*q.2)
  let R:E × ℝ → Vec4:=fun q  =>  chiAction (P q)
  let Q:E × ℝ → Mat4:=fun q  =>  (S.trial q.1).mixed.Q (((2*T.g q.1*q.2:ℝ):ℂ)+I/2)
  have PC:Continuous P:=T.fixedBankP_cont b
  have RC:Continuous R:=chiAction_continuous.comp PC
  have QC:Continuous Q:=S.fixedHalf_cont
  let map:E × ℝ → Vec4 × Mat4:=fun q => (R q,Q q)
  let f:Vec4 × Mat4 → Vec4:=fun p => downQ p.1 p.2
  have M:Continuous map:=RC.prodMk QC
  have F:Continuous f:=actual_downQ_continuous
  have C:Continuous (f ∘ map):=F.comp M
  exact C

theorem ContinuousPhysicalTrials.fixedCut_entry_cont {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T)(b:Bool)(i:Fin 4):
    Continuous (fun q:E × ℝ   =>   S.scaledCutQ b q.1 q.2 i):=
  (continuous_apply i).comp (S.fixedCut_cont b)

#print axioms KonishiTrialFamily.fixedBankP_cont
#print axioms ContinuousPhysicalTrials.fixedCut_cont
end AdS5CFT4.Perturbative.QSC.MixedQ
