import AdS5CFT4.Gauge.BulkSoundUnitSource
import AdS5CFT4.Gauge.BulkSoundBranch
import Mathlib.Analysis.Meromorphic.Basic

/-! # Genuine simple complex-frequency sound pole of the sourced master response
All numerator and denominator functions here come from the same regular
Banach construction with independent logarithmic unit-source data. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Complex Set Filter
open scoped Topology ContDiff
def evF (z : Params) := evans z.2 z.1
def evC (z : Params) := (fderiv ℂ evF z) (0,1)
def poleR (z : Params) := -(sourceMoment z.2 z.1)*(profile z.2 z.1 VectorShear.zero)/evC z

theorem ev_sm {z : Params} (ok : good z.2 z.1) : sm z evF := by
  obtain ⟨_,_,a,b,d⟩ := actual_regular ok;unfold sm at a b d ⊢
  unfold evF;simp_rw [evans_split];unfold lead alpha;fun_prop
private theorem evDer {q c : ℂ} (ok : good c q) : HasDerivAt (fun x=>evans x q) (evC (q,c)) c := by
  have d : HasDerivAt (fun x : ℂ=>(q,x)) (0,1) c := (hasDerivAt_const c q).prodMk (hasDerivAt_id' c)
  exact ((ev_sm (z:=(q,c)) ok).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt c d
private theorem evCont {z : Params} (ok : good z.2 z.1) : ContinuousAt evC z :=
  ((ev_sm ok).continuousAt_fderiv (by simp)).clm_apply continuousAt_const

theorem center_dEv {b : ℂ} (hb : b^2=1/3) : evC (0,b)=3*b := by
  have ok:=sound_good hb
  have s:=(actual_regular (z:=(0,b)) ok).2.2.1
  have P : ContDiffAt ℂ ω (fun u : ℂ=>((0:ℂ),u)) b := contDiffAt_const.prodMk contDiffAt_id
  have v:=(s.comp b P).differentiableAt (by simp) |>.hasDerivAt
  have raw := ((((hasDerivAt_id' b).pow 2).const_mul 3).sub_const 1).const_mul (-4:ℂ)
  have h : (fun u : ℂ=>evans u 0)=fun u=>(-4*alpha u)*h1 u 0 := by
    funext u;rw [evans_split];simp [lead]
  have a:=evDer ok;rw [h] at a
  have w:=a.unique (raw.mul v)
  rw [w];change _+(-4*alpha b)*_=_
  rw [center hb,center_moment hb];ring

theorem pole_at {q c : ℂ} (ok : good c q) (ev : evans c q=0) (ne : evC (q,c)≠0) :
    MeromorphicAt (fun s=>finitePart s q) c ∧
    Tendsto (fun s=>(s-c)*finitePart s q) (𝓝[≠] c) (𝓝 (poleR (q,c))) := by
  have P : ContDiffAt ℂ ω (fun z : ℂ=>(q,z)) c := contDiffAt_const.prodMk contDiffAt_id
  have K:=(ev_sm (z:=(q,c)) ok).comp c P
  have H:=(actual_regular (z:=(q,c)) ok).2.1
  have B:=(ContinuousMap.evalCLM ℂ VectorShear.zero).contDiff.contDiffAt.comp _ H |>.comp c P
  obtain ⟨M,Y⟩:=source_analytic (z:=(q,c)) ok
  have N:=(M.comp c P).mul B
  have A:=Y.comp c P
  constructor
  · exact A.analyticAt.meromorphicAt.sub (N.analyticAt.meromorphicAt.div K.analyticAt.meromorphicAt)
  · have dv:=(evDer ok).tendsto_slope
    have l : Tendsto (fun z : ℂ=>evans z q/(z-c)) (𝓝[≠] c) (𝓝 (evC (q,c))) := by
      apply dv.congr';filter_upwards with z;rw [slope_def_field,ev,sub_zero]
    have v:=N.continuousAt.continuousWithinAt (s:={c}ᶜ) |>.tendsto.div l ne
    have a:=((tendsto_id.mono_left nhdsWithin_le_nhds).sub (tendsto_const_nhds (x:=c))).mul
      (A.continuousAt.continuousWithinAt (s:={c}ᶜ)).tendsto
    have k:=a.sub v
    change Tendsto _ _ (𝓝 ((c-c)*sourceY c q VectorShear.zero-(sourceMoment c q*(profile c q VectorShear.zero))/(evC (q,c)))) at k
    rw [sub_self,zero_mul,zero_sub,←neg_div,←neg_mul] at k
    apply k.congr';filter_upwards with v
    change (v-c)*sourceY v q VectorShear.zero-(sourceMoment v q*(profile v q VectorShear.zero)/(evans v q/(v-c)))=_
    unfold finitePart;rw [div_div_eq_mul_div];ring

/-- Both signs b=±1/√3; the residue in the speed chart has a nonsingular
limit -1/(6b). The physical-frequency residue is multiplied by q. -/
theorem two_sound_poles {b : ℂ} (hb : b^2=1/3) :
    ∃ c : ℂ→ℂ,c 0=b ∧ HasDerivAt c (-I/3) 0 ∧
      Tendsto (fun q=>poleR (q,c q)) (𝓝 0) (𝓝 (-1/(6*b))) ∧
      ∀ᶠ q in 𝓝 (0:ℂ),poleR (q,c q)≠0 ∧ MeromorphicAt (fun s=>finitePart s q) (c q) ∧
        Tendsto (fun s=>(s-c q)*finitePart s q) (𝓝[≠] c q) (𝓝 (poleR (q,c q))) := by
  obtain ⟨c,cb,cd,root,_⟩:=sound_branch hb
  have t : Tendsto (fun q : ℂ=>(q,c q)) (𝓝 0) (𝓝 (0,b)) := tendsto_id.prodMk_nhds (cb ▸ cd.continuousAt.tendsto)
  have ok:=sound_good hb
  have ed:= (evCont (z:=(0,b)) ok).tendsto.comp t
  have bne:b≠0 := by intro e;rw [e] at hb;norm_num at hb
  have n : evC (0,b)≠0 := by rw [center_dEv hb];exact mul_ne_zero (by norm_num) bne
  have M:=(source_analytic (z:=(0,b)) ok).1.continuousAt.tendsto.comp t
  have E:=(ContinuousMap.evalCLM ℂ VectorShear.zero).continuous.continuousAt.comp
    (actual_regular (z:=(0,b)) ok).2.1.continuousAt
  have r:= (M.neg.mul (E.tendsto.comp t)).div ed n
  have hr:Tendsto (fun q=>poleR (q,c q)) (𝓝 0) (𝓝 (poleR (0,b))) := r
  have r0 : poleR (0,b)= -1/(6*b) := by
    unfold poleR;rw [center_dEv hb,numerator_at_center hb,(center_actual hb).2.1];change -(1/2:ℂ)*1/(3*b)=_;ring
  rw [r0] at hr
  refine ⟨c,cb,cd,hr,?_⟩
  filter_upwards [root,ed.eventually_ne n,hr.eventually_ne (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) bne))] with q v e R
  exact ⟨R,pole_at v.1 v.2.1 e⟩

#print axioms two_sound_poles
end AdS5CFT4.Gauge.BulkSound
