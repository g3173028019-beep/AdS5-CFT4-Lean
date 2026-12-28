import AdS5CFT4.Moduli.HMRebuiltStripWide
import Mathlib.Topology.Order.IntermediateValue
/-! Actual single-sided and two-sided competing saddles at fixed matched
radial UV wall R. No assertion about globally minimal surface topology.
The crossing is found on a portion of the true HM branch whose
turning parameter approaches critical when the strip width diverges. -/
noncomputable section
namespace AdS5CFT4.Moduli.HM
open Real Set Filter MeasureTheory
open scoped Topology Interval
private def clamp(lo hi a:ℝ):ℝ:=max lo (min hi a)
private theorem clamp_bounds {lo hi:ℝ}(lh:lo≤hi)(a:ℝ):clamp lo hi a∈Icc lo hi:=
  ⟨le_max_left _ _,max_le lh (min_le_left _ _)⟩
private theorem clamp_eq {lo hi a:ℝ}(h:a∈Icc lo hi):clamp lo hi a=a:=by
  unfold clamp;rw [min_eq_right h.2,max_eq_right h.1]
theorem wall_continuous {R:ℝ}(R2:2≤R):ContinuousOn (fun a=>wallArea a R) (Ioo critical 1):=by
  intro a ha
  let l:ℝ:=(a+critical)/2;let u:ℝ:=(a+1)/2
  have la:l<a:=by dsimp [l];linarith [ha.1]
  have au:a<u:=by dsimp [u];linarith [ha.2]
  have lc:critical<l:=by dsimp [l];linarith [ha.1]
  have u1:u<1:=by dsimp [u];linarith [ha.2]
  have H0:l≤u:=la.le.trans au.le
  let c:=clamp l u
  have bounds(b:ℝ):c b∈Ioo critical 1:=⟨lc.trans_le (clamp_bounds H0 b).1,((clamp_bounds H0 b).2).trans_lt u1⟩
  have C:Continuous c:=by unfold c clamp;fun_prop
  let F:=fun b t=>wallTip (c b) R*areaElement (c b) (wallTip (c b) R*t)
  have Fcont:Continuous (Function.uncurry F):=by
    let A:=fun p:ℝ×ℝ=>c p.1
    let Y:=fun p:ℝ×ℝ=>wallTip (A p) R*p.2
    have aC:Continuous A:=C.comp continuous_fst
    have yC:Continuous Y:=by unfold Y wallTip;fun_prop
    have D:Continuous (fun p:ℝ×ℝ=>depth (A p) (Y p)):=by unfold depth;fun_prop
    have E:Continuous (fun p:ℝ×ℝ=>tipD (A p) (Y p)):=by unfold tipD d2 depth eps;fun_prop
    have I:Continuous (fun p:ℝ×ℝ=>areaElement (A p) (Y p)):=by
      unfold areaElement
      exact ((D.pow 4).const_mul 2).div E (fun p=>(tipD_pos (bounds p.1).1 (Y p)).ne')
    change Continuous (fun p:ℝ×ℝ=>wallTip (A p) R*areaElement (A p) (Y p))
    exact (show Continuous (fun p:ℝ×ℝ=>wallTip (A p) R) by unfold wallTip;fun_prop).mul I
  have J:Continuous (fun b=>∫t in Icc 0 1,F b t):=continuous_parametric_integral_of_continuous Fcont isCompact_Icc
  have ident(b:ℝ):(∫t in Icc 0 1,F b t)=wallArea (c b) R:=by
    rw [setIntegral_congr_set (f:=F b) Ioc_ae_eq_Icc.symm,←intervalIntegral.integral_of_le zero_le_one]
    unfold F;rw [intervalIntegral.integral_const_mul]
    change wallTip (c b) R • (∫t in (0:ℝ)..1,areaElement (c b) (wallTip (c b) R*t))=wallArea (c b) R
    rw [intervalIntegral.smul_integral_comp_mul_left]
    simp [wallArea]
  have J':ContinuousAt (fun b=>∫t in Icc 0 1,F b t) a:=J.continuousAt
  have H':(fun b=>∫t in Icc 0 1,F b t)=ᶠ[𝓝 a] fun b=>wallArea b R:=by
    filter_upwards [Ioo_mem_nhds la au] with b hb
    rw [ident,show c b=b from clamp_eq ⟨hb.1.le,hb.2.le⟩]
  exact (J'.congr_of_eventuallyEq H'.symm).continuousWithinAt
theorem wallArea_unbounded {R:ℝ}(R2:2≤R):
    Tendsto (fun a=>wallArea a R) (𝓝[>] critical) atTop:=by
  have e:0<eng critical:=mul_pos critical_pos (sqrt_pos.mpr (by linarith [crit_fourth]))
  have L:=clock_normalized R2
  have W:=wall_clock_diverges R2
  have p:∀ᶠ a in 𝓝[>] critical,eng critical/2<wallArea a R/wallClock a R:=L.eventually_const_lt (by linarith)
  have v:=W.const_mul_atTop (show 0<eng critical/2 by positivity)
  apply tendsto_atTop_mono' _ _ v
  filter_upwards [p,W.eventually_gt_atTop 0] with a cmp pos
  exact ((lt_div_iff₀ pos).mp cmp).le
theorem crossing_exists {R B a0:ℝ}(R2:2≤R)(ha:a0∈Ioo critical 1)(big:wallArea a0 R<B):
    ∃a∈Ioo critical a0,wallArea a R=B:=by
  have h:=wallArea_unbounded R2
  have s:∀ᶠ a in 𝓝[>] critical, a∈Ioo critical a0 ∧ B<wallArea a R:=by
    filter_upwards [Ioo_mem_nhdsGT ha.1,h.eventually_gt_atTop B] with a ha hb;exact ⟨ha,hb⟩
  obtain ⟨a,ha1,ha2⟩:=s.exists
  have C:ContinuousOn (fun b=>wallArea b R) (Icc a a0):=(wall_continuous R2).mono (fun b hb=>⟨ha1.1.trans_le hb.1,hb.2.trans_lt ha.2⟩)
  have J:=intermediate_value_Icc' ha1.2.le C
  obtain ⟨b,hb,hval⟩:=J (show B∈Icc (wallArea a0 R) (wallArea a R) from ⟨big.le,ha2.le⟩)
  have lt:b<a0:=by by_contra! e;have ba:b=a0:=le_antisymm hb.2 e;rw [ba] at hval;linarith
  exact ⟨b,⟨ha1.1.trans_le hb.1,lt⟩,hval⟩
theorem two_candidate_crossing {R a0:ℝ}(R2:2≤R)(ha:a0∈Ioo critical 1):
    ∀ᶠ b in 𝓝[<] (1:ℝ),∃a∈Ioo critical a0,
      4*wallArea a R=4*Strip.halfArea b (1/R):=by
  have ep:0<1/R:=by positivity
  have eh:1/R≤1/2:=by apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr;linarith
  have W:=Strip.width_unbounded ep eh
  have C:=Strip.wide_volume ep eh
  have p:=C.eventually_const_lt (show (1/2:ℝ)<1 by norm_num)
  have v:=W.const_mul_atTop (show 0<(1/2:ℝ) by norm_num)
  filter_upwards [p,W.eventually_gt_atTop 0,v.eventually_gt_atTop (wallArea a0 R)] with b cmp wp large
  have big:wallArea a0 R<Strip.halfArea b (1/R):=large.trans ((lt_div_iff₀ wp).mp cmp)
  obtain ⟨a,ha1,hval⟩:=crossing_exists R2 ha big
  exact ⟨a,ha1,by rw [hval]⟩
theorem crossing_speed {R:ℝ}(R2:2≤R)(a:ℝ→ℝ)
    (A:Tendsto a (𝓝[<] 1) (𝓝[>] critical))
    (eq:∀ᶠ b in 𝓝[<] (1:ℝ),wallArea (a b) R=Strip.halfArea b (1/R)):
    Tendsto (fun b=>wallTime (a b) R/(2*Strip.halfWidth b (1/R))) (𝓝[<] 1)
      (𝓝 (1/(2*eng critical))):=by
  have ep:0<1/R:=by positivity
  have eh:1/R≤1/2:=by apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr;linarith
  have S:=Strip.wide_volume ep eh
  have e:0<eng critical:=mul_pos critical_pos (sqrt_pos.mpr (by linarith [crit_fourth]))
  have H := (clock_normalized R2).div (physical_clock R2) (by norm_num: (1:ℝ)≠0)
  rw [div_one] at H
  have H':Tendsto (fun b=>wallArea (a b) R/wallTime (a b) R) (𝓝[<] 1) (𝓝 (eng critical)):=by
    have V:=(wall_clock_diverges R2).comp A
    have P:=(physical_clock R2).comp A
    have K:=H.comp A
    apply K.congr'
    filter_upwards [V.eventually_gt_atTop 0,P.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with b vb pb
    change 0<wallClock (a b) R at vb
    change 0<wallTime (a b) R/wallClock (a b) R at pb
    have p:0<wallTime (a b) R:=(div_pos_iff_of_pos_right vb).mp pb
    change (wallArea (a b) R/wallClock (a b) R)/(wallTime (a b) R/wallClock (a b) R)=_
    field_simp [vb.ne',p.ne'] <;>ring
  have j:=((S.div H' e.ne').div_const 2)
  have val:1/eng critical/2=1/(2*eng critical):=by ring
  rw [val] at j
  apply j.congr'
  filter_upwards [eq,(Strip.width_unbounded ep eh).eventually_gt_atTop 0,H'.eventually_const_lt e] with b hb wb pb
  have ta:wallArea (a b) R≠0:=by
    intro z;rw [z,zero_div] at pb;exact lt_irrefl _ pb
  have p:wallTime (a b) R≠0:=by
    intro z;rw [z,div_zero] at pb;exact lt_irrefl _ pb
  change (Strip.halfArea b (1/R)/Strip.halfWidth b (1/R))/(wallArea (a b) R/wallTime (a b) R)/2=_
  rw [←hb]
  field_simp [ta,p,wb.ne'] <;>ring
theorem crossing_branch_tends {R a0:ℝ}(R2:2≤R)(ha:a0∈Ioo critical 1)(a:ℝ→ℝ)
    (range:∀ᶠ b in 𝓝[<] (1:ℝ),a b∈Ioo critical a0)
    (eq:∀ᶠ b in 𝓝[<] (1:ℝ),wallArea (a b) R=Strip.halfArea b (1/R)):
    Tendsto a (𝓝[<] 1) (𝓝[>] critical):=by
  have ep:0<1/R:=by positivity
  have eh:1/R≤1/2:=by apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr;linarith
  have W:=Strip.width_unbounded ep eh
  have C:=Strip.wide_volume ep eh
  have p:=C.eventually_const_lt (show (1/2:ℝ)<1 by norm_num)
  have v:=W.const_mul_atTop (show 0<(1/2:ℝ) by norm_num)
  have large:Tendsto (fun b=>Strip.halfArea b (1/R)) (𝓝[<] 1) atTop:=by
    apply tendsto_atTop_mono' _ _ v
    filter_upwards [p,W.eventually_gt_atTop 0] with b cmp wp
    exact ((lt_div_iff₀ wp).mp cmp).le
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply tendsto_order.mpr;constructor
    · intro b hb;filter_upwards [range] with t r;exact hb.trans r.1
    · intro b hb
      by_cases ba:a0≤b
      · filter_upwards [range] with t r;exact r.2.trans_le ba
      · have Cb:ContinuousOn (fun x=>wallArea x R) (Icc b a0):=(wall_continuous R2).mono (fun x hx=>⟨hb.trans_le hx.1,hx.2.trans_lt ha.2⟩)
        obtain ⟨M,HM⟩:=isCompact_Icc.bddAbove_image Cb
        filter_upwards [range,eq,large.eventually_gt_atTop M] with t r h L
        by_contra! T
        have B:=HM ⟨a t,⟨T,r.2.le⟩,rfl⟩
        change wallArea (a t) R≤M at B;rw [h] at B
        exact (not_lt_of_ge B) L
  · filter_upwards [range] with b hb;exact hb.1
#print axioms crossing_branch_tends
#print axioms crossing_exists
#print axioms two_candidate_crossing
#print axioms crossing_speed
end AdS5CFT4.Moduli.HM
