import AdS5CFT4.Gauge.STUOpticalHoloIngoing
import AdS5CFT4.Gauge.FuchsNilpotentFundamental
import AdS5CFT4.Gauge.STUOpticalAllUVRead
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor AdS5CFT4.Gauge.HoloFamily
open scoped Topology
variable {K V:Set ℂ}[CompactSpace K]
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

def holoAd(VK:V⊆K)(Q:Charge)(h u:ℝ):Holo K V (End (End OState)):=
  holoPostCLM (E:=End OState) (F:=End (End OState)) (ContinuousLinearMap.compL ℂ OState OState OState) (holoUV VK Q h u)-
    holoPostCLM (E:=End OState) (F:=End (End OState)) ((ContinuousLinearMap.compL ℂ OState OState OState).flip) (holoUV VK Q h 0)
theorem holo_ad_read(VK:V⊆K)(Q:Charge)(h u:ℝ)(q:K):(holoAd VK Q h u).1 q=
    nilpotentAd (optUVOp Q h (q:ℂ) u) (optUVOp Q h (q:ℂ) 0):=by
  change (holoPostCLM (E:=End OState) (F:=End (End OState)) (ContinuousLinearMap.compL ℂ OState OState OState) (holoUV VK Q h u)).1 q-
    (holoPostCLM (E:=End OState) (F:=End (End OState)) ((ContinuousLinearMap.compL ℂ OState OState OState).flip) (holoUV VK Q h 0)).1 q=_
  rw [holo_post_read,holo_post_read,holo_uv_read,holo_uv_read];rfl
theorem holo_ad_analytic(VK:V⊆K){Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):AnalyticAt ℝ (holoAd VK Q h) 0:=by
  let L: Holo K V (End OState)→L[ℝ]Holo K V (End (End OState)):=(holoPostCLM (E:=End OState) (F:=End (End OState)) (ContinuousLinearMap.compL ℂ OState OState OState)).restrictScalars ℝ
  have A:AnalyticAt ℝ (fun u=>L (holoUV VK Q h u)) 0:=L.analyticAt _ |>.comp (holo_uv_analytic VK hp qp temp)
  exact A.sub analyticAt_const

theorem actual_holo_uv_fundamental(VK:V⊆K)(hV:IsOpen V){Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    ∃Y dY:ℝ→Holo K V (End OState),AnalyticAt ℝ Y 0∧Y 0=holoConst VK (1:End OState)∧∃δ>0,
      ∀t:ℝ,‖t‖<δ→HasDerivAt Y (dY t) t∧∀q:K,t • (dY t).1 q=(optUVOp Q h (q:ℂ) t).comp ((Y t).1 q)-((Y t).1 q).comp (optUVOp Q h (q:ℂ) 0):=by
  have S(n:ℕ)(hn:1≤n)(q:K):IsUnit (FuchsTaylor.shift ((holoAd VK Q h 0).1 q) n):=by
    rw [holo_ad_read];exact nilpotent_ad_shift (optUVOp Q h (q:ℂ) 0) (opt_uv_nilpotent Q h hp (q:ℂ)) n hn
  have Z(q:K):(holoAd VK Q h 0).1 q ((holoConst VK (1:End OState)).1 q)=0:=by
    rw [holo_ad_read]
    change nilpotentAd (optUVOp Q h (q:ℂ) 0) (optUVOp Q h (q:ℂ) 0) (1:End OState)=0
    apply ContinuousLinearMap.ext;intro x;simp [nilpotent_ad_read]
  obtain ⟨Y,dY,YA,Y0,δ,dp,J⟩:=holo_fuchs VK hV (holo_ad_analytic VK hp qp temp) (holoConst VK (1:End OState)) S Z
  refine ⟨Y,dY,YA,Y0,δ,dp,?_⟩
  intro t ht
  have B:=J t ht
  refine ⟨B.1,?_⟩
  intro q
  have E:=congrArg (fun x:Holo K V (End OState)=>x.1 q) B.2
  change t • (dY t).1 q=(holoOp (holoAd VK Q h t) (Y t)).1 q at E
  rw [holo_op_read,holo_ad_read] at E
  apply ContinuousLinearMap.ext;intro x
  rw [E,nilpotent_ad_read];rfl

theorem actual_holo_uv_near_units(VK:V⊆K){Y:ℝ→Holo K V (End OState)}(A:AnalyticAt ℝ Y 0)(Y0:Y 0=holoConst VK (1:End OState)):
    ∃δ>0,∀t:ℝ,‖t‖<δ→∀q:K,IsUnit ((Y t).1 q):=by
  obtain ⟨δ,dp,C⟩:=Metric.continuousAt_iff.mp A.continuousAt (1:ℝ) (by norm_num)
  refine ⟨δ,dp,?_⟩
  intro t ht q
  have B:‖Y t-holoConst VK (1:End OState)‖<1:=by
    have L:=C (by simpa only [dist_zero_right] using ht)
    rwa [dist_eq_norm,Y0] at L
  have F:‖(Y t).1 q-1‖≤‖Y t-holoConst VK (1:End OState)‖:=ContinuousMap.norm_coe_le_norm (Y t-holoConst VK (1:End OState)).1 q
  have N:‖(1:End OState)-(Y t).1 q‖<1:=by rw [norm_sub_rev];exact F.trans_lt B
  have U: IsUnit (1-(1-(Y t).1 q)) := (Units.oneSub (1-(Y t).1 q) N).isUnit
  simpa only [sub_sub_cancel] using U
#print axioms actual_holo_uv_fundamental
#print axioms actual_holo_uv_near_units
end AdS5CFT4.Gauge.STUOpticalAll
