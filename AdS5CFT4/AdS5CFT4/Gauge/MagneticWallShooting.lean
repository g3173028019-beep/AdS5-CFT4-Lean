import AdS5CFT4.Gauge.MagneticWallComparison
import Mathlib.Topology.Sequences
/-! # Shooting a complete, nonconstant, two-sided magnetic trajectory
Launch regular initial data increasingly close to the IR corner. Each
trajectory reaches m=6; the travel time diverges. Compactness of the
cross-section and continuous dependence at every positive and negative
time produce a genuine complete strip trajectory (not just formal endpoint
jets). The scale translation is fixed by m(0)=6. Uniqueness of this entire
connecting orbit is not assumed or asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall.Flow
open Real Set Filter
open scoped Topology
theorem translates {x:E} (h:x∈region) (a:ℝ) (g:flow.atTime x a∈region) (t:ℝ):
    flow.atTime (flow.atTime x a) t=flow.atTime x (a+t):=by
  obtain ⟨K,k⟩:=lipschitz
  have d (t:ℝ):HasDerivAt (fun z=>flow.atTime x (a+z)) (ext (flow.atTime x (a+t))) t:=by
    have i:=((M h (a+t)).comp t ((hasDerivAt_id' t).const_add a))
    have j:=((V h (a+t)).comp t ((hasDerivAt_id' t).const_add a))
    change HasDerivAt (fun z=>(m x (a+z),v x (a+z))) ((ext (flow.atTime x (a+t))).1,(ext (flow.atTime x (a+t))).2) t
    simpa [Function.comp_def] using i.prodMk j
  have eq:=ODE_solution_unique_univ (s:=fun _=>univ) (v:=fun _=>ext) (t₀:=0)
    (fun _=>k.lipschitzOnWith) (fun t=>⟨flow.jet _ g t,mem_univ _⟩) (fun t=>⟨d t,mem_univ _⟩)
    (show flow.atTime (flow.atTime x a) 0=flow.atTime x (a+0) by rw [flow.start _ g,add_zero])
  exact congrFun eq t
def seed (n:ℕ):E:=(12-1/((n:ℝ)+1),0)
theorem seed_fits (n:ℕ):seed n∈box ∧ (seed n).1<12 ∧ 6<(seed n).1 ∧ (seed n).2≤12-(seed n).1:=by
  have p:0<1/((n:ℝ)+1):=by positivity
  have q:1/((n:ℝ)+1)≤1:=by apply (div_le_iff₀ (by positivity)).mpr;simp
  change ((0≤_ ∧ 0≤(0:ℝ)) ∧ _≤12 ∧ (0:ℝ)≤1) ∧ _<12 ∧ 6<_ ∧ _≤_
  dsimp [seed];constructor <;>constructor <;>first | constructor <;>linarith | linarith | constructor <;>constructor <;>linarith
theorem crossing (n:ℕ):∃t:ℝ,0≤t ∧ m (seed n) t=6:=by
  obtain ⟨h,hh,l,_⟩:=seed_fits n
  have L:=mass_UV h hh
  obtain ⟨t,gt,e⟩:=((eventually_ge_atTop (0:ℝ)).and (L.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<6)))).exists
  have a:m (seed n) 0=(seed n).1:=congrArg Prod.fst (flow.start _ (box_region h))
  obtain ⟨s,hs,q⟩:=intermediate_value_Icc' gt (fun u _=>(M (box_region h) u).continuousAt.continuousWithinAt)
    (show 6∈Icc (m (seed n) t) (m (seed n) 0) from ⟨e.le,by linarith⟩)
  exact ⟨s,hs.1,q⟩
def tau (n:ℕ):ℝ:=Classical.choose (crossing n)
theorem at_crossing (n:ℕ):0≤tau n ∧ m (seed n) (tau n)=6:=Classical.choose_spec (crossing n)
def point (n:ℕ):E:=flow.atTime (seed n) (tau n)
theorem point_box (n:ℕ):point n∈box:=physical (seed_fits n).1 (at_crossing n).1
theorem travel_time:Tendsto tau atTop atTop:=by
  apply tendsto_atTop.2;intro b
  obtain ⟨N,n⟩:=exists_nat_gt (exp (48*b))
  refine eventually_atTop.2 ⟨N,fun k hk=>?_⟩
  have e:=escape (seed_fits k).1 (seed_fits k).2.2.2 (at_crossing k).1;rw [(at_crossing k).2] at e
  change 12-6≤exp (48*tau k)*(12-(12-1/((k:ℝ)+1))) at e
  rw [show 12-(12-1/((k:ℝ)+1))=1/((k:ℝ)+1) by ring,mul_one_div] at e
  have pos:0<(k:ℝ)+1:=by positivity
  have u:=(le_div_iff₀ pos).mp e
  by_contra! q
  have p:=exp_le_exp.mpr (show 48*tau k≤48*b by linarith)
  have g:(N:ℝ)≤k:=by exact_mod_cast hk
  linarith

def wedgeSet:Set E:=box ∩ {x|x.2+x.1≤12}
theorem wedge_closed:IsClosed wedgeSet:=isClosed_Icc.inter (isClosed_le (continuous_snd.add continuous_fst) continuous_const)
theorem spanning:∃x∈box,x.1=6 ∧ ∀t:ℝ,flow.atTime x t∈wedgeSet:=by
  obtain ⟨x,hx,j,mono,lim⟩:=isCompact_Icc.tendsto_subseq point_box
  have q:x.1=6:=by
    apply tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp lim)
    simpa only [Function.comp_def,show ∀n,(point n).1=6 from fun n=>(at_crossing n).2] using (tendsto_const_nhds (x:=(6:ℝ)) (f:=(atTop:Filter ℕ)))
  refine ⟨x,hx,q,?_⟩;intro t
  have at_t:Tendsto (fun n=>flow.atTime (point (j n)) t) atTop (𝓝 (flow.atTime x t)) :=
    (flow.continuous_initial t _ (box_region hx)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall (fun n=>box_region (point_box (j n)))⟩)
  apply wedge_closed.mem_of_tendsto at_t
  filter_upwards [(travel_time.comp mono.tendsto_atTop) (eventually_ge_atTop (-t))] with n time
  have pos:0≤tau (j n)+t:=by change -t≤tau (j n) at time;linarith
  rw [show flow.atTime (point (j n)) t=flow.atTime (seed (j n)) (tau (j n)+t) from translates (box_region (seed_fits _).1) _ (box_region (point_box _)) t]
  have w:=wedge (seed_fits (j n)).1 (seed_fits (j n)).2.2.2 pos
  exact ⟨physical (seed_fits _).1 pos,by change v _ _+m _ _≤12;linarith⟩
#print axioms translates
#print axioms travel_time
#print axioms spanning
end AdS5CFT4.Gauge.MagneticWall.Flow
