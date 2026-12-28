import AdS5CFT4.Moduli.RGDiskWallPotential
import Mathlib.Analysis.Calculus.Deriv.Inverse
/-! Global regular proper radial coordinate for x∈(0,1), reaching
the disk-wall singular boundary at u=0 and UV at +∞. The monotone
integral primitive has a genuine inverse with actual derivative.
This produces the actual proper-coordinate Einstein–scalar solution
from the independently parameterized Coulomb disk curve. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.CB
open Real Set Filter
open scoped Topology
theorem proper_zero(L:ℝ):proper L 0=0:=by unfold proper;simp
theorem proper_atTop {L:ℝ}(lp:0<L):Tendsto (proper L) (𝓝[<] 1) atTop:=by
  have h:Tendsto (fun x:ℝ=>1-x) (𝓝[<] 1) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr;constructor
    · have c:Continuous (fun x:ℝ=>1-x):=by fun_prop
      simpa using c.continuousAt (x:=1).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x (hx:x<1)
      change 0<1-x;linarith
  have z:=tendsto_neg_atTop_iff.mpr (tendsto_log_nhdsGT_zero.comp h)
  have c1:ContinuousAt (fun x:ℝ=>log (1+x+x^2)/2) 1:=by fun_prop (disch:=norm_num)
  have c2:Continuous (fun x:ℝ=>sqrt 3*(arctan ((2*x+1)/sqrt 3)-arctan (1/sqrt 3))):=by fun_prop
  have e:=(z.atTop_add (c1.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ))))).atTop_add
    ((c2.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ))))
  exact e.const_mul_atTop (show 0<L/2 by positivity)
theorem proper_strict {L:ℝ}(lp:0<L):StrictMonoOn (proper L) (Ico 0 1):=by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro x hx;exact (proper_jet lp hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    have xh:=interior_subset hx
    rw [(proper_jet lp xh.1 xh.2).deriv]
    have h:=pow_lt_pow_left₀ xh.2 xh.1 (by decide:3≠0)
    have ep:0<1-x^3:=by nlinarith only [h]
    positivity
theorem proper_surj {L u:ℝ}(lp:0<L)(up:0<u):
    ∃x∈Ioo (0:ℝ) 1,proper L x=u:=by
  have q:∀ᶠ x in 𝓝[<] (1:ℝ),u<proper L x:=(proper_atTop lp).eventually (eventually_gt_atTop u)
  have p:∀ᶠ x in 𝓝[<] (1:ℝ),0<x:=(eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have t:∀ᶠ x in 𝓝[<] (1:ℝ),x<1:=self_mem_nhdsWithin
  obtain ⟨b,bu,bp,bl⟩:=(q.and (p.and t)).exists
  have c:ContinuousOn (proper L) (Icc 0 b):=fun x hx=>
    (proper_jet lp hx.1 (hx.2.trans_lt bl)).continuousAt.continuousWithinAt
  have e:u∈Icc (proper L 0) (proper L b):=⟨by rw [proper_zero];exact up.le,bu.le⟩
  obtain ⟨x,hx,eq⟩:=intermediate_value_Icc bp.le c e
  have xp:0<x:=lt_of_le_of_ne hx.1 (by intro h;rw [←h,proper_zero] at eq;linarith)
  exact ⟨x,⟨xp,hx.2.trans_lt bl⟩,eq⟩
def flowX(L u:ℝ):ℝ:=if h:0<L∧0<u then Classical.choose (proper_surj h.1 h.2) else 0
theorem flowX_spec {L u:ℝ}(lp:0<L)(up:0<u):
    flowX L u∈Ioo (0:ℝ) 1 ∧ proper L (flowX L u)=u:=by
  unfold flowX;rw [dif_pos ⟨lp,up⟩]
  exact Classical.choose_spec (proper_surj lp up)
theorem flowX_mono {L u v:ℝ}(lp:0<L)(up:0<u)(vp:0<v)(uv:u<v):flowX L u<flowX L v:=by
  have a:=flowX_spec lp up
  have b:=flowX_spec lp vp
  apply ((proper_strict lp).lt_iff_lt ⟨a.1.1.le,a.1.2⟩ ⟨b.1.1.le,b.1.2⟩).mp
  rw [a.2,b.2];exact uv
theorem flowX_cont {L u:ℝ}(lp:0<L)(up:0<u):ContinuousAt (flowX L) u:=by
  have xu:=flowX_spec lp up
  have s:=proper_strict lp
  apply tendsto_order.2
  constructor
  · intro b hb
    let c:ℝ:=(max b 0+flowX L u)/2
    have cm:max b 0<flowX L u:=max_lt_iff.mpr ⟨hb,xu.1.1⟩
    have cp:0<c:=by dsimp [c];linarith [le_max_right b 0,xu.1.1]
    have cu:c<flowX L u:=by dsimp [c];linarith
    have c1:c<1:=cu.trans xu.1.2
    have bc:b<c:=by dsimp [c];linarith [le_max_left b 0]
    have hc:proper L c<u:=by
      rw [←xu.2];exact s ⟨cp.le,c1⟩ ⟨xu.1.1.le,xu.1.2⟩ cu
    filter_upwards [eventually_gt_nhds up,eventually_gt_nhds hc] with v vp hv
    have xv:=flowX_spec lp vp
    have cx:c<flowX L v:=((s.lt_iff_lt ⟨cp.le,c1⟩ ⟨xv.1.1.le,xv.1.2⟩).mp (by rw [xv.2];exact hv))
    exact bc.trans cx
  · intro b hb
    let c:ℝ:=(min b 1+flowX L u)/2
    have cm:flowX L u<min b 1:=lt_min hb xu.1.2
    have uc:flowX L u<c:=by dsimp [c];linarith
    have c1:c<1:=by dsimp [c];linarith [min_le_right b 1,xu.1.2]
    have cb:c<b:=by dsimp [c];linarith [min_le_left b 1,hb]
    have cp:0<c:=xu.1.1.trans uc
    have hc:u<proper L c:=by rw [←xu.2];exact s ⟨xu.1.1.le,xu.1.2⟩ ⟨cp.le,c1⟩ uc
    filter_upwards [eventually_gt_nhds up,eventually_lt_nhds hc] with v vp hv
    have xv:=flowX_spec lp vp
    have cx:flowX L v<c:=((s.lt_iff_lt ⟨xv.1.1.le,xv.1.2⟩ ⟨cp.le,c1⟩).mp (by rw [xv.2];exact hv))
    exact cx.trans cb
theorem flowX_jet {L u:ℝ}(lp:0<L)(up:0<u):HasDerivAt (flowX L) (rate L (flowX L u)) u:=by
  have x:=flowX_spec lp up
  have dz:3*L/(2*(1-(flowX L u)^3))≠0:=by
    have h:=pow_lt_pow_left₀ x.1.2 x.1.1.le (by decide:3≠0)
    have ep:0<1-(flowX L u)^3:=by nlinarith only [h]
    positivity
  have eq:∀ᶠ v in 𝓝 u,proper L (flowX L v)=v:=(eventually_gt_nhds up).mono (fun v vp=>(flowX_spec lp vp).2)
  have d:=HasDerivAt.of_local_left_inverse (flowX_cont lp up) (proper_jet lp x.1.1.le x.1.2) dz eq
  unfold rate
  convert d using 1 <;>simp [inv_div]
def A(L a u:ℝ):ℝ:=warp L a (flowX L u)
def field(L u:ℝ):ℝ:=φ (flowX L u)
def speedA(L u:ℝ):ℝ:=DA L (flowX L u)
def speedP(L u:ℝ):ℝ:=P L (flowX L u)
theorem A_jet {L a u:ℝ}(lp:0<L)(up:0<u):HasDerivAt (A L a) (speedA L u) u:=by
  have x:=flowX_spec lp up
  apply ((warp_jet x.1.1 x.1.2).comp u (flowX_jet lp up)).congr_deriv
  unfold speedA;rw [←(warp_jet x.1.1 x.1.2).deriv];exact (first_order (a:=a) lp x.1.1 x.1.2).1
theorem field_jet {L u:ℝ}(lp:0<L)(up:0<u):HasDerivAt (field L) (speedP L u) u:=by
  have x:=flowX_spec lp up
  apply ((φ_jet x.1.1).comp u (flowX_jet lp up)).congr_deriv
  unfold speedP;rw [←(φ_jet x.1.1).deriv];exact (first_order (a:=1) lp x.1.1 x.1.2).2.1
theorem speedA_jet {L u:ℝ}(lp:0<L)(up:0<u):
    HasDerivAt (speedA L) (-(speedP L u)^2/6) u:=by
  have x:=flowX_spec lp up
  have d:DifferentiableAt ℝ (DA L) (flowX L u):=by unfold DA;fun_prop (disch:=positivity [x.1.1])
  exact (((d.hasDerivAt).comp u (flowX_jet lp up)).congr_deriv (second_A lp x.1.1 x.1.2))
theorem speedP_jet {L u:ℝ}(lp:0<L)(up:0<u):
    HasDerivAt (speedP L) (U2 L (field L u)*speedP L u) u:=by
  have x:=flowX_spec lp up
  have d:DifferentiableAt ℝ (P L) (flowX L u):=by unfold P rate;fun_prop (disch:=positivity [x.1.1])
  exact (((d.hasDerivAt).comp u (flowX_jet lp up)).congr_deriv (scalar_second lp x.1.1 x.1.2))
theorem genuine_CB_wall {L a u:ℝ}(lp:0<L)(up:0<u):
    satisfies (A L a) u (V L (field L u)) (![speedP L u]:Fin 1→ℝ) ∧
      GPPZ.scalarDivergence (A L a) (speedP L) u=V1 L (field L u):=by
  have x:=flowX_spec lp up
  have h:∀ᶠ t in 𝓝 u,HasDerivAt (A L a) (speedA L t) t:=(eventually_gt_nhds up).mono (fun t ht=>A_jet lp ht)
  have b:=(first_order (a:=a) lp x.1.1 x.1.2).2.2
  have da:speedA L u= -U L (field L u)/6:=b.1
  have pa:speedP L u=U1 L (field L u):=b.2
  constructor
  · apply (true_reduced_equations _ h (A_jet lp up) (speedA_jet lp up)).mpr
    simp [kinetic];rw [da,pa];unfold V;ring
  · rw [GPPZ.measured_scalar_operator (A_jet lp up) (speedP_jet lp up),da,pa]
    unfold V1;ring
#print axioms proper_atTop
#print axioms flowX_spec
#print axioms flowX_jet
#print axioms genuine_CB_wall
end AdS5CFT4.Moduli.RGWall.Disk.CB
