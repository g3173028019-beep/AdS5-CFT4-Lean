import AdS5CFT4.Moduli.D3EllipsoidCoordinates
import AdS5CFT4.Moduli.D3Harmonic
import Mathlib.Topology.Order.IntermediateValue
/-! Recover the confocal radius s=r² from the actual six Cartesian
coordinates. Construct a unique positive root and local continuous
root field by strict monotonicity and IVT, not assuming a smooth
global coordinate extension through a singular brane locus. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Set Filter Finset
open scoped BigOperators Topology
def p (a:R6)(s:ℝ)(i:Fin 6):ℝ:=s+a i
def confocal (a:R6)(s:ℝ)(y:D3Transverse):ℝ:=∑i:Fin 6,(y i)^2/p a s i
def Exterior (a:R6)(y:D3Transverse):Prop:=∃s:ℝ,0<s∧confocal a s y=1
def radiusSq (a:R6)(y:D3Transverse):ℝ:=by
  classical
  exact if h:Exterior a y then Classical.choose h else 0
theorem p_pos {a:R6}(an:∀i,0≤a i){s:ℝ}(sp:0<s)(i:Fin 6):0<p a s i:=
  add_pos_of_pos_of_nonneg sp (an i)
theorem radius_spec {a:R6}{y:D3Transverse}(h:Exterior a y):
    0<radiusSq a y∧confocal a (radiusSq a y) y=1:=by
  classical
  unfold radiusSq;rw [dif_pos h];exact Classical.choose_spec h
theorem exterior_nonzero {a:R6}{y:D3Transverse}(h:Exterior a y):∃i,y i≠0:=by
  obtain ⟨s,sp,hs⟩:=h
  by_contra! he
  simp [confocal,he] at hs
theorem radial_antitone {a:R6}{y:D3Transverse}(an:∀i,0≤a i)
    {s t:ℝ}(sp:0<s)(st:s≤t):confocal a t y≤confocal a s y:=by
  unfold confocal
  apply sum_le_sum;intro i _
  exact div_le_div_of_nonneg_left (sq_nonneg _) (p_pos an sp i) (add_le_add_left st (a i))
theorem radial_decreases {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(nz:∃i,y i≠0):
    StrictAntiOn (fun s=>confocal a s y) (Ioi (0:ℝ)):=by
  intro s hs t ht st
  obtain ⟨j,hj⟩:=nz
  unfold confocal
  apply sum_lt_sum
  · intro i _
    exact div_le_div_of_nonneg_left (sq_nonneg _) (p_pos an hs i) (add_le_add_left st.le (a i))
  · exact ⟨j,mem_univ _,div_lt_div_of_pos_left (sq_pos_of_ne_zero hj) (p_pos an hs j) (add_lt_add_left st (a j))⟩
theorem radius_unique {a:R6}{y:D3Transverse}(an:∀i,0≤a i)
    {s:ℝ}(sp:0<s)(eq:confocal a s y=1):radiusSq a y=s:=by
  have h:Exterior a y:=⟨s,sp,eq⟩
  have hs:=radius_spec h
  exact (radial_decreases an (exterior_nonzero h)).injOn hs.1 sp (hs.2.trans eq.symm)
theorem original_chart {a u:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r)(un:Unit u):
    radiusSq a (WithLp.toLp 2 (coord a r u))=r^2:=by
  apply radius_unique an (sq_pos_of_pos rp)
  unfold confocal
  have e(i:Fin 6):((WithLp.toLp 2 (coord a r u):D3Transverse) i)^2/p a (r^2) i=u i^2:=by
    change (sqrt (axis a r i)*u i)^2/(axis a r i)=_
    rw [mul_pow,sq_sqrt (axis_pos an rp i).le]
    field_simp [(axis_pos an rp i).ne']
  simp_rw [e];exact un
theorem radial_continuousOn {a:R6}(an:∀i,0≤a i)(y:D3Transverse):
    ContinuousOn (fun s=>confocal a s y) (Ioi (0:ℝ)):=by
  unfold confocal
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_const.div
  · change ContinuousOn (fun s:ℝ=>s+a i) _;fun_prop
  · intro s hs;exact (p_pos an hs i).ne'
theorem angular_continuous {a:R6}(s:ℝ):Continuous (confocal a s):=by
  unfold confocal
  apply continuous_finsetSum
  intro i _
  exact ((PiLp.continuous_apply 2 (fun _:Fin 6=>ℝ) i).pow 2).div_const _
theorem root_by_bracket {a:R6}{y:D3Transverse}(an:∀i,0≤a i){c d:ℝ}
    (cp:0<c)(cd:c<d)(hc:1<confocal a c y)(hd:confocal a d y<1):
    Exterior a y∧c<radiusSq a y∧radiusSq a y<d:=by
  have co:ContinuousOn (fun s=>confocal a s y) (Icc c d):=
    (radial_continuousOn an y).mono (fun s hs=>cp.trans_le hs.1)
  obtain ⟨s,hs,h⟩:=intermediate_value_Icc' cd.le co ⟨hd.le,hc.le⟩
  change confocal a s y=1 at h
  have sp:=cp.trans_le hs.1
  have hE:Exterior a y:=⟨s,sp,h⟩
  refine ⟨hE,?_⟩
  rw [radius_unique an sp h]
  constructor
  · exact lt_of_le_of_ne hs.1 (by intro e;rw [e,h] at hc;exact (lt_irrefl _) hc)
  · exact lt_of_le_of_ne hs.2 (by intro e;rw [←e,h] at hd;exact (lt_irrefl _) hd)
theorem near_exterior {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y):
    ∀ᶠ z in 𝓝 y,Exterior a z:=by
  have sp:0<radiusSq a y:=(radius_spec hy).1
  have hs:confocal a (radiusSq a y) y=1:=(radius_spec hy).2
  let c:=radiusSq a y/2
  let d:=2*radiusSq a y
  have cp:0<c:=by dsimp [c];positivity
  have cs:c<radiusSq a y:=by dsimp [c];linarith
  have sd:radiusSq a y<d:=by dsimp [d];linarith
  have dp:=sp.trans sd
  have h1:1<confocal a c y:=by rw [←hs];exact radial_decreases an (exterior_nonzero hy) cp sp cs
  have h2:confocal a d y<1:=by rw [←hs];exact radial_decreases an (exterior_nonzero hy) sp dp sd
  filter_upwards [(angular_continuous c).continuousAt.tendsto.eventually (eventually_gt_nhds h1),
    (angular_continuous d).continuousAt.tendsto.eventually (eventually_lt_nhds h2)] with z hz hw
  exact (root_by_bracket an cp (cs.trans sd) hz hw).1
theorem actual_radius_continuous {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y):
    ContinuousAt (radiusSq a) y:=by
  have sp:0<radiusSq a y:=(radius_spec hy).1
  have hs:confocal a (radiusSq a y) y=1:=(radius_spec hy).2
  apply tendsto_order.2
  constructor
  · intro b hb
    let c:ℝ:=(max b 0+radiusSq a y)/2
    let d:ℝ:=2*radiusSq a y
    have cm:max b 0<radiusSq a y:=max_lt hb sp
    have cp:0<c:=by dsimp [c];positivity
    have bc:b<c:=by dsimp [c];linarith [le_max_left b 0]
    have cs:c<radiusSq a y:=by dsimp [c];linarith
    have sd:radiusSq a y<d:=by dsimp [d];linarith
    have dp:=sp.trans sd
    have h1:1<confocal a c y:=by rw [←hs];exact radial_decreases an (exterior_nonzero hy) cp sp cs
    have h2:confocal a d y<1:=by rw [←hs];exact radial_decreases an (exterior_nonzero hy) sp dp sd
    filter_upwards [(angular_continuous c).continuousAt.tendsto.eventually (eventually_gt_nhds h1),
      (angular_continuous d).continuousAt.tendsto.eventually (eventually_lt_nhds h2)] with z hz hw
    exact bc.trans (root_by_bracket an cp (cs.trans sd) hz hw).2.1
  · intro b hb
    let c:ℝ:=radiusSq a y/2
    let d:ℝ:=(radiusSq a y+b)/2
    have cp:0<c:=by dsimp [c];positivity
    have cs:c<radiusSq a y:=by dsimp [c];linarith
    have sd:radiusSq a y<d:=by dsimp [d];linarith
    have db:d<b:=by dsimp [d];linarith
    have dp:=sp.trans sd
    have h1:1<confocal a c y:=by rw [←hs];exact radial_decreases an (exterior_nonzero hy) cp sp cs
    have h2:confocal a d y<1:=by rw [←hs];exact radial_decreases an (exterior_nonzero hy) sp dp sd
    filter_upwards [(angular_continuous c).continuousAt.tendsto.eventually (eventually_gt_nhds h1),
      (angular_continuous d).continuousAt.tendsto.eventually (eventually_lt_nhds h2)] with z hz hw
    exact (root_by_bracket an cp (cs.trans sd) hz hw).2.2.trans db
#print axioms radius_unique
#print axioms original_chart
#print axioms root_by_bracket
#print axioms near_exterior
#print axioms actual_radius_continuous
end AdS5CFT4.Moduli.Ellipsoid
