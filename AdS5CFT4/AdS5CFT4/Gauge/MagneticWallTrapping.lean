import AdS5CFT4.Gauge.MagneticWallGlobalIVP
import Mathlib.Analysis.Calculus.MeanValue
/-! # Trapping of the real expanding branch for all forward proper lengths
An exterior clipping is used only for global existence. Differential fences
show that initially physical data stay in the rectangle, hence solve the
original, unclipped Maxwell–Einstein system. The extra wedge is the compact
region needed for the IR shooting limit, not an equilibrium assumption. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall.Flow
open Real Filter Set
open scoped Topology
/-- Non-strict, one-sided fence; derivatives are needed beyond the barrier
only. A positive affine tilted comparison is removed at the end. -/
theorem fence {F D:ℝ→ℝ} {a b c:ℝ} (ab:a≤b) (h:∀t,HasDerivAt F (D t) t)
    (start:F a≤c) (sign:∀t∈Ico a b,c≤F t→D t≤0):F b≤c:=by
  by_contra! q
  let eps:=(F b-c)/(2*(b-a+1))
  have pos:0<eps:=div_pos (sub_pos.mpr q) (by linarith)
  have E:2*(b-a+1)*eps=F b-c:=by unfold eps;field_simp [show b-a+1≠0 by linarith] <;>ring
  have A (t:ℝ):HasDerivAt (fun u:ℝ=>c+eps*(u-a)) eps t:=by simpa using (((hasDerivAt_id' t).sub_const a).const_mul eps).const_add c
  have Q:=image_le_of_deriv_right_lt_deriv_boundary
    (show ContinuousOn F (Icc a b) from fun t _=>(h t).continuousAt.continuousWithinAt)
    (fun t _=>(h t).hasDerivWithinAt) (show F a≤c+eps*(a-a) by simpa using start) A
    (fun t ht eq=>lt_of_le_of_lt (sign t ht (by rw [eq];nlinarith [mul_nonneg pos.le (sub_nonneg.mpr ht.1)])) pos)
    (show b∈Icc a b from ⟨ab,le_rfl⟩)
  nlinarith [mul_nonneg pos.le (sub_nonneg.mpr ab)]
def m (x:E) (t:ℝ):=(flow.atTime x t).1
def v (x:E) (t:ℝ):=(flow.atTime x t).2
theorem M {x:E} (h:x∈region) (t:ℝ):HasDerivAt (m x) (ext (flow.atTime x t)).1 t:=(flow.jet x h t).fst
theorem V {x:E} (h:x∈region) (t:ℝ):HasDerivAt (v x) (ext (flow.atTime x t)).2 t:=(flow.jet x h t).snd
theorem m_antitone {x:E} (h:x∈region):Antitone (m x):=by
  apply antitone_of_deriv_nonpos (fun t=>(M h t).differentiableAt)
  intro t;rw [(M h t).deriv]
  have d:=cap_mem (flow.atTime x t)
  change -4*(cap _).1*(cap _).2≤0;nlinarith [mul_nonneg d.1.1 d.1.2]
theorem physical {x:E} (h:x∈box) {t:ℝ} (ht:0≤t):flow.atTime x t∈box:=by
  have H:=box_region h
  have m0:m x 0=x.1:=congrArg Prod.fst (flow.start x H)
  have v0:v x 0=x.2:=congrArg Prod.snd (flow.start x H)
  have ml : m x 0 ≤ 12:=m0.le.trans h.2.1
  have ml' : m x t≤12:=(m_antitone H ht).trans ml
  have a:=fence (c:=0) ht (fun s=>(M H s).neg) (by change -m x 0≤0;rw [m0];exact neg_nonpos.mpr h.1.1) (by
    intro s _ u;change 0≤ -m x s at u
    have z:(cap (flow.atTime x s)).1=0:=max_eq_right ((min_le_left ..).trans (by change m x s≤0;linarith))
    change -(-4*(cap _).1*(cap _).2)≤0;rw [z];simp)
  have b:=fence (c:=0) ht (fun s=>(V H s).neg) (by change -v x 0≤0;rw [v0];exact neg_nonpos.mpr h.1.2) (by
    intro s _ u;change 0≤ -v x s at u
    have z:(cap (flow.atTime x s)).2=0:=max_eq_right ((min_le_left ..).trans (by change v x s≤0;linarith))
    have d:=cap_mem (flow.atTime x s)
    change -vEq _ (cap _).2 _≤0;rw [z];simp [vEq];linarith [d.2.1])
  have c:=fence (c:=1) ht (V H) (by rw [v0];exact h.2.2) (by
    intro s _ u;have z:(cap (flow.atTime x s)).2=1:=by change max (min (v x s) 1) 0=1;rw [min_eq_right u];norm_num
    have d:=cap_mem (flow.atTime x s)
    change vEq (U _ (cap _).2) (cap _).2 _≤0;rw [z]
    exact (face _ 1 d.1.1 d.2.1 (by norm_num) le_rfl).2.1)
  exact ⟨⟨neg_nonpos.mp a,neg_nonpos.mp b⟩,⟨ml',c⟩⟩
theorem real_jets {x:E} (h:x∈box) {t:ℝ} (ht:0≤t):
    HasDerivAt (m x) (-4*m x t*v x t) t ∧
    HasDerivAt (v x) (vEq (U (m x t) (v x t)) (v x t) (m x t)) t:=by
  have e:=cap_id (physical h ht);exact ⟨by simpa [ext,e,f,m,v] using M (box_region h) t,
    by simpa [ext,e,f,m,v] using V (box_region h) t⟩
theorem wedge {x:E} (h:x∈box) (w:x.2≤12-x.1) {t:ℝ} (ht:0≤t):v x t≤12-m x t:=by
  let z:=fun t=>v x t+m x t
  let D:=fun t=>(ext (flow.atTime x t)).2+(ext (flow.atTime x t)).1
  have d (u:ℝ):HasDerivAt z (D u) u:=(V (box_region h) u).fun_add (M (box_region h) u)
  have q:=fence (F:=z) (D:=D) (c:=12) ht d (by dsimp [z,m,v];rw [flow.start x (box_region h)];linarith) (by
    intro s hs z';have a:=physical h hs.1;have ce:=cap_id a
    let u:=m x s;let y:=v x s
    have n:0≤y:=a.1.2;have ny:y≤1:=a.2.2;have top:u≤12:=a.2.1;change 12≤y+u at z'
    have mu:11≤u:=by linarith
    have power:sqrt (rad u y)≥1:=by have sq:=sq_sqrt (rad_pos (v:=y) top).le;have pos:=sqrt_nonneg (rad u y);unfold rad at sq pos ⊢;nlinarith [sq_nonneg y]
    dsimp only [D,ext];rw [ce];change vEq (U u y) y u+ -4*u*y≤0;unfold vEq U
    nlinarith [mul_nonneg n (show 0≤sqrt (rad u y)-y by linarith),mul_nonneg n (show 0≤u-11 by linarith)])
  change v x t+m x t≤12 at q;linarith
#print axioms physical
#print axioms real_jets
#print axioms wedge
end AdS5CFT4.Gauge.MagneticWall.Flow
