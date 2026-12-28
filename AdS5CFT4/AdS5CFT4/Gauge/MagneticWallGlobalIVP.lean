import AdS5CFT4.Gauge.MagneticWallBranch
import Mathlib.Analysis.ODE.ExistUnique
/-! # Construct the global flow used by the magnetic-wall shooting argument
Clip the two phase variables only outside the physical compact rectangle.
The extension is bounded and globally Lipschitz. Finite-window Picard maps
agree by ODE uniqueness, also at negative times, so the compiled flow is
global, continuous in its initial data and never assumes an RG solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall.Flow
open Real Set Filter Metric
open scoped Topology NNReal
def cap (x:E):E:=(max (min x.1 12) 0,max (min x.2 1) 0)
def ext (x:E):E:=f (cap x)
theorem cap_mem (x:E):cap x∈box:=by
  exact ⟨⟨le_max_right ..,le_max_right ..⟩,⟨max_le (min_le_right ..) (by norm_num),max_le (min_le_right ..) (by norm_num)⟩⟩
theorem cap_id {x:E} (h:x∈box):cap x=x:=by
  ext <;>simp [cap,min_eq_left h.2.1,min_eq_left h.2.2,max_eq_left h.1.1,max_eq_left h.1.2]
theorem lipschitz : ∃ K:ℝ≥0,LipschitzWith K ext:=by
  have eq:box=Icc (0:ℝ) 12 ×ˢ Icc (0:ℝ) 1:=by ext x;change ((_ ∧ _) ∧ (_ ∧ _)) ↔ ((_ ∧ _) ∧ (_ ∧ _));tauto
  have cb : Convex ℝ box := by rw [eq];exact (convex_Icc ..).prod (convex_Icc ..)
  obtain ⟨K,k⟩:=smooth_region.exists_lipschitzOnWith (by norm_num) cb isCompact_Icc
  have c:LipschitzWith 1 cap:=by
    unfold cap;simpa only [max_self] using (((LipschitzWith.prod_fst (α:=ℝ) (β:=ℝ)).min_const 12).max_const 0).prodMk
      (((LipschitzWith.prod_snd (α:=ℝ) (β:=ℝ)).min_const 1).max_const 0)
  refine ⟨K,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y;change dist (f (cap x)) (f (cap y)) ≤ (K:ℝ)*dist x y
  apply (k.dist_le_mul _ (cap_mem x) _ (cap_mem y)).trans
  exact mul_le_mul_of_nonneg_left (by simpa using c.dist_le_mul x y) K.coe_nonneg
theorem bounded (x:E):‖ext x‖≤100:=by
  let m:=(cap x).1;let v:=(cap x).2
  have h:=cap_mem x;have m0:0≤m:=h.1.1;have m1:m≤12:=h.2.1;have v0:0≤v:=h.1.2;have v1:v≤1:=h.2.2
  have sq:=sq_sqrt (rad_pos (v:=v) m1).le;have sy:=sqrt_nonneg (rad m v)
  have sv:sqrt (rad m v)≤3:=by unfold rad at *;nlinarith [mul_nonneg v0 (sub_nonneg.mpr v1)]
  rw [Prod.norm_def,max_le_iff];change |-4*m*v|≤100 ∧ |vEq (U m v) v m|≤100
  rw [abs_le,abs_le];unfold vEq U
  constructor <;>constructor <;> nlinarith [mul_nonneg m0 v0,mul_nonneg m0 (sub_nonneg.mpr v1),
    mul_nonneg v0 sy,mul_nonneg v0 (sub_nonneg.mpr sv),mul_nonneg v0 (sub_nonneg.mpr v1)]
def region:=closedBall (0:E) (13:ℝ)
theorem box_region {x:E} (h:x∈box):x∈region:=by
  change dist x 0≤13;rw [dist_zero_right,Prod.norm_def,max_le_iff];change |x.1|≤13 ∧ |x.2|≤13
  rw [abs_of_nonneg h.1.1,abs_of_nonneg h.1.2];constructor <;> linarith [h.2.1,h.2.2]
private theorem window (T:ℝ) (p:0<T):
    ∃ A:E→ℝ→E,(∀x∈region,A x 0=x ∧ ∀t,|t|<T→HasDerivAt (A x) (ext (A x t)) t) ∧
      ∀ t,|t|<T→ContinuousOn (fun x=>A x t) region:=by
  obtain ⟨K,k⟩:=lipschitz
  let t0:Icc (-T) T:=⟨0,by constructor <;>linarith⟩
  let size:ℝ≥0:=⟨100*T+13,by positivity⟩
  have pic:IsPicardLindelof (fun _ x=>ext x) t0 (0:E) size 13 100 K:=
    { lipschitzOnWith:=fun _ _=>k.lipschitzOnWith
      continuousOn:=fun _ _=>continuousOn_const
      norm_le:=fun _ _ x _=>by simpa using bounded x
      mul_max_le:=by change (100:ℝ)*max (T-0) (0-(-T))≤100*T+13-13;simp }
  obtain ⟨A,a,k',lip⟩:=pic.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  refine ⟨A,fun x hx=>⟨(a x hx).1,fun t ht=>?_⟩,fun t ht=>(lip t (abs_le.mp ht.le)).continuousOn⟩
  exact ((a x hx).2 t (abs_le.mp ht.le)).hasDerivAt (Icc_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2)

structure Map where
  atTime:E→ℝ→E
  start:∀x∈region,atTime x 0=x
  jet:∀x∈region,∀t,HasDerivAt (atTime x) (ext (atTime x t)) t
  continuous_initial:∀t,ContinuousOn (fun x=>atTime x t) region
theorem exists_map:Nonempty Map:=by
  classical
  choose A H using (fun T: {t:ℝ //0<t}=>window T T.property)
  let it:=fun t:ℝ=>(⟨|t|+1,by linarith [abs_nonneg t]⟩:{a:ℝ//0<a})
  let G:=fun x t=>A (it t) x t
  obtain ⟨K,k⟩:=lipschitz
  have agree (i j:{t:ℝ//0<t}) (x:E) (hx:x∈region) (t:ℝ) (hi:abs t < i.val) (hj:abs t < j.val):A i x t=A j x t:=by
    let r:=min i.val j.val
    have r0:0<r:=lt_min i.property j.property
    apply ODE_solution_unique_of_mem_Ioo (s:=fun _=>univ) (v:=fun _=>ext)
      (a:=-r) (b:=r) (t₀:=0) (fun _ _=>k.lipschitzOnWith) ⟨by linarith, r0⟩
      (fun s hs=>⟨((H i).1 x hx).2 s (lt_of_lt_of_le (abs_lt.mpr hs) (min_le_left ..)),mem_univ _⟩)
      (fun s hs=>⟨((H j).1 x hx).2 s (lt_of_lt_of_le (abs_lt.mpr hs) (min_le_right ..)),mem_univ _⟩)
      (((H i).1 x hx).1.trans ((H j).1 x hx).1.symm)
    exact abs_lt.mp (lt_min hi hj)
  refine ⟨⟨G,fun x hx=>((H (it 0)).1 x hx).1,?_,fun t=>(H (it t)).2 t (by dsimp [it];linarith)⟩⟩
  intro x hx t
  have jt:|t|<(it t).val:=by dsimp [it];linarith
  have ee:G x =ᶠ[𝓝 t] A (it t) x:=by
    filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds jt] with z hz
    exact agree (it z) (it t) x hx z (by dsimp [it];linarith) hz
  exact (((H (it t)).1 x hx).2 t jt).congr_of_eventuallyEq ee
noncomputable def flow:Map:=exists_map.some
#print axioms lipschitz
#print axioms exists_map
end AdS5CFT4.Gauge.MagneticWall.Flow
