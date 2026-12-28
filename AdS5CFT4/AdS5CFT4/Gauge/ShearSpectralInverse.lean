import AdS5CFT4.Gauge.ShearSpectralTortoise
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity
/-! # The whole black exterior, mapped onto one fixed optical half-line
σ is the actual inverse of the tortoise coordinate. Its existence does
not assume that the near-horizon denominator can be expanded uniformly.
-/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral
open Real Set Filter
open scoped Topology
private theorem contT {x:ℝ} (h:x∈Ico (0:ℝ) 1):ContinuousAt T x:=
  (dT ⟨by linarith [h.1],h.2⟩).continuousAt
theorem T_strict : StrictMonoOn T (Ioo (0:ℝ) 1):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x h=>(contT ⟨h.1.le,h.2⟩).continuousWithinAt)
  intro x h;rw [isOpen_Ioo.interior_eq] at h;rw [(dT ⟨by linarith [h.1],h.2⟩).deriv];exact one_div_pos.mpr (bpos ⟨h.1.le,h.2⟩)
theorem exterior_covers {x:ℝ} (h:0<x):∃s∈Ioo (0:ℝ) 1,T s=x:=by
  let b:=1-exp (-4*(x+1))
  have bp:0<b:=by unfold b;apply sub_pos.mpr;rw [Real.exp_lt_one_iff];linarith
  have bl:b<1:=by dsimp [b];linarith [exp_pos (-4*(x+1))]
  have hi:x≤T b:=by
    have d:1-b=exp (-4*(x+1)):=by dsimp [b];ring
    unfold T;rw [d,log_exp];linarith [log_nonneg (show 1≤1+b by linarith),arctan_nonneg.mpr bp.le]
  obtain ⟨s,sh,e⟩:=intermediate_value_Icc bp.le (f:=T) (fun z hz=>(contT ⟨hz.1,hz.2.trans_lt bl⟩).continuousWithinAt) (show x∈Icc (T 0) (T b) from ⟨by simpa using h.le,hi⟩)
  refine ⟨s,⟨lt_of_le_of_ne sh.1 ?_,sh.2.trans_lt bl⟩,e⟩
  intro v;subst s;rw [T0] at e;linarith
def σ (x:ℝ):=if h:0<x then Classical.choose (exterior_covers h) else 0
theorem inverse_spec {x:ℝ} (h:0<x):σ x∈Ioo (0:ℝ) 1 ∧ T (σ x)=x:=by
  unfold σ;rw [dif_pos h];exact Classical.choose_spec (exterior_covers h)
theorem inverse_T {s:ℝ} (h:s∈Ioo (0:ℝ) 1):σ (T s)=s:=by
  have a:=inverse_spec (h.1.trans_le (T_ge h));exact T_strict.injOn a.1 h a.2
theorem inverse_strict : StrictMonoOn σ (Ioi (0:ℝ)):=by
  intro a ha b hb ab
  have x:=inverse_spec ha;have y:=inverse_spec hb
  apply (T_strict.lt_iff_lt x.1 y.1).mp;simpa only [x.2,y.2] using ab
theorem inverse_image : σ '' Ioi (0:ℝ)=Ioo (0:ℝ) 1:=by
  ext s;constructor
  · rintro ⟨x,h,rfl⟩;exact (inverse_spec h).1
  · intro h;exact ⟨T s,h.1.trans_le (T_ge h),inverse_T h⟩
theorem dσ {x:ℝ} (h:0<x):HasDerivAt σ (black (σ x)) x:=by
  have s:=inverse_spec h
  have c:=inverse_strict.continuousAt_of_image_mem_nhds (Ioi_mem_nhds h) (by rw [inverse_image];exact isOpen_Ioo.mem_nhds s.1)
  have n:=bpos ⟨s.1.1.le,s.1.2⟩
  have d:=HasDerivAt.of_local_left_inverse c (dT ⟨by linarith [s.1.1],s.1.2⟩) (one_div_ne_zero n.ne') (by filter_upwards [Ioi_mem_nhds h] with y hy;exact (inverse_spec hy).2)
  simpa using d
theorem inverse_bound {x:ℝ} (h:0<x):0<σ x ∧ σ x≤x:=by
  obtain ⟨m,e⟩:=inverse_spec h
  exact ⟨m.1,(T_ge m).trans_eq e⟩
def y (q x:ℝ):=q*σ (x/q)
theorem scaled_inverse {q x:ℝ} (hq:0<q) (hx:0<x):
    y q x∈Ioo (0:ℝ) q ∧ HasDerivAt (y q) (1-(y q x/q)^4) x:=by
  have h:=inverse_spec (div_pos hx hq)
  constructor
  · exact ⟨mul_pos hq h.1.1,by unfold y;simpa using (mul_lt_mul_of_pos_left h.1.2 hq)⟩
  · have a:=((dσ (div_pos hx hq)).comp x ((hasDerivAt_id x).div_const q)).const_mul q
    apply a.congr_deriv;unfold y black;field_simp [hq.ne']
#print axioms exterior_covers
#print axioms scaled_inverse
end AdS5CFT4.Gauge.ShearSpectral
