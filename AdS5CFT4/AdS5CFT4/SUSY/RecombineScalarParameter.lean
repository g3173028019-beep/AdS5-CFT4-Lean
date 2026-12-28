import AdS5CFT4.SUSY.RecombineParameterContinuity
import AdS5CFT4.SUSY.LongAtomic2222

/-! Pointwise removal of a long-scalar parameter singularity
at Δ=2 on the independently-realized positive separated
radial patch. This is an actual limit of convergent
hypergeometric sums, not merely their coefficient sequence. -/
noncomputable section
namespace AdS5CFT4.SUSY.Long2222
open Blocks PositiveBlock Filter
open scoped Topology

def realScalar(d x y:ℝ):ℝ:=
 x*y/(x-y)*(realSeed ((d+4)/2) x*realSeed ((d+2)/2) y-
 realSeed ((d+2)/2) x*realSeed ((d+4)/2) y)/(x*y)^2

lemma actual_realScalar{d x y:ℝ}(hd:0<d)(hx:0<x)(hy:0<y)(hx1:x<1)(hy1:y<1):
 (realScalar d x y:ℂ)=atomic d 0 x y:=by
 have hi:0<(d+4)/2:=by linarith
 have lo:0<(d+2)/2:=by linarith
 have H:high ((d:ℂ)+4) (0:ℕ)=(((d+4)/2:ℝ):ℂ):=by
  unfold high;push_cast;ring
 have L:low ((d:ℂ)+4) (0:ℕ)=(((d+2)/2:ℝ):ℂ):=by
  unfold low;push_cast;ring
 unfold realScalar atomic dolanOsborn block alternating pref
 rw [H,L]
 push_cast
 unfold realSeed
 rw [real_seed hi hx.le hx1,real_seed lo hy.le hy1,real_seed lo hx.le hx1,real_seed hi hy.le hy1]
 push_cast
 rfl

lemma shifted_seed_cont{d c x:ℝ}(h:0<(d+c)/2)(hx:0<x)(hx1:x<1):
 ContinuousAt (fun t:ℝ=>realSeed ((t+c)/2) x) d:=by
 have H:ContinuousAt (fun t:ℝ=>(t+c)/2) d:=by fun_prop
 exact ContinuousAt.comp' (f:=fun t:ℝ=>(t+c)/2) (x:=d) (seed_cont_param h hx hx1) H

lemma scalar_cont{d x y:ℝ}(hd:0<d)(hx:0<x)(hy:0<y)(hx1:x<1)(hy1:y<1):
 ContinuousAt (fun t:ℝ=>realScalar t x y) d:=by
 have hi:0<(d+4)/2:=by linarith
 have lo:0<(d+2)/2:=by linarith
 have Hx:=shifted_seed_cont hi hx hx1
 have Hy:=shifted_seed_cont hi hy hy1
 have Lx:=shifted_seed_cont lo hx hx1
 have Ly:=shifted_seed_cont lo hy hy1
 unfold realScalar
 exact ((Hx.mul Ly).sub (Lx.mul Hy)).const_mul (x*y/(x-y)) |>.div_const ((x*y)^2)

theorem actual_scalar_threshold_limit{x y:ℝ}(hx:0<x)(hy:0<y)(hx1:x<1)(hy1:y<1):
 Tendsto (fun d:ℝ=>atomic d 0 x y) (𝓝 2) (𝓝 (atomic 2 0 x y)):=by
 have F:=Complex.continuous_ofReal.continuousAt.tendsto.comp
  (scalar_cont (d:=2) (by norm_num) hx hy hx1 hy1).tendsto
 rw [actual_realScalar (by norm_num : (0:ℝ)<2) hx hy hx1 hy1] at F
 apply F.congr'
 filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ)<2)] with d hd
 exact actual_realScalar hd hx hy hx1 hy1

/-- The physical long side Δ→2^+ has the same finite
value at every fixed point in the positive separated patch. -/
theorem actual_long_wall_from_above{x y:ℝ}(hx:0<x)(hy:0<y)(hx1:x<1)(hy1:y<1):
 Tendsto (fun d:ℝ=>atomic d 0 x y) (𝓝[>] 2) (𝓝 (atomic 2 0 x y)):=
 (actual_scalar_threshold_limit hx hy hx1 hy1).mono_left nhdsWithin_le_nhds

#print axioms actual_realScalar
#print axioms actual_scalar_threshold_limit
#print axioms actual_long_wall_from_above
end AdS5CFT4.SUSY.Long2222
