import AdS5CFT4.Localization.SusyRenyiThermodynamics
/-! # Physical ordered q limits of the charged Rényi family
This is the smooth extension of the actual thermodynamic formula,
not a second independent prescription at q=1. At fixed simplex
weight, the chemical potentials vary with q. Its q derivative
is therefore not the ordinary neutral Rényi derivative.
-/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SusyRenyiOrder
open SusyRenyiHyperbolic SusyRenyiThermodynamics

def pairU(w:Weights):ℝ:=w.a*w.b+w.a*w.c+w.b*w.c
def tripleU(w:Weights):ℝ:=w.a*w.b*w.c
def ext(w:Weights)(q:ℝ):ℝ:=1-pairU w*(1-1/q)+tripleU w*(1-1/q)^2
theorem exact_extension{q:ℝ}(Q:0<q)(N:q≠1)(w:Weights):ratio w q=ext w q:=by
  have E:w.c=1-w.a-w.b:=by linarith [w.total]
  unfold ratio X x ext pairU tripleU
  rw [E];field_simp [Q.ne',sub_ne_zero.mpr N] <;>ring
theorem normalized(w:Weights):ext w 1=1:=by simp [ext]
theorem derivative{q:ℝ}(Q:0<q)(w:Weights):
    HasDerivAt (ext w) ((-pairU w+2*tripleU w*(1-1/q))/q^2) q:=by
  unfold ext
  have D:=((hasDerivAt_const q (1:ℝ)).sub ((hasDerivAt_const q (1:ℝ)).div (hasDerivAt_id q) Q.ne'))
  apply (((D.const_mul (pairU w)).const_sub 1).add ((D.pow 2).const_mul (tripleU w))).congr_deriv
  simp only [id_eq,Pi.pow_apply,Pi.sub_apply,Pi.div_apply] <;>ring

theorem triple_le_pair(w:Weights):3*tripleU w≤pairU w:=by
  have A:w.a≤1:=by linarith [w.b0,w.c0,w.total]
  have B:w.b≤1:=by linarith [w.a0,w.c0,w.total]
  have C:w.c≤1:=by linarith [w.a0,w.b0,w.total]
  have AB:0≤w.a*w.b*(1-w.c):=by positivity [sub_nonneg.mpr C,w.a0,w.b0]
  have AC:0≤w.a*w.c*(1-w.b):=by positivity [sub_nonneg.mpr B,w.a0,w.c0]
  have BC:0≤w.b*w.c*(1-w.a):=by positivity [sub_nonneg.mpr A,w.b0,w.c0]
  unfold pairU tripleU;linarith
theorem pair_nonneg(w:Weights):0≤pairU w:=by unfold pairU;positivity [w.a0,w.b0,w.c0]
theorem triple_nonneg(w:Weights):0≤tripleU w:=by unfold tripleU;positivity [w.a0,w.b0,w.c0]
theorem charged_slope_bound{q:ℝ}(Q:0<q)(w:Weights):
    deriv (ext w) q≤ -pairU w/(3*q^2):=by
  rw [(derivative Q w).deriv]
  have I:0<1/q:=by positivity
  have M:0≤2*tripleU w*(1/q):=by positivity [triple_nonneg w]
  have E:=triple_le_pair w
  have J:(-pairU w+2*tripleU w*(1-1/q))≤ -pairU w/3:=by linarith
  calc
    _ ≤ (-pairU w/3)/q^2 := div_le_div_of_nonneg_right J (sq_nonneg _)
    _ = _ := by ring
theorem decreasing(w:Weights):AntitoneOn (ext w) (Ioi 0):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun t T ↦(derivative (show 0<t from T) w).continuousAt.continuousWithinAt
  · intro t T
    rw [interior_Ioi] at T
    exact (derivative (show 0<t from T) w).differentiableAt.differentiableWithinAt
  · intro t T
    rw [interior_Ioi] at T
    exact (charged_slope_bound (show 0<t from T) w).trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pair_nonneg w)) (by positivity))
theorem q1_slope(w:Weights):deriv (ext w) 1= -pairU w:=by
  rw [(derivative (by norm_num) w).deriv];norm_num
theorem qinfty(w:Weights):Tendsto (ext w) atTop (𝓝 (1-pairU w+tripleU w)):=by
  have I:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have D:=tendsto_const_nhds (x:=(1:ℝ)) |>.sub I
  convert (((D.const_mul (pairU w)).const_sub 1).add ((D.pow 2).const_mul (tripleU w))) using 1 <;> (try funext t) <;> (try simp [ext,Pi.pow_apply]) <;>ring
#print axioms exact_extension
#print axioms decreasing
#print axioms q1_slope
#print axioms qinfty
end AdS5CFT4.Localization.SusyRenyiOrder
