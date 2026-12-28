import AdS5CFT4.Perturbative.PomeronAngularSlope
import Mathlib.Topology.Order.IntermediateValue
/-! # Subleading spin-two Regge intercept on the continued spectral branch
The physical source is Kotikov--Lipatov, arXiv:1301.0882v2, appendix A.
Set x=√λ, S=j−2, u=x S, and E²=(Δ_CFT−2)²−4 in the convention
of the folded-string energy. The exact small-spin Basso slope gives
E²=2xh₀ S+O(S²). Here the *uniform* bound on the continued remainder
over u∈[-3,-1] and its continuity are explicit additional hypotheses;
they are not consequences of the positive-spin Bethe equations.
At a Regge intercept Δ_CFT=2 the shifted squared dimension is zero.
Existence by IVT and the two asymptotic terms follow for every such root. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Perturbative.Pomeron

def window:Set ℝ:=Icc (-3) (-1)
def shiftedSquared (R:ℝ→ℝ→ℝ) (x u:ℝ):ℝ:=4+2*h0 x*u+R x u

def UniformRemainder (R:ℝ→ℝ→ℝ):Prop:=
    ∃C:ℝ,0≤C∧∀ᶠx in atTop,∀u∈window,|R x u|≤C/x^2

/-- Translate a genuine small-S bound on the squared conformal dimension
to the rescaled root problem. No asymptotic expansion in S is asserted. -/
theorem original_small_spin {E:ℝ→ℝ→ℝ} {C:ℝ} (CP:0≤C)
    (B:∀ᶠx in atTop,∀S∈Icc (-3/x) (-1/x),
      |E x S-(4+2*x*h0 x*S)|≤C*S^2):
    UniformRemainder (fun x u=>E x (u/x)-(4+2*h0 x*u)):=by
  refine ⟨9*C,by positivity,?_⟩
  filter_upwards [B,eventually_gt_atTop (0:ℝ)] with x H X u U
  have U1:-3≤u:=U.1
  have U2:u≤ -1:=U.2
  have V:u/x∈Icc (-3/x) (-1/x):=⟨div_le_div_of_nonneg_right U1 X.le,div_le_div_of_nonneg_right U2 X.le⟩
  have K:=H _ V
  rw [show 4+2*x*h0 x*(u/x)=4+2*h0 x*u by field_simp [X.ne'] <;>ring] at K
  apply K.trans
  rw [div_pow,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg x)
  have G:u^2≤9:=by nlinarith [mul_nonneg (show 0≤u+3 by linarith) (show 0≤3-u by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left G CP]

theorem uniform_small_remainder {R:ℝ→ℝ→ℝ} (B:UniformRemainder R):
    ∀ᶠx in atTop,∀u∈window,|R x u|<1/4:=by
  obtain ⟨C,CP,K⟩:=B
  have T:Tendsto (fun x:ℝ=>C/x^2) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,inv_pow] using (tendsto_inv_atTop_zero.pow 2).const_mul C
  filter_upwards [K,T.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/4))] with x X H u U
  exact (X u U).trans_lt H

theorem selected_root_exists {R:ℝ→ℝ→ℝ} (B:UniformRemainder R)
    (D:∀ᶠx in atTop,ContinuousOn (R x) window):
    ∀ᶠx in atTop,∃u∈window,shiftedSquared R x u=0:=by
  filter_upwards [uniform_small_remainder B,D,
    slope_limit.eventually (lt_mem_nhds (by norm_num:(3/4:ℝ)<1)),
    slope_limit.eventually (gt_mem_nhds (by norm_num:(1:ℝ)<5/4))] with x K H A C
  have L:=K (-3) (by norm_num [window])
  have U:=K (-1) (by norm_num [window])
  have F:ContinuousOn (shiftedSquared R x) window:=by
    unfold shiftedSquared
    exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.add H
  have G:shiftedSquared R x (-3)<0:=by
    unfold shiftedSquared
    have T:=abs_lt.mp L
    linarith
  have Q:0<shiftedSquared R x (-1):=by
    unfold shiftedSquared
    have T:=abs_lt.mp U
    linarith
  have E:0∈Icc (shiftedSquared R x (-3)) (shiftedSquared R x (-1)):=⟨G.le,Q.le⟩
  exact intermediate_value_Icc (by norm_num:(-3:ℝ)≤ -1) F E

theorem along_root_error {R:ℝ→ℝ→ℝ} {u:ℝ→ℝ} (B:UniformRemainder R)
    (W:∀ᶠx in atTop,u x∈window):
    Tendsto (fun x=>x*R x (u x)) atTop (𝓝 0):=by
  obtain ⟨C,CP,K⟩:=B
  have V:=tendsto_inv_atTop_zero.const_mul C
  rw [mul_zero] at V
  apply (tendsto_zero_iff_abs_tendsto_zero (fun x:ℝ=>x*R x (u x))).2
  change Tendsto (fun x:ℝ=>|x*R x (u x)|) atTop (𝓝 0)
  apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ V
  filter_upwards [K,W,eventually_gt_atTop (0:ℝ)] with x X U P
  rw [abs_mul,abs_of_pos P]
  calc
    x*|R x (u x)|≤x*(C/x^2):=mul_le_mul_of_nonneg_left (X _ U) P.le
    _=C*x⁻¹:=by field_simp [P.ne']

theorem physical_intercept {R:ℝ→ℝ→ℝ} {u:ℝ→ℝ}
    (B:UniformRemainder R) (W:∀ᶠx in atTop,u x∈window)
    (Z:∀ᶠx in atTop,shiftedSquared R x (u x)=0):
    Tendsto (fun x:ℝ=>x*((2+u x/x)-2)) atTop (𝓝 (-2))∧
    Tendsto (fun x:ℝ=>x^2*((2+u x/x)-2+2/x)) atTop (𝓝 (-1)):=by
  have E:=along_root_error B W
  have D:Tendsto (fun x:ℝ=>R x (u x)) atTop (𝓝 0):=by
    have H:=E.mul tendsto_inv_atTop_zero
    rw [zero_mul] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x P
    change (x*R x (u x))*x⁻¹=R x (u x)
    field_simp [P.ne']
  have H: Tendsto u atTop (𝓝 (-2)):=by
    have K:=(D.neg.sub_const 4).div (slope_limit.const_mul 2) (by norm_num)
    norm_num at K
    apply K.congr'
    filter_upwards [Z,slope_limit.eventually (lt_mem_nhds zero_lt_one)] with x Q P
    change (-R x (u x)-4)/(2*h0 x)=u x
    apply (div_eq_iff (by positivity)).2
    unfold shiftedSquared at Q
    linarith
  constructor
  · apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x P
    field_simp [P.ne'] <;>ring
  · have K:=((slope_correction.const_mul 4).sub E).div (slope_limit.const_mul 2) (by norm_num)
    norm_num at K
    apply K.congr'
    filter_upwards [Z,slope_limit.eventually (lt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)] with x Q P A
    change (4*(x*(h0 x-1))-x*R x (u x))/(2*h0 x)=_
    apply (div_eq_iff (by positivity)).2
    unfold shiftedSquared at Q
    calc
      4*(x*(h0 x-1))-x*R x (u x)=x*(u x+2)*(2*h0 x):=by nlinarith [congrArg (fun t:ℝ=>x*t) Q]
      _=x^2*(2+u x/x-2+2/x)*(2*h0 x):=by field_simp [A.ne'] <;>ring

end AdS5CFT4.Perturbative.Pomeron
#print axioms AdS5CFT4.Perturbative.Pomeron.selected_root_exists
#print axioms AdS5CFT4.Perturbative.Pomeron.physical_intercept
