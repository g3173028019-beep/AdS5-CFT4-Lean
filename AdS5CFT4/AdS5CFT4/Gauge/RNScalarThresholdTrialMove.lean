import AdS5CFT4.Gauge.RNScalarThresholdScaling
import AdS5CFT4.Gauge.RNScalarCompactC1
/-! Transport the already constructed true logarithmic near-horizon
negative trial to the independent compact Rayleigh family. Genuine
value and derivative vanish at both transformed endpoints. The
inverse-radius test is recovered exactly, including its actual slope.
No unproved smooth cutoff approximation is needed. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar.Threshold
open Real Set MeasureTheory AdS5CFT4.Gauge.RNScalar
open scoped Interval Topology

def left(H ε T:ℝ):ℝ:=invRadius H (hi H ε T)
def right(H ε T:ℝ):ℝ:=invRadius H (lo H ε T)
def moved(H ε T x:ℝ):ℝ:=(invRadius H x)^2*trialCore H ε T (invRadius H x)
def movedD(H ε T x:ℝ):ℝ:=
  -H/x^2*(2*invRadius H x*trialCore H ε T (invRadius H x)+
    (invRadius H x)^2*trialCoreD H ε T (invRadius H x))

theorem original_range {H ε T:ℝ}(hp:0<H)(ep:0<ε)(Tp:0<T):
    H<lo H ε T ∧ lo H ε T<hi H ε T:=⟨zoom_exterior ep T 0,support_order ep Tp⟩

theorem transformed_range {H ε T:ℝ}(hp:0<H)(ep:0<ε)(Tp:0<T):
    0<left H ε T ∧ left H ε T<right H ε T ∧ right H ε T<1:=by
  obtain ⟨A,B⟩:=original_range hp ep Tp
  have P:=hp.trans A
  unfold left right invRadius
  exact ⟨div_pos hp (P.trans B),div_lt_div_of_pos_left hp P B,(div_lt_one P).mpr A⟩

theorem inverse_inverse {H x:ℝ}(hp:0<H)(xp:0<x):invRadius H (invRadius H x)=x:=by
  unfold invRadius;field_simp [hp.ne',xp.ne']
theorem inverse_left {H ε T:ℝ}(hp:0<H)(ep:0<ε)(Tp:0<T):
    invRadius H (left H ε T)=hi H ε T:=by
  have Q:=original_range hp ep Tp
  exact inverse_inverse hp (hp.trans (Q.1.trans Q.2))
theorem inverse_right {H ε T:ℝ}(hp:0<H)(ep:0<ε)(Tp:0<T):
    invRadius H (right H ε T)=lo H ε T:=inverse_inverse hp (hp.trans (zoom_exterior ep T 0))

theorem maps_original {H ε T:ℝ}(hp:0<H)(ep:0<ε)(Tp:0<T):
    MapsTo (invRadius H) (Icc (left H ε T) (right H ε T)) (Icc (lo H ε T) (hi H ε T)):=by
  intro x hx
  obtain ⟨L,_,_⟩:=transformed_range hp ep Tp
  have xp:=L.trans_le hx.1
  have A:=div_le_div_of_nonneg_left hp.le xp hx.2
  have B:=div_le_div_of_nonneg_left hp.le L hx.1
  change invRadius H (right H ε T) ≤ invRadius H x at A
  change invRadius H x ≤ invRadius H (left H ε T) at B
  rw [inverse_right hp ep Tp] at A
  rw [inverse_left hp ep Tp] at B
  exact ⟨A,B⟩

theorem moved_jet {H ε T x:ℝ}(hp:0<H)(ep:0<ε)(Tp:0<T)(hx:x∈Icc (left H ε T) (right H ε T)):
    HasDerivAt (moved H ε T) (movedD H ε T x) x:=by
  have xp:0<x:=(transformed_range hp ep Tp).1.trans_le hx.1
  have R:=invRadius_jet (H:=H) xp
  have P:H < invRadius H x:=(zoom_exterior ep T 0).trans_le (maps_original hp ep Tp hx).1
  have C:=actual_core_jet ep Tp P
  unfold moved movedD
  apply ((R.pow 2).fun_mul (C.comp x R)).congr_deriv
  simp only [Pi.pow_apply,Function.comp_apply]
  ring

theorem moved_cont {H ε T:ℝ}(hp:0<H)(ep:0<ε)(Tp:0<T):
    ContinuousOn (moved H ε T) (Icc (left H ε T) (right H ε T)) ∧
    ContinuousOn (movedD H ε T) (Icc (left H ε T) (right H ε T)):=by
  have L:0<left H ε T:=(transformed_range hp ep Tp).1
  have R:ContinuousOn (invRadius H) (Icc (left H ε T) (right H ε T)):=by
    unfold invRadius
    exact continuousOn_const.div continuous_id.continuousOn (fun x hx=>(L.trans_le hx.1).ne')
  have P:MapsTo (invRadius H) (Icc (left H ε T) (right H ε T)) (Ioi H):=
    fun x hx=>(zoom_exterior ep T 0).trans_le (maps_original hp ep Tp hx).1
  obtain ⟨C,D⟩:=core_continuous (H:=H) (T:=T) ep
  have A:=C.comp R P
  have B:=D.comp R P
  have U:ContinuousOn (fun x:ℝ=>-H/x^2) (Icc (left H ε T) (right H ε T)):=
    continuousOn_const.div (continuous_id.continuousOn.pow 2) (fun x hx=>pow_ne_zero 2 (L.trans_le hx.1).ne')
  exact ⟨(R.pow 2).mul A,U.mul (((R.const_mul 2).mul A).add ((R.pow 2).mul B))⟩

theorem moved_nonzero {H ε T:ℝ}(hp:0<H)(ep:0<ε)(Tp:0<T):
    ∃x∈Ioo (left H ε T) (right H ε T),moved H ε T x≠0:=by
  let u:=zoom H ε T (1/2)
  have A:lo H ε T<u:=zoom_mono ep Tp (by norm_num)
  have B:u<hi H ε T:=zoom_mono ep Tp (by norm_num)
  have P:=hp.trans ((zoom_exterior ep T 0).trans A)
  have Q:=hp.trans (zoom_exterior ep T 0)
  let x:=invRadius H u
  have x0:0<x:=div_pos hp P
  have M:x∈Ioo (left H ε T) (right H ε T):=
    ⟨div_lt_div_of_pos_left hp P B,div_lt_div_of_pos_left hp Q A⟩
  have Y:0<trialCore H ε T u:=by
    have p0:=compact_nonzero (H:=H) ep Tp
    change 0<compactTrial H ε T u at p0
    have E:compactTrial H ε T u=trialCore H ε T u:=Set.piecewise_eq_of_mem _ _ _ ⟨A.le,B.le⟩
    rwa [E] at p0
  refine ⟨x,M,?_⟩
  unfold moved x
  rw [inverse_inverse hp P]
  exact (mul_pos (sq_pos_of_pos P) Y).ne'

theorem moved_endpoints {H ε T:ℝ}(hp:0<H)(ep:0<ε)(Tp:0<T):
    moved H ε T (left H ε T)=0 ∧ moved H ε T (right H ε T)=0 ∧
    movedD H ε T (left H ε T)=0 ∧ movedD H ε T (right H ε T)=0:=by
  obtain ⟨A,B,C,D⟩:=zero_endpoint (H:=H) ep Tp
  unfold moved movedD
  change trialCore H ε T (lo H ε T)=0 at A
  change trialCore H ε T (hi H ε T)=0 at B
  change trialCoreD H ε T (lo H ε T)=0 at C
  change trialCoreD H ε T (hi H ε T)=0 at D
  rw [inverse_left hp ep Tp,inverse_right hp ep Tp,A,B,C,D]
  simp

def movedTrial(H ε T:ℝ)(hp:0<H)(ep:0<ε)(Tp:0<T):Trial where
  l:=left H ε T
  r:=right H ε T
  l0:=(transformed_range hp ep Tp).1
  lr:=(transformed_range hp ep Tp).2.1
  r1:=(transformed_range hp ep Tp).2.2
  Y:=moved H ε T
  DY:=movedD H ε T
  yc:=(moved_cont hp ep Tp).1
  dyc:=(moved_cont hp ep Tp).2
  actual:=fun x hx=>moved_jet hp ep Tp (Ioo_subset_Icc_self hx)
  zeroL:=(moved_endpoints hp ep Tp).1
  zeroR:=(moved_endpoints hp ep Tp).2.1
  zeroDL:=(moved_endpoints hp ep Tp).2.2.1
  zeroDR:=(moved_endpoints hp ep Tp).2.2.2
  massPos:=positive_mass_norm (transformed_range hp ep Tp).1 (transformed_range hp ep Tp).2.1.le
    (moved_cont hp ep Tp).1 (moved_nonzero hp ep Tp)

theorem recovered_trial {H ε T u:ℝ}(hp:0<H)(up:0<u):
    testCore H (moved H ε T) u=trialCore H ε T u ∧
    testCoreD H (moved H ε T) (movedD H ε T) u=trialCoreD H ε T u:=by
  have E:invRadius H (H/u)=u:=inverse_inverse hp up
  unfold testCore testCoreD moved movedD
  rw [E]
  constructor <;>field_simp [hp.ne',up.ne'] <;>ring

#print axioms movedTrial
#print axioms recovered_trial
end AdS5CFT4.Gauge.RNScalar.Threshold
