import AdS5CFT4.Gauge.FuchsNilpotentFundamental
import AdS5CFT4.Gauge.FuchsTaylorPrimitive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace AdS5CFT4.Gauge.FuchsTaylor
open Real Complex Filter Set
open scoped Topology
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
def nilpotentMode(Y:ℝ→End E)(N:End E)(c:E)(t:ℝ):E:=Y t (c+Real.log t • N c)
theorem nilpotent_fundamental_near_unit{Y:ℝ→End E}(H:AnalyticAt ℝ Y 0)(Y0:Y 0=1):
    ∃δ>0,∀t:ℝ,‖t‖<δ→IsUnit (Y t):=by
  obtain ⟨δ,dp,C⟩:=Metric.continuousAt_iff.mp H.continuousAt (1:ℝ) (by norm_num)
  refine ⟨δ,dp,?_⟩
  intro t ht
  have L:‖Y t-1‖<1:=by
    have E:=C (by simpa only [dist_zero_right] using ht)
    rwa [dist_eq_norm,Y0] at E
  apply end_unit_of_injective
  intro x y XY
  have Z:Y t (x-y)=0:=by rw [map_sub,XY,sub_self]
  have E:(Y t-1) (x-y)=-(x-y):=by change Y t (x-y)-(x-y)=_;rw [Z,zero_sub]
  have V:=(Y t-1).le_opNorm (x-y)
  rw [E,norm_neg] at V
  have P:‖x-y‖=0:=by
    by_contra H0
    have P0:0<‖x-y‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm H0)
    exact not_lt_of_ge V (by simpa only [one_mul] using mul_lt_mul_of_pos_right L P0)
  exact sub_eq_zero.mp (norm_eq_zero.mp P)
theorem nilpotent_mode_match(Y:ℝ→End E)(N:End E)(HN:∀v:E,N (N v)=0)(v:E)(t:ℝ)(U:IsUnit (Y t)):
    ∃c:E,nilpotentMode Y N c t=v:=by
  let x:=Ring.inverse (Y t) v
  let c:=x-Real.log t • N x
  let V:=N.restrictScalars ℝ
  have EE:N c=N x:=by unfold c;change V (x-Real.log t • N x)=_;rw [map_sub,map_smul];change N x-Real.log t • N (N x)=_;rw [HN,smul_zero,sub_zero]
  have Z:c+Real.log t • N c=x:=by rw [EE];unfold c;abel
  refine ⟨c,?_⟩
  unfold nilpotentMode
  rw [Z]
  exact congrArg (fun M:End E=>M v) (Ring.mul_inverse_cancel (Y t) U)
theorem nilpotent_mode_jet{A Y dY:ℝ→End E}(N:End E)(HN:∀v:E,N (N v)=0)(c:E){t:ℝ}(tp:0<t)
    (J:HasDerivAt Y (dY t) t)(EQ:t • dY t=(A t).comp (Y t)-(Y t).comp N):
    HasDerivAt (nilpotentMode Y N c) ((t⁻¹:ℝ) • A t (nilpotentMode Y N c t)) t:=by
  let v(r:ℝ):E:=c+Real.log r • N c
  have JV:HasDerivAt v ((t⁻¹:ℝ) • N c) t:=(Real.hasDerivAt_log tp.ne').smul_const (N c) |>.const_add c
  let R:=ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have JR:=R.hasFDerivAt.comp_hasDerivAt t J
  have F:HasDerivAt (nilpotentMode Y N c) (dY t (v t)+Y t ((t⁻¹:ℝ) • N c)) t:=JR.clm_apply JV
  have H:N (v t)=N c:=by
    let V:=N.restrictScalars ℝ
    change V (c+Real.log t • N c)=_
    rw [map_add,map_smul]
    change N c+Real.log t • N (N c)=_
    rw [HN,smul_zero,add_zero]
  have Q:=congrArg (fun L:End E=>L (v t)) EQ
  change t • dY t (v t)=A t (Y t (v t))-Y t (N (v t)) at Q
  rw [H] at Q
  have T:=congrArg (fun w:E=>(t⁻¹:ℝ) • w) Q
  rw [smul_smul,inv_mul_cancel₀ tp.ne',one_smul] at T
  have U:Y t ((t⁻¹:ℝ) • N c)=(t⁻¹:ℝ) • Y t (N c):=map_smul ((Y t).restrictScalars ℝ) _ _
  apply F.congr_deriv
  rw [T,U,smul_sub,sub_add_cancel]
  rfl
theorem nilpotent_mode_uv_limit{Y:ℝ→End E}(YA:AnalyticAt ℝ Y 0)(Y0:Y 0=1)(N:End E)(c:E):
    Tendsto (fun t:ℝ=>nilpotentMode Y N c t-Real.log t • N c) (𝓝[>] (0:ℝ)) (𝓝 c):=by
  obtain ⟨B,BA,δ,dp,BE⟩:=analytic_divided_difference YA
  have C1:Tendsto (fun t=>B t c) (𝓝[>] (0:ℝ)) (𝓝 (B 0 c)):=
    (BA.continuousAt.clm_apply continuousAt_const).continuousWithinAt.tendsto
  have C2:Tendsto (fun t=>B t (N c)) (𝓝[>] (0:ℝ)) (𝓝 (B 0 (N c))):=
    (BA.continuousAt.clm_apply continuousAt_const).continuousWithinAt.tendsto
  have T0:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have TL:Tendsto (fun t:ℝ=>t*Real.log t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [Real.rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have L:=((tendsto_const_nhds (x:=c)).add (T0.smul C1)).add (TL.smul C2)
  simp only [zero_smul,add_zero] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT dp] with t T
  have A:Y t=1+t • B t:=by simpa only [zero_add,Y0] using BE t (by simpa [Real.norm_eq_abs,abs_of_pos T.1] using T.2)
  unfold nilpotentMode
  rw [A]
  let V:=(B t).restrictScalars ℝ
  change c+t • V c+(t*Real.log t) • V (N c)=(c+Real.log t • N c)+t • V (c+Real.log t • N c)-Real.log t • N c
  rw [map_add,map_smul,smul_add,smul_smul]
  abel
#print axioms nilpotent_fundamental_near_unit
#print axioms nilpotent_mode_jet
#print axioms nilpotent_mode_uv_limit
end AdS5CFT4.Gauge.FuchsTaylor
