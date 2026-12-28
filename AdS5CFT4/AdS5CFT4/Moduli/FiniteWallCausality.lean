import AdS5CFT4.Moduli.FiniteWallStress
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Actual bulk causal paths kept on the retained interior side
of the finite black-D3 wall: no bulk metric shortcut relative to
the induced wall light cone, independent of thermodynamic dP/dε.
All curves stay in the regular static exterior H<r≤R. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteWall
open Black Ix Real Set MeasureTheory
open scoped Topology BigOperators

abbrev Space:=EuclideanSpace ℝ (Fin 3)
abbrev Internal:=EuclideanSpace ℝ (Fin 6)

def efTangent(L H r dt dr:ℝ)(dx:Space):Ix→ℝ
| v=>dt+dr/lapse L H r
| Ix.r=>dr
| x i=>dx i

def actualNorm(L H r dt dr:ℝ)(dx:Space)(dy:Internal):ℝ:=
  sum5 (fun i=>sum5 (fun j=>metric L r (lapse L H r) i j *
    efTangent L H r dt dr dx i * efTangent L H r dt dr dx j))+L^2*‖dy‖^2

theorem actual_static_norm {L H r:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r)(dt dr:ℝ)
    (dx:Space)(dy:Internal):
    actualNorm L H r dt dr dx dy= -lapse L H r*dt^2+
      dr^2/lapse L H r+(r/L)^2*‖dx‖^2+L^2*‖dy‖^2:=by
  have wp:=wcut_pos Hp hr
  have rp:=Hp.trans hr
  obtain ⟨_,hf,_,_⟩:=black_cutoff_jet Lp Hp hr
  have fpos:0<lapse L H r:=by rw [hf];positivity
  unfold actualNorm sum5
  simp [metric,efTangent,ite_mul,Finset.sum_ite_eq',EuclideanSpace.real_norm_sq_eq,mul_assoc]
  rw [Finset.mul_sum]
  field_simp [fpos.ne',Lp.ne'] <;>ring

theorem redshift_monotone {H r R:ℝ}(Hp:0<H)(hr:H<r)(hle:r≤R):
    wcut H r≤wcut H R:=by
  have rp:=Hp.trans hr
  have Rp:=rp.trans_le hle
  unfold wcut
  apply Real.sqrt_le_sqrt
  have B:H/R≤H/r:=div_le_div_of_nonneg_left Hp.le rp hle
  linarith [pow_le_pow_left₀ (by positivity : 0≤H/R) B 4]

theorem actual_wall_point_bound {L H r R:ℝ}(Lp:0<L)(Hp:0<H)(hr:H<r)(hle:r≤R)
    (dt dr:ℝ)(dx:Space)(dy:Internal)(tp:0≤dt)
    (causal:actualNorm L H r dt dr dx dy≤0):
    ‖dx‖≤wcut H R*dt:=by
  obtain ⟨_,hf,_,_⟩:=black_cutoff_jet Lp Hp hr
  have wp:=wcut_pos Hp hr
  have rp:=Hp.trans hr
  have fpos:0<lapse L H r:=by rw [hf];positivity
  have E: (r/L)^2*‖dx‖^2≤lapse L H r*dt^2:=by
    rw [actual_static_norm Lp Hp hr] at causal
    linarith [show 0≤dr^2/lapse L H r by positivity,show 0≤L^2*‖dy‖^2 by positivity]
  rw [hf,mul_pow, mul_assoc] at E
  have S:‖dx‖^2≤(wcut H r*dt)^2:=by
    rw [mul_pow]
    exact (mul_le_mul_iff_of_pos_left (by positivity : 0<(r/L)^2)).mp E
  exact (le_of_sq_le_sq S (by positivity)).trans (mul_le_mul_of_nonneg_right (redshift_monotone Hp hr hle) tp)

theorem actual_wall_endpoint_bound {L H R a b:ℝ}(Lp:0<L)(Hp:0<H)(HR:H<R)(ab:a≤b)
    (r t:ℝ→ℝ)(u:ℝ→Space)(dt dr:ℝ→ℝ)(du:ℝ→Space)(dy:ℝ→Internal)
    (ct:ContinuousOn t (Icc a b))(cu:ContinuousOn u (Icc a b))
    (cdt:ContinuousOn dt (Icc a b))(cdu:ContinuousOn du (Icc a b))
    (jt:∀s∈Ioo a b,HasDerivAt t (dt s) s)(ju:∀s∈Ioo a b,HasDerivAt u (du s) s)
    (reg:∀s∈Icc a b,H<r s ∧ r s≤R ∧ 0≤dt s ∧ actualNorm L H (r s) (dt s) (dr s) (du s) (dy s)≤0):
    (R/L)*‖u b-u a‖≤Real.sqrt (lapse L H R)*(t b-t a):=by
  have di:IntervalIntegrable du volume a b:=(by rwa [uIcc_of_le ab]:ContinuousOn du (uIcc a b)).intervalIntegrable
  have ti:IntervalIntegrable dt volume a b:=(by rwa [uIcc_of_le ab]:ContinuousOn dt (uIcc a b)).intervalIntegrable
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab cu ju di
  have T:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab ct jt ti
  have B:∀s∈Icc a b,‖du s‖≤wcut H R*dt s:=by
    intro s hs
    obtain ⟨hr,hR,tp,C⟩:=reg s hs
    exact actual_wall_point_bound Lp Hp hr hR _ _ _ _ tp C
  have D:‖u b-u a‖≤wcut H R*(t b-t a):=by
    rw [←E,←T,←intervalIntegral.integral_const_mul]
    exact (intervalIntegral.norm_integral_le_integral_norm ab).trans
      (intervalIntegral.integral_mono_on ab di.norm (ti.const_mul _) B)
  obtain ⟨_,_,hs,_⟩:=black_cutoff_jet Lp Hp HR
  rw [hs,mul_assoc]
  exact mul_le_mul_of_nonneg_left D (by have:=Hp.trans HR;positivity)

#print axioms actual_static_norm
#print axioms actual_wall_point_bound
#print axioms actual_wall_endpoint_bound
end AdS5CFT4.Moduli.FiniteWall
