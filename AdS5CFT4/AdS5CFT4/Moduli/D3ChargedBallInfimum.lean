import AdS5CFT4.Moduli.D3ChargedBallCompetitors
/-! Joint finite-cutoff infimum expansion with a controlled quadratic
remainder. The exact mass primitive and charge primitive are verified
against the real hemisphere and lower calibrator; no stationary
family need be selected within the positive graph class. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedBall
open HeatBall MeasureTheory Filter Set
open scoped Interval Topology
theorem hemi_jet1(r:ℝ){z:ℝ}(zp:0<z):jet1 r z (-(r/z))=r^4/(2*S r z):=by
  unfold jet1 W A1 B1
  field_simp [(Spos r zp).ne',zp.ne'] <;>ring
theorem hemi_jet2(r:ℝ){z:ℝ}(zp:0<z):jet2 r z (-(r/z))= -r^4*z^2/(2*S r z):=by
  unfold jet2 W A2 B2
  field_simp [(Spos r zp).ne',zp.ne']
  linear_combination -(700*r^4*(S r z)^2)*(Ssq r z)

theorem trial_pointwise_upper {μ ν z M:ℝ}(r:ℝ)(zp:0<z)(zM:z≤M)
    (m:0≤μ)(n:0≤ν)(hs:μ*M^4≤1/2):
    density μ ν r z (-(r/z))≤graphDensity r z (-(r/z))+
      (μ+upperK M*(μ+ν)^2)*jet1 r z (-(r/z))+ν*jet2 r z (-(r/z)):=by
  have hp:=F_positive m n zp.le zM hs
  have h:=hemi_trial_bound r zp (lt_of_lt_of_le (by norm_num) hp)
  have h2:=reciprocal_charge_bound m n zp.le zM hp
  have rpos:0≤r^4/(2*S r z):=div_nonneg (by positivity) (by have hS:=Spos r zp; positivity)
  have h3:=mul_le_mul_of_nonneg_right h2 rpos
  rw [hemi_jet1 r zp,hemi_jet2 r zp]
  calc
    _≤_:=h
    _=graphDensity r z (-(r/z))+((μ-ν*z^2)/F μ ν z)*(r^4/(2*S r z)):=by ring
    _≤graphDensity r z (-(r/z))+((μ-ν*z^2)+upperK M*(μ+ν)^2)*(r^4/(2*S r z)):=by linarith only [h3]
    _=_:=by ring

theorem trial_integral_upper {b ε M μ ν:ℝ}(hb:0≤b)(hε:0<ε)(hRM:S b ε≤M)
    (m:0≤μ)(n:0≤ν)(hs:μ*M^4≤1/2):
    chargeTrial μ ν b ε≤ballPrimitive (b/ε)+(μ+upperK M*(μ+ν)^2)*P1 b ε+ν*P2 b ε:=by
  let Q:=hemisphereProfile (b:=b) hε
  have e0:(∫r in (0:ℝ)..b,graphDensity r (Q.z r) (Q.dz r))=ballPrimitive (b/ε):=by
    rw [←cal_int hb Q]
    apply intervalIntegral.integral_congr_Ioo_of_le hb
    intro r _
    exact (calibrated_hemisphere r _).symm
  have hp(r:ℝ)(hr:r∈Icc 0 b):0<F μ ν (Q.z r):=
    lt_of_lt_of_le (by norm_num) (F_positive m n (Q.pos _ hr).le ((hemisphere_id hε hr).2.2.trans hRM) hs)
  have c0:=(profile_rect_cont Q).2
  have c1:=continuous_jet1 Q
  have c2:=continuous_jet2 Q
  have c3:=density_cont Q.hcont Q.hdcont Q.pos hp
  rw [←uIcc_of_le hb] at c0 c1 c2 c3
  have c01:IntervalIntegrable (fun r=>graphDensity r (Q.z r) (Q.dz r)+(μ+upperK M*(μ+ν)^2)*jet1 r (Q.z r) (Q.dz r)) volume 0 b:=
    (c0.add (continuousOn_const.mul c1)).intervalIntegrable
  change (∫r in (0:ℝ)..b,density μ ν r (Q.z r) (Q.dz r))≤_
  rw [←e0,←integral_jet1 hb Q,←integral_jet2 hb Q,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add c0.intervalIntegrable (c1.intervalIntegrable.const_mul _),
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add
      c01 (c2.intervalIntegrable.const_mul ν)]
  apply intervalIntegral.integral_mono_on hb c3.intervalIntegrable
    ((c0.add (continuousOn_const.mul c1)).add (continuousOn_const.mul c2)).intervalIntegrable
  intro r hr
  exact trial_pointwise_upper r (Q.pos r hr) ((hemisphere_id hε hr).2.2.trans hRM) m n hs

def linArea(b ε μ ν:ℝ):ℝ:=ballPrimitive (b/ε)+μ*P1 b ε+ν*P2 b ε
theorem inf_bounds {b ε δ M:ℝ}(hb:0≤b)(hε:0<ε)(hδ:0<δ)(hδε:δ≤ε)(hRM:S b ε≤M):
    ∃C:ℝ,0≤C ∧∀μ ν:ℝ,0≤μ→0≤ν→μ+ν≤1→μ*M^4≤1/2→
      linArea b ε μ ν/(1+C*(μ+ν)^2)≤ infArea μ ν b ε δ M ∧
      infArea μ ν b ε δ M≤linArea b ε μ ν+upperK M*(μ+ν)^2*P1 b ε:=by
  obtain ⟨C,Cp,he⟩:=compact_error_bound b δ M hδ
  refine ⟨C,Cp,fun μ ν m n small hs=>?_⟩
  obtain ⟨P,p⟩:=trial_competitor hb hε hδε hRM μ ν
  have low(Q:chargedCompetitors μ ν b ε δ M):linArea b ε μ ν/(1+C*(μ+ν)^2)≤chargeMean μ ν Q.val:=
    physical_mean_lower hb m n small Cp he hs Q
  have bd:BddBelow (Set.range (fun Q:chargedCompetitors μ ν b ε δ M=>chargeMean μ ν Q.val)):=by
    refine ⟨linArea b ε μ ν/(1+C*(μ+ν)^2),?_⟩
    rintro _ ⟨Q,rfl⟩
    exact low Q
  unfold infArea
  constructor
  · refine le_csInf (s:=Set.range (fun Q:chargedCompetitors μ ν b ε δ M=>chargeMean μ ν Q.val))
      ⟨chargeMean μ ν P.val,P,rfl⟩ ?_
    rintro _ ⟨Q,rfl⟩
    exact low Q
  · refine (csInf_le bd ⟨P,rfl⟩).trans (p.trans_le ?_)
    have h:=trial_integral_upper hb hε hRM m n hs
    unfold linArea
    linarith only [h]

theorem absolute_inf_error {b ε δ M:ℝ}(hb:0≤b)(hε:0<ε)(hδ:0<δ)(hδε:δ≤ε)(hRM:S b ε≤M):
    ∃C:ℝ,0≤C ∧∀μ ν:ℝ,0≤μ→0≤ν→μ+ν≤1→μ*M^4≤1/2→
      |infArea μ ν b ε δ M-linArea b ε μ ν|≤C*(μ+ν)^2:=by
  obtain ⟨C,Cp,h⟩:=inf_bounds hb hε hδ hδε hRM
  let A:=|ballPrimitive (b/ε)|+|P1 b ε|+|P2 b ε|
  have Ap:0≤A:=by unfold A;positivity
  let K:=upperK M*|P1 b ε|
  have Kp:0≤K:=by unfold K upperK;positivity
  refine ⟨C*A+K,by positivity,fun μ ν m n small hs=>?_⟩
  obtain ⟨lo,up⟩:=h μ ν m n small hs
  let t:=μ+ν
  let l:=linArea b ε μ ν
  have lA:l≤A:=by
    unfold l linArea A
    have mp:μ≤1:=by linarith
    have np:ν≤1:=by linarith
    have e1:μ*P1 b ε≤|P1 b ε|:=calc
      _≤μ*|P1 b ε|:=mul_le_mul_of_nonneg_left (le_abs_self _) m
      _≤1*|P1 b ε|:=mul_le_mul_of_nonneg_right mp (abs_nonneg _)
      _=_:=one_mul _
    have e2:ν*P2 b ε≤|P2 b ε|:=calc
      _≤ν*|P2 b ε|:=mul_le_mul_of_nonneg_left (le_abs_self _) n
      _≤1*|P2 b ε|:=mul_le_mul_of_nonneg_right np (abs_nonneg _)
      _=_:=one_mul _
    linarith [le_abs_self (ballPrimitive (b/ε))]
  have e:l-C*A*t^2≤ infArea μ ν b ε δ M:=by
    have k:0≤C*t^2:=by positivity
    have hh:(l-C*A*t^2)*(1+C*t^2)≤l:=by
      nlinarith only [mul_le_mul_of_nonneg_left lA k,mul_nonneg (sq_nonneg (C*t^2)) Ap]
    exact ((le_div_iff₀ (by positivity:0<1+C*t^2)).mpr hh).trans lo
  have f:infArea μ ν b ε δ M≤l+K*t^2:=by
    refine up.trans ?_
    unfold K
    have h0:0≤upperK M*t^2:=by unfold upperK;positivity
    nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self (P1 b ε)) h0]
  apply abs_le.mpr
  have a:0≤C*A*t^2:=by positivity
  have bP:0≤K*t^2:=by positivity
  change -((C*A+K)*t^2)≤ infArea μ ν b ε δ M-l ∧ infArea μ ν b ε δ M-l≤(C*A+K)*t^2
  constructor <;>nlinarith only [a,bP,e,f]
#print axioms inf_bounds
#print axioms absolute_inf_error
end AdS5CFT4.Moduli.ChargedBall
