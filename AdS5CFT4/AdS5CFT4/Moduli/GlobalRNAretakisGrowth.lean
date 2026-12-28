import AdS5CFT4.Moduli.GlobalRNAretakisJets
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Conditional horizon growth. The actual solution's field decay on
the degenerate horizon is an assumption, not a global decay theorem.
Nonzero conserved Aretakis charge forces the next derivative to grow
linearly under that assumption. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN.Aretakis
open Filter Set
open scoped Topology

/-- Elementary real asymptotic integration by the actual mean value
theorem; no hypothesis of monotonicity of either f or its derivative. -/
theorem linear_asymptotic {f d:ℝ→ℝ}{c:ℝ}(D:∀ t,HasDerivAt f (d t) t)
    (T:Tendsto d atTop (𝓝 c)):
    Tendsto (fun t=>f t/t) atTop (𝓝 c):=by
  rw [Metric.tendsto_atTop] at T ⊢
  intro eps ep
  obtain ⟨B,Bh⟩:=T (eps/2) (by positivity)
  let A:=max B 0
  let g:=fun t=>f t-c*t
  have Ap:0≤A:=le_max_right _ _
  have BA:B≤A:=le_max_left _ _
  have G:∀ t,HasDerivAt g (d t-c) t:=by
    intro t
    have J:HasDerivAt (fun x:ℝ=>c*x) c t:=by simpa using (hasDerivAt_id' t).const_mul c
    exact (D t).sub J
  refine ⟨max (A+1) (2*|g A|/eps+1),?_⟩
  intro t ht
  have At:A<t:=by linarith [le_trans (le_max_left (A+1) (2*|g A|/eps+1)) ht]
  have tp:0<t:=lt_of_le_of_lt Ap At
  have bt:2*|g A|/eps<t:=by linarith [le_trans (le_max_right (A+1) (2*|g A|/eps+1)) ht]
  have bg:|g A|<(eps/2)*t:=by
    have := (div_lt_iff₀ ep).mp bt
    linarith
  obtain ⟨u,hu,e⟩:=exists_hasDerivAt_eq_slope g (fun s=>d s-c) At
    (fun x _=>(G x).continuousAt.continuousWithinAt)
    (fun x _=>G x)
  have h:=Bh u (le_trans BA hu.1.le)
  rw [Real.dist_eq,e,abs_div,abs_of_pos (sub_pos.mpr At)] at h
  have h':|g t-g A|<eps/2*(t-A):=(div_lt_iff₀ (sub_pos.mpr At)).mp h
  have tri:|g t|≤|g t-g A|+|g A|:=by
    simpa only [sub_add_cancel] using abs_add_le (g t-g A) (g A)
  have z:eps/2*(t-A)≤eps/2*t:=mul_le_mul_of_nonneg_left (sub_le_self _ Ap) (by positivity)
  have Q:|g t|<eps*t:=by linarith
  rw [Real.dist_eq,show f t/t-c=g t/t by dsimp [g];field_simp [tp.ne'],
    abs_div,abs_of_pos tp]
  exact (div_lt_iff₀ tp).mpr Q

theorem radial_first_limit {L H a:ℝ}{U:ScalarJet}
    (Lp:0<L)(Hp:0<H)(ex:RN.extreme L H a)(s:solves L H a U)
    (D:Tendsto (fun t=>U.u t H) atTop (𝓝 0)):
    Tendsto (fun t=>U.dr t H) atTop (𝓝 (horizonCharge H U 0/2)):=by
  have T:=((tendsto_const_nhds (x:=horizonCharge H U 0)).sub (D.const_mul (3/H))).div_const 2
  simp only [mul_zero,sub_zero] at T
  apply T.congr'
  filter_upwards with t
  have E:=horizon_charge_conserved Lp Hp ex s t
  unfold horizonCharge at E ⊢
  linarith

theorem actual_second_charge_slope {L H a:ℝ}{U:ScalarJet}
    (Lp:0<L)(Hp:0<H)(ex:RN.extreme L H a)(s:solves L H a U)
    (D:Tendsto (fun t=>U.u t H) atTop (𝓝 0)):
    Tendsto (fun t=>secondCharge H U t/t) atTop
      (𝓝 (-(8/H^2+24/L^2)*horizonCharge H U 0/2)):=by
  apply linear_asymptotic (second_charge_driven Lp Hp ex s)
  convert (radial_first_limit Lp Hp ex s D).const_mul (-(8/H^2+24/L^2)) using 2 <;> ring

theorem actual_radial_second_growth {L H a:ℝ}{U:ScalarJet}
    (Lp:0<L)(Hp:0<H)(ex:RN.extreme L H a)(s:solves L H a U)
    (D:Tendsto (fun t=>U.u t H) atTop (𝓝 0)):
    Tendsto (fun t=>U.drr t H/t) atTop
      (𝓝 (-(8/H^2+24/L^2)*horizonCharge H U 0/4)):=by
  have A: Tendsto (fun t:ℝ=>t⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have B: Tendsto (fun t=>U.dr t H/t) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (radial_first_limit Lp Hp ex s D).mul A
  have C: Tendsto (fun t=>U.u t H/t) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using D.mul A
  have T:=(((actual_second_charge_slope Lp Hp ex s D).sub (B.const_mul (3/H))).add
    (C.const_mul (3/H^2))).div_const 2
  convert T using 1
  · funext t
    unfold secondCharge
    ring
  · congr 1
    ring

#print axioms linear_asymptotic
#print axioms actual_radial_second_growth
end AdS5CFT4.Moduli.Global.RN.Aretakis
