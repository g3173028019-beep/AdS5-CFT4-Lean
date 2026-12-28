import AdS5CFT4.SUSY.CrossedDOPhysicalDDisc
/-! An actual common open neighborhood of each winding point for all
ordinary long blocks. Reuse the same local logarithm, ensure the
hypergeometric argument remains strictly inside the disk and the
rational prefactor separated. Later absolute majorants will hold on
this entire open set, not only on the circle itself. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Complex Set Filter Blocks MarginalSpin LocalCircleLog
open scoped Topology ENNReal

def chartRegion(r t m b:ℝ):Set ℂ:=
  {z|m<‖1-z‖ ∧ ‖1-z‖<b ∧ ((1-z)/(1-path r t))∈Complex.slitPlane}

lemma actual_chartRegion_open(r t m b:ℝ):IsOpen (chartRegion r t m b):=by
  change IsOpen ({z:ℂ|m<‖1-z‖} ∩ ({z:ℂ|‖1-z‖<b} ∩
    ((fun z:ℂ=>(1-z)/(1-path r t)) ⁻¹' Complex.slitPlane)))
  exact (isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter
      (Complex.isOpen_slitPlane.preimage (by fun_prop)))

lemma actual_chartRegion_center(r t m b:ℝ)(P:0<r)(M:m<r)(B:r<b):path r t∈chartRegion r t m b:=by
  unfold chartRegion
  simp only [mem_setOf_eq,actual_circle_radius P]
  have N:1-path r t≠0:=by
    intro H;have J:=actual_circle_radius P t;rw [H,norm_zero] at J;linarith
  exact ⟨M,B,by rw [div_self N];exact Complex.one_mem_slitPlane⟩

lemma actual_chart_log_real(r t:ℝ)(P:0<r)(z:ℂ)(N:1-z≠0):
    (localLog r t z).re=Real.log ‖1-z‖:=by
  have H:0<‖1-z‖:=norm_pos_iff.mpr N
  unfold localLog LocalCircleLog.lift
  rw [Complex.add_re,Complex.log_re,norm_div,actual_circle_radius P,Real.log_div H.ne' P.ne']
  simp [Complex.add_re,Complex.mul_re]

lemma actual_chart_z_re(z:ℂ)(b:ℝ)(U:‖1-z‖<b)(B:b<1):0<z.re:=by
  have E:=Complex.re_le_norm (1-z)
  rw [Complex.sub_re,Complex.one_re] at E
  linarith

lemma actual_chart_sep_at(z:ℂ)(a b:ℝ)(B:0<b)(A:b<a)(Z:‖1-z‖<b):(a:ℂ)≠1-z:=by
  intro E
  rw [←E,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (B.trans A)] at Z
  linarith

theorem actual_localLog_analytic_at(r t:ℝ)(z:ℂ)(Z:((1-z)/(1-path r t))∈Complex.slitPlane):
    AnalyticAt ℂ (localLog r t) z:=by
  unfold localLog
  exact analyticAt_const.add ((by fun_prop:AnalyticAt ℂ (fun w:ℂ=>(1-w)/(1-path r t)) z).clog Z)

theorem actual_seed_chart_analytic_at(h r t:ℝ)(H:0<h)(z:ℂ)(B:‖1-z‖<1)
    (Z:((1-z)/(1-path r t))∈Complex.slitPlane):AnalyticAt ℂ (seedChart h r t) z:=by
  have A:‖1-z‖ₑ<1:=ENNReal.coe_lt_coe.mpr B
  have J:=((gauss (h:ℂ) h (2*h)).analyticOnNhd (1-z) (by
      rw [Metric.mem_eball,edist_zero_right]
      exact A.trans_le (gauss_radius _ _ _ (regular_h H))))
  have K:AnalyticAt ℂ (fun w:ℂ=>(gauss (h:ℂ) h (2*h)).sum (1-w)) z:=
    J.comp (analyticAt_const.sub analyticAt_id)
  unfold seedChart
  exact ((analyticAt_const.mul (actual_localLog_analytic_at r t z Z)).cexp').mul K

theorem actual_crossed_chart_analytic_on(δ g h a r t m b:ℝ)(G:0<g)(H:0<h)
    (B:0<b)(A:b<a)(A1:a<1)(z:ℂ)(Z:z∈chartRegion r t m b):
    AnalyticAt ℂ (crossedChart δ g h a r t) z:=by
  have U:‖1-z‖<1:=Z.2.1.trans (A.trans A1)
  have V:z∈Complex.slitPlane:=Or.inl (actual_chart_z_re z b Z.2.1 (A.trans A1))
  have K:AnalyticAt ℂ (LorentzInversion.powerChart δ r t) z:=by
    unfold LorentzInversion.powerChart
    exact (analyticAt_const.mul ((analyticAt_id.clog V).sub (actual_localLog_analytic_at r t z Z.2.2))).cexp'
  have N:(a:ℂ)-(1-z)≠0:=sub_ne_zero.mpr (actual_chart_sep_at z a b B A Z.2.1)
  have J:AnalyticAt ℂ (fun w:ℂ=>pref (a:ℂ) (1-w)) z:=by
    unfold pref
    fun_prop (disch:=exact N)
  have X:=actual_seed_chart_analytic_at h r t H z U Z.2.2
  have Y:=actual_seed_chart_analytic_at g r t G z U Z.2.2
  unfold crossedChart
  exact ((analyticAt_const.mul K).mul J).mul ((analyticAt_const.mul X).sub (analyticAt_const.mul Y))

#print axioms actual_chartRegion_open
#print axioms actual_chart_log_real
#print axioms actual_crossed_chart_analytic_on
end AdS5CFT4.SUSY.CrossedDO
