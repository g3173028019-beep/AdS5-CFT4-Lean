import AdS5CFT4.Protected.JanusDilatonProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Proper radial distance and the finite dilaton jump from actual
one-dimensional primitives. The simple-root chart gives a positive
lapse even at x=0, and quadrature for the scalar without an endpoint
divergence. Both proper radial directions are unbounded; the
finite jump is not confused with the half-BPS Janus entropy. -/
noncomputable section
namespace AdS5CFT4.Protected.DilatonJanus.Branch
open Real Set Filter MeasureTheory
open scoped Topology Interval
lemma y_cont(B:Branch):Continuous B.y:=by unfold y;fun_prop
lemma Q_cont(B:Branch):Continuous B.Q:=by unfold Q quotient y;fun_prop
lemma lapse_cont(B:Branch){x:ℝ}(h:x∈B.domain):ContinuousAt B.lapse x:=by
  have H:0<B.y x:=(B.interior_y h).1
  have Q:0<B.Q x:=(B.positive_Q (B.inner_to_closed h)).1
  unfold lapse
  exact continuousAt_const.div (B.y_cont.continuousAt.mul
    (Real.continuous_sqrt.continuousAt.comp B.Q_cont.continuousAt))
    (mul_ne_zero H.ne' (sqrt_pos_of_pos Q).ne')
lemma scalarSlope_cont(B:Branch){x:ℝ}(h:x∈B.closedDomain):ContinuousAt B.scalarSlope x:=by
  have Q:0<B.Q x:=(B.positive_Q h).1
  unfold scalarSlope
  exact (B.y_cont.continuousAt.const_mul B.c).div
    (Real.continuous_sqrt.continuousAt.comp B.Q_cont.continuousAt) (sqrt_pos_of_pos Q).ne'
def proper(B:Branch)(x:ℝ):ℝ:=∫t in (0:ℝ)..x,B.lapse t
def scalar(B:Branch)(x:ℝ):ℝ:=∫t in (0:ℝ)..x,B.scalarSlope t
lemma uIcc_inside(B:Branch){x t:ℝ}(hx:x∈B.domain)(ht:t∈[[0,x]]):t∈B.domain:=by
  exact ⟨(lt_min B.zero_inside.1 hx.1).trans_le ht.1,ht.2.trans_lt (max_lt_iff.mpr ⟨B.zero_inside.2,hx.2⟩)⟩
lemma uIcc_closed(B:Branch){x t:ℝ}(hx:x∈B.closedDomain)(ht:t∈[[0,x]]):t∈B.closedDomain:=by
  exact ⟨(le_min B.zero_inside.1.le hx.1).trans ht.1,ht.2.trans (max_le_iff.mpr ⟨B.zero_inside.2.le,hx.2⟩)⟩
theorem proper_jet(B:Branch){x:ℝ}(h:x∈B.domain):HasDerivAt B.proper (B.lapse x) x:=by
  have M:Measurable B.lapse:=by unfold lapse Q quotient y;fun_prop
  have I:IntervalIntegrable B.lapse volume 0 x:=by
    apply ContinuousOn.intervalIntegrable
    intro t ht;exact (B.lapse_cont (B.uIcc_inside h ht)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right I M.stronglyMeasurable.stronglyMeasurableAtFilter (B.lapse_cont h)
theorem scalar_jet(B:Branch){x:ℝ}(h:x∈B.closedDomain):HasDerivAt B.scalar (B.scalarSlope x) x:=by
  have M:Measurable B.scalarSlope:=by unfold scalarSlope Q quotient y;fun_prop
  have I:IntervalIntegrable B.scalarSlope volume 0 x:=by
    apply ContinuousOn.intervalIntegrable
    intro t ht;exact (B.scalarSlope_cont (B.uIcc_closed h ht)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right I M.stronglyMeasurable.stronglyMeasurableAtFilter (B.scalarSlope_cont h)
theorem proper_strict(B:Branch):StrictMonoOn B.proper B.domain:=by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro x hx;exact (B.proper_jet hx).continuousAt.continuousWithinAt
  · intro x hx
    have h:=interior_subset hx
    rw [(B.proper_jet h).deriv]
    exact B.lapse_pos h
theorem lapse_lower(B:Branch){x:ℝ}(h:x∈B.domain):1/B.y x≤B.lapse x:=by
  have Q:=B.positive_Q (B.inner_to_closed h)
  have S:0<sqrt (B.Q x):=sqrt_pos_of_pos Q.1
  have L:sqrt (B.Q x)≤1:=by rw [←sqrt_one];exact sqrt_le_sqrt Q.2
  have P:0<B.y x:=(B.interior_y h).1
  unfold lapse
  exact one_div_le_one_div_of_le (mul_pos P S) (mul_le_of_le_one_right P.le L)
def baseline(B:Branch)(x:ℝ):ℝ:=log ((B.radius+x)/(B.radius-x))/(2*B.radius)
lemma baseline_jet(B:Branch){x:ℝ}(h:x∈B.domain):HasDerivAt B.baseline (1/B.y x) x:=by
  have Hp:0<B.radius+x:=by linarith [h.1]
  have Hm:0<B.radius-x:=by linarith [h.2]
  have K:((B.radius+x)/(B.radius-x))≠0:=(div_pos Hp Hm).ne'
  have E:=(((hasDerivAt_id' x).const_add B.radius).fun_div
       ((hasDerivAt_id' x).const_sub B.radius) Hm.ne').log K
  unfold baseline
  apply (E.div_const (2*B.radius)).congr_deriv
  simp only [one_mul,neg_one_mul,sub_neg_eq_add]
  have Z:B.y x≠0:=(B.interior_y h).1.ne'
  have R:B.radius≠0:=B.radius_pos.ne'
  field_simp [Hp.ne',Hm.ne',Z,R]
  unfold y
  rw [←B.radius_sq]
  ring
theorem baseline_zero(B:Branch):B.baseline 0=0:=by simp [baseline,B.radius_pos.ne']
theorem proper_zero(B:Branch):B.proper 0=0:=by simp [proper]
theorem proper_beyond_baseline(B:Branch){x:ℝ}(h:x∈B.domain):
   (x≤0→B.proper x≤B.baseline x)∧(0≤x→B.baseline x≤B.proper x):=by
  have M:MonotoneOn (fun t=>B.proper t-B.baseline t) B.domain:=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · intro t ht;exact ((B.proper_jet ht).sub (B.baseline_jet ht)).continuousAt.continuousWithinAt
    · intro t ht;exact ((B.proper_jet (interior_subset ht)).sub (B.baseline_jet (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      change 0≤deriv (B.proper-B.baseline) t
      rw [((B.proper_jet (interior_subset ht)).sub (B.baseline_jet (interior_subset ht))).deriv]
      exact sub_nonneg.mpr (B.lapse_lower (interior_subset ht))
  constructor
  · intro e;have H:=M h B.zero_inside e
    dsimp only at H;rw [B.proper_zero,B.baseline_zero] at H;linarith
  · intro e;have H:=M B.zero_inside h e
    dsimp only at H;rw [B.proper_zero,B.baseline_zero] at H;linarith
def baselineInv(B:Branch)(u:ℝ):ℝ:=
  B.radius*(exp (2*B.radius*u)-1)/(exp (2*B.radius*u)+1)
lemma baselineInv_inside(B:Branch)(u:ℝ):B.baselineInv u∈B.domain:=by
  unfold baselineInv domain
  have E:0<exp (2*B.radius*u):=exp_pos _
  have R:=B.radius_pos
  constructor
  · apply (lt_div_iff₀ (by positivity)).2;nlinarith
  · apply (div_lt_iff₀ (by positivity)).2;nlinarith
lemma baselineInv_sign(B:Branch)(u:ℝ):
    (u≤0→B.baselineInv u≤0)∧(0≤u→0≤B.baselineInv u):=by
  unfold baselineInv
  have R:=B.radius_pos
  constructor
  · intro h;apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos R.le (sub_nonpos.mpr (exp_le_one_iff.mpr (by nlinarith)))
  · intro h;apply div_nonneg _ (by positivity)
    exact mul_nonneg R.le (sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity)))
lemma baselineInv_correct(B:Branch)(u:ℝ):B.baseline (B.baselineInv u)=u:=by
  have H:0<exp (2*B.radius*u):=exp_pos _
  have R:B.radius≠0:=B.radius_pos.ne'
  have A:exp (2*B.radius*u)+1≠0:=by positivity
  unfold baseline baselineInv
  have E:(B.radius+B.radius*(exp (2*B.radius*u)-1)/(exp (2*B.radius*u)+1))/
      (B.radius-B.radius*(exp (2*B.radius*u)-1)/(exp (2*B.radius*u)+1))=exp (2*B.radius*u):=by
    field_simp [A,R] <;>ring
  rw [E,log_exp]
  field_simp [R]
theorem proper_surj(B:Branch)(u:ℝ):∃x∈B.domain,B.proper x=u:=by
  let a:=B.baselineInv (-(|u|+1))
  let b:=B.baselineInv (|u|+1)
  have aH:a∈B.domain:=B.baselineInv_inside _
  have bH:b∈B.domain:=B.baselineInv_inside _
  have a0:a≤0:=(B.baselineInv_sign _).1 (by linarith [abs_nonneg u])
  have b0:0≤b:=(B.baselineInv_sign _).2 (by positivity)
  have C:ContinuousOn B.proper (Icc a b):=by
    intro x hx;exact (B.proper_jet ⟨aH.1.trans_le hx.1,hx.2.trans_lt bH.2⟩).continuousAt.continuousWithinAt
  have ha:B.proper a<u:=by
    have E: B.proper a≤B.baseline a:=(B.proper_beyond_baseline aH).1 a0
    have F:B.baseline a=-(|u|+1):=B.baselineInv_correct _
    linarith [neg_abs_le u]
  have hb:u<B.proper b:=by
    have E:B.baseline b≤B.proper b:=(B.proper_beyond_baseline bH).2 b0
    have F:B.baseline b=|u|+1:=B.baselineInv_correct _
    linarith [le_abs_self u]
  obtain ⟨x,hx,e⟩:=intermediate_value_Icc (a0.trans b0) C ⟨ha.le,hb.le⟩
  exact ⟨x,⟨aH.1.trans_le hx.1,hx.2.trans_lt bH.2⟩,e⟩
def jump(B:Branch):ℝ:=B.scalar B.radius-B.scalar (-B.radius)
theorem end_scalar(B:Branch):
  Tendsto B.scalar (𝓝[<] B.radius) (𝓝 (B.scalar B.radius))∧
  Tendsto B.scalar (𝓝[>] (-B.radius)) (𝓝 (B.scalar (-B.radius))):=by
  have rp:=B.radius_pos
  exact ⟨(B.scalar_jet ⟨by linarith,le_rfl⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    (B.scalar_jet ⟨le_rfl,by linarith⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
theorem scalar_odd(B:Branch)(x:ℝ):B.scalar (-x)=-B.scalar x:=by
  unfold scalar
  have E(t:ℝ):B.scalarSlope (-t)=B.scalarSlope t:=by unfold scalarSlope Q y;congr 1 <;>ring
  have H:=intervalIntegral.integral_comp_neg (f:=B.scalarSlope) (a:=0) (b:=x)
  simp_rw [E,neg_zero] at H
  rw [intervalIntegral.integral_symm]
  rw [←H]
theorem finite_jump_exact(B:Branch):B.jump=2*B.scalar B.radius:=by
  unfold jump;rw [B.scalar_odd];ring
#print axioms proper_surj
#print axioms end_scalar
#print axioms finite_jump_exact
end AdS5CFT4.Protected.DilatonJanus.Branch
