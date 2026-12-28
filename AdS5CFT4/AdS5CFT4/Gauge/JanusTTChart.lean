import AdS5CFT4.Gauge.JanusTTSturm
import AdS5CFT4.Gauge.JanusTauJumpRange
/-! Actual normalized regular turning chart for the physical Sturm
weights. Both proper radial ends are at infinity. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTT
open AdS5CFT4.Protected.DilatonJanus AdS5CFT4.Gauge.JanusTau Real Filter Set MeasureTheory
open scoped Topology Interval
def yChart(t v:ℝ):ℝ:=t*(1-v^2)
def pChart(t v:ℝ):ℝ:=sqrt (normQ t v)/(sqrt t*yChart t v)
def mChart(t v:ℝ):ℝ:=sqrt t/(yChart t v^2*sqrt (normQ t v))
theorem chart_geometry {t v:ℝ}(ht:1≤t)(hu:t<4/3)(hv:|v|<1):
    let B:=positiveBranch t ht hu
    let x:=sqrt t*v
    x∈B.domain ∧ B.y x=yChart t v ∧ B.Q x=normQ t v:=by
  dsimp only
  have h:0<t:=by linarith
  refine ⟨?_,?_,actual_Q_chart ht hu v⟩
  · rw [Branch.domain]
    change sqrt t*v∈Ioo (-sqrt t) (sqrt t)
    have E:=abs_lt.mp hv
    exact ⟨by nlinarith only [mul_lt_mul_of_pos_left E.1 (sqrt_pos.2 h)],
      by simpa using mul_lt_mul_of_pos_left E.2 (sqrt_pos.2 h)⟩
  · unfold Branch.y positiveBranch yChart
    rw [mul_pow,sq_sqrt h.le];ring
theorem chart_weights {t v:ℝ}(ht:1≤t)(hu:t<4/3)(hv:|v|<1):
    let B:=positiveBranch t ht hu
    let x:=sqrt t*v
    let J:=sqrt t*B.lapse x
    HasDerivAt (fun w=>B.proper (sqrt t*w)) J v ∧
    0<J ∧ pChart t v=exp (4*B.warp x)/J ∧ mChart t v=J*exp (2*B.warp x):=by
  dsimp only
  let B:=positiveBranch t ht hu
  let x:=sqrt t*v
  have ⟨hx,Y,Q⟩:=chart_geometry ht hu hv
  change x∈B.domain at hx
  change B.y x=yChart t v at Y
  change B.Q x=normQ t v at Q
  have J:HasDerivAt (fun w=>B.proper (sqrt t*w)) (sqrt t*B.lapse x) v:=by
    convert (B.proper_jet hx).comp v ((hasDerivAt_id' v).const_mul (sqrt t)) using 1
    · rfl
    · simp
      ring
  have P:0<sqrt t:=sqrt_pos.2 (by linarith)
  have E:exp (2*B.warp x)=(B.y x)⁻¹:=by
    rw [←B.exp_warp hx,←exp_neg];congr 1;ring
  have E4:exp (4*B.warp x)=((B.y x)⁻¹)^2:=by rw [←E,←exp_nat_mul];congr 1;norm_num;ring
  refine ⟨J,mul_pos P (B.lapse_pos hx),?_,?_⟩
  · change pChart t v=exp (4*B.warp x)/(sqrt t*B.lapse x)
    rw [E4];unfold pChart Branch.lapse
    rw [Y,Q]
    field_simp [P.ne',(B.interior_y hx).1.ne',show yChart t v≠0 by rw [←Y];exact (B.interior_y hx).1.ne',
      show sqrt (normQ t v)≠0 by rw [←Q];exact (sqrt_pos.2 (B.positive_Q (B.inner_to_closed hx)).1).ne']
    <;>ring
  · change mChart t v=(sqrt t*B.lapse x)*exp (2*B.warp x)
    rw [E];unfold mChart Branch.lapse
    rw [Y,Q]
    field_simp [show yChart t v≠0 by rw [←Y];exact (B.interior_y hx).1.ne',
      show sqrt (normQ t v)≠0 by rw [←Q];exact (sqrt_pos.2 (B.positive_Q (B.inner_to_closed hx)).1).ne']
    <;>ring
theorem chart_pullback {t v:ℝ}(ht:1≤t)(hu:t<4/3)(hv:|v|<1)(h:ℝ→ℝ)
    (hd:DifferentiableAt ℝ h ((positiveBranch t ht hu).proper (sqrt t*v))):
    let B:=positiveBranch t ht hu
    let x:=sqrt t*v
    let H:=fun w=>h (B.proper (sqrt t*w))
    pChart t v*deriv H v=exp (4*B.warp x)*deriv h (B.proper x) ∧
    pChart t v*(deriv H v)^2=(sqrt t*B.lapse x)*(exp (4*B.warp x)*(deriv h (B.proper x))^2) ∧
    mChart t v*(H v)^2=(sqrt t*B.lapse x)*exp (2*B.warp x)*(h (B.proper x))^2:=by
  dsimp only
  obtain ⟨J,jp,P,M⟩:=chart_weights ht hu hv
  have H:HasDerivAt (fun w=>h ((positiveBranch t ht hu).proper (sqrt t*w)))
      (deriv h ((positiveBranch t ht hu).proper (sqrt t*v))*(sqrt t*(positiveBranch t ht hu).lapse (sqrt t*v))) v:=hd.hasDerivAt.comp v J
  rw [H.deriv,P,M]
  have X: (positiveBranch t ht hu).lapse (sqrt t*v)≠0:=
    ((positiveBranch t ht hu).lapse_pos (chart_geometry ht hu hv).1).ne'
  constructor
  · field_simp [X,(sqrt_pos.2 (show 0<t by linarith)).ne']
  constructor
  · field_simp [X,(sqrt_pos.2 (show 0<t by linarith)).ne'] <;>ring
  · rfl
#print axioms chart_weights
#print axioms chart_pullback
end AdS5CFT4.Gauge.JanusTT
