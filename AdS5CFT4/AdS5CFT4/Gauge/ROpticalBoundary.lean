import AdS5CFT4.Gauge.ROpticalFlux
import AdS5CFT4.Gauge.ROpticalPolynomial

/-! # Physical optical boundary data: no source, nonzero canonical current
Normalize the degree-m Gauss solution at the boundary. The EF potential
has A/x²→2 and its canonical current tends to 4H²/(g₅²L³), calculated
from the raised Maxwell two-form. Thus none of these modes is pure gauge. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics
open Complex Filter Set Polynomial
open scoped Topology Polynomial

private theorem ec (l:ℂ):ContinuousAt (efactor l) 0:=(exp_der l (by norm_num:0≤(0:ℝ))).continuousAt
private theorem e0 (l:ℂ):efactor l 0=1:=by simp [efactor,RCurrent.dcB]
private theorem pc0 (P:ℂ[X]):ContinuousAt (fun x:ℝ=>P.eval (zc x)) 0:=by
  let f:ℝ→ℂ:=fun t=>zc t
  let g:ℂ→ℂ:=fun v=>P.eval v
  have g0:ContinuousAt g (f 0):=(P.hasDerivAt (f 0)).continuousAt
  have f0:ContinuousAt f 0:=(z_der 0).1.continuousAt
  exact g0.comp f0
private theorem z0:zc (0:ℝ)=0:=by simp [zc]

def uvRatio (P:ℂ[X]) (l:ℂ) (x:ℝ):=efactor l x*(2/(1+(x:ℂ)^2))*P.eval (zc x)
def uvFlow (P:ℂ[X]) (l:ℂ) (x:ℝ):=efactor l x*((1-(x:ℂ)^4)*
  (v l x*(2*(x:ℂ)/(1+(x:ℂ)^2))*P.eval (zc x)+4/(1+(x:ℂ)^2)^2*(P.eval (zc x)+zc x*P.derivative.eval (zc x)))
  -l*(2*(x:ℂ)/(1+(x:ℂ)^2))*P.eval (zc x))
theorem ratio_point (P:ℂ[X]) (l:ℂ) {x:ℝ} (n:x≠0):mode P l x/(x:ℂ)^2=uvRatio P l x:=by
  unfold mode j0 uvRatio;let c:=P.eval (zc x);change efactor l x*(zc x*c)/(x:ℂ)^2=_*c
  unfold zc;field_simp [ofReal_ne_zero.mpr n] <;> ring
theorem flow_point (P:ℂ[X]) (l:ℂ) {x:ℝ} (n:x≠0):
    compactFlux l x (mode P l x) (first P l x)=uvFlow P l x:=by
  let A:=P.eval (zc x);let B:=P.derivative.eval (zc x)
  unfold mode first j1 j0 compactFlux uvFlow
  change ((1-(x:ℂ)^4)*(efactor l x*(v l x*(zc x*A)+zd x*(A+zc x*B)))-l*(efactor l x*(zc x*A)))/(x:ℂ)=efactor l x*((1-(x:ℂ)^4)*(v l x*(2*(x:ℂ)/(1+(x:ℂ)^2))*A+4/(1+(x:ℂ)^2)^2*(A+zc x*B))-l*(2*(x:ℂ)/(1+(x:ℂ)^2))*A)
  unfold zd zc;have p:1+(x:ℂ)^2≠0:=by exact_mod_cast (show 1+x^2≠0 by positivity)
  field_simp [p,ofReal_ne_zero.mpr n]

private theorem ratio_helper {E P:ℝ→ℂ} (e:ContinuousAt E 0) (p:ContinuousAt P 0):
    ContinuousAt (fun t:ℝ=>E t*(2/(1+(t:ℂ)^2))*P t) 0 := by fun_prop (disch:=norm_num)
private theorem flow_helper {E V P Q Z:ℝ→ℂ} (l:ℂ) (e:ContinuousAt E 0) (v:ContinuousAt V 0)
    (p:ContinuousAt P 0) (q:ContinuousAt Q 0) (z:ContinuousAt Z 0):
    ContinuousAt (fun x:ℝ=>E x*((1-(x:ℂ)^4)*
      (V x*(2*(x:ℂ)/(1+(x:ℂ)^2))*P x+4/(1+(x:ℂ)^2)^2*(P x+Z x*Q x))
      -l*(2*(x:ℂ)/(1+(x:ℂ)^2))*P x)) 0 := by fun_prop (disch:=norm_num)
private theorem ratio_c0 (P:ℂ[X]) (l:ℂ):ContinuousAt (uvRatio P l) 0:=
  ratio_helper (E:=efactor l) (P:=fun t:ℝ=>P.eval (zc t)) (ec l) (pc0 P)
private theorem flow_c0 (P:ℂ[X]) (l:ℂ):ContinuousAt (uvFlow P l) 0:=
  flow_helper (E:=efactor l) (V:=fun t:ℝ=>v l t) (P:=fun t:ℝ=>P.eval (zc t))
    (Q:=fun t:ℝ=>P.derivative.eval (zc t)) (Z:=fun t:ℝ=>zc t) l (ec l)
    (v_der l (by norm_num:0≤(0:ℝ))).continuousAt (pc0 P) (pc0 P.derivative) (z_der 0).1.continuousAt
theorem normalizable_flux {P:ℂ[X]} (P0:P.eval 0=1) (l:ℂ):
    Tendsto (fun x:ℝ=>mode P l x/(x:ℂ)^2) (𝓝[≠] 0) (𝓝 2) ∧
    Tendsto (uvFlow P l) (𝓝 0) (𝓝 4):=by
  have r:uvRatio P l 0=2:=by simp [uvRatio,e0,z0,P0,zc]
  have f:uvFlow P l 0=4:=by simp [uvFlow,e0,z0,P0,zc]
  refine ⟨?_,?_⟩
  · have t:=(ratio_c0 P l).continuousWithinAt (s:={(0:ℝ)}ᶜ) |>.tendsto
    rw [r] at t;apply t.congr';filter_upwards [self_mem_nhdsWithin] with x h;exact (ratio_point P l h).symm
  · simpa only [f] using (flow_c0 P l).tendsto
theorem boundary_current {L H g2:ℝ} (hL:0<L) (hH:0<H) (hg:0<g2) {P:ℂ[X]} (P0:P.eval 0=1) (l:ℂ):
    Tendsto (spatialA H (mode P l)) atTop (𝓝 0) ∧
    Tendsto (opticalJ L H g2 l (mode P l)) atTop (𝓝 (4*scaleJ L H g2)) := by
  have t:Tendsto (fun r:ℝ=>H/r) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have ax:mode P l 0=0:=by simp [mode,j0,zc]
  have d:=(mode_jet P l (by norm_num:0≤(0:ℝ))).1.continuousAt.tendsto
  rw [ax] at d
  refine ⟨d.comp t,?_⟩
  have f:=((normalizable_flux P0 l).2.comp t).const_mul (scaleJ L H g2)
  rw [mul_comm (scaleJ L H g2) 4] at f;apply f.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r h
  have hr:=div_pos hH h
  have q:=canonical_values hL hH hg h (l:=l) (mode_jet P l hr.le).1
  rw [q.1,flow_point P l hr.ne'];rfl
#print axioms boundary_current
end AdS5CFT4.Gauge.ROptics
