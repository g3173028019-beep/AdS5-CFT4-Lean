import AdS5CFT4.Moduli.D3ExtremalThroat
import AdS5CFT4.Gauge.RNVectorMaxwell

/-! # Near-extremal double scaling of the original RN5 vector equation
Fix the signed electric charge. With H the extremal horizon, take
r=H+εy, r₊=H+εb and s=εs_IR. The exact finite-ε RN lapse and its
derivative give the finite-temperature AdS₂ radial operator, not
the zero-temperature metric extrapolated by hydrodynamics. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVector.IR
open AdS5CFT4.Moduli Black Charge Filter Set Complex
open scoped Topology
def radius2 (L:ℝ):=L^2/12
def bend (L H r:ℝ):=(r+H)^2*(r^2+2*H^2)/(L^2*r^4)
def bend1 (L H r:ℝ):=(r+H)*(r^4+H^2*r^2+4*H^4)/(L^2*r^5)
def coord (H ε y:ℝ):=H+ε*y
def F (L H a b ε y:ℝ):=blackF L (horizonM L (coord H ε b) a) a (coord H ε y)
def F1 (L H a b ε y:ℝ):=jetF L (horizonM L (coord H ε b) a) a (coord H ε y)

theorem mass_split {L H r:ℝ} (hL:0<L) (hH:0<H) (pr:0<r) {a:ℝ} (ha:a^2*L^2=6*H^6):
    horizonM L r a-horizonM L H a=(r-H)^2*r^2*bend L H r:=by
  have z:a^2=6*H^6/L^2:=(eq_div_iff (pow_ne_zero _ hL.ne')).mpr ha
  unfold horizonM bend;rw [z];field_simp [pr.ne',hL.ne',hH.ne'];ring
theorem scaled_coefficients {L H a:ℝ} (hL:0<L) (hH:0<H) (ha:a^2*L^2=6*H^6) {ε:ℝ}
    (ep:0<ε) (b y:ℝ) (pb:0<coord H ε b) (py:0<coord H ε y):
    let r:=coord H ε y
    let q:=coord H ε b
    F L H a b ε y/ε^2=y^2*bend L H r-b^2*q^2*bend L H q/r^2 ∧
    F1 L H a b ε y/ε=2*y*bend1 L H r+2*ε*b^2*q^2*bend L H q/r^3:=by
  intro r q
  have mass:=mass_split hL hH pb ha
  have mr:horizonM L q a=horizonM L H a+(q-H)^2*q^2*bend L H q:=by linarith
  have er:=extremal_factor hL hH ha py
  have v:r-H=ε*y:=by unfold r coord;ring
  have w:q-H=ε*b:=by unfold q coord;ring
  have e:jetF L (horizonM L H a) a r=2*(r-H)*bend1 L H r:=by
    have z:a^2=6*H^6/L^2:=(eq_div_iff (pow_ne_zero _ hL.ne')).mpr ha
    unfold jetF horizonM bend1;rw [z];field_simp [hL.ne',hH.ne',py.ne'] <;>ring
  have eb:blackF L (horizonM L H a) a r=(r-H)^2*bend L H r:=by rw [er];unfold bend;ring
  constructor
  · change blackF L (horizonM L q a) a r/ε^2=_
    rw [mr,show blackF L (horizonM L H a+(q-H)^2*q^2*bend L H q) a r=
      blackF L (horizonM L H a) a r-(q-H)^2*q^2*bend L H q/r^2 by unfold blackF;ring,eb,v,w]
    field_simp [ep.ne',py.ne'] <;>ring
  · change jetF L (horizonM L q a) a r/ε=_
    rw [mr,show jetF L (horizonM L H a+(q-H)^2*q^2*bend L H q) a r=
      jetF L (horizonM L H a) a r+2*(q-H)^2*q^2*bend L H q/r^3 by unfold jetF;ring,e,v,w]
    field_simp [ep.ne',py.ne'] <;>ring
theorem chart_limit (H y:ℝ):Tendsto (fun ε:ℝ=>coord H ε y) (𝓝[>] 0) (𝓝 H):=by
  have c:Continuous (fun ε:ℝ=>coord H ε y):=by unfold coord;fun_prop
  have d:=c.continuousAt (x:=0)|>.tendsto;simpa [coord] using d.mono_left nhdsWithin_le_nhds
theorem coeff_limit {L H a:ℝ} (hL:0<L) (hH:0<H) (ha:a^2*L^2=6*H^6) (b y:ℝ):
    Tendsto (fun ε=>F L H a b ε y/ε^2) (𝓝[>] 0) (𝓝 ((y^2-b^2)/radius2 L)) ∧
    Tendsto (fun ε=>F1 L H a b ε y/ε) (𝓝[>] 0) (𝓝 (2*y/radius2 L)):=by
  have br:ContinuousAt (bend L H) H:=by unfold bend;fun_prop (disch:=positivity)
  have dr:ContinuousAt (bend1 L H) H:=by unfold bend1;fun_prop (disch:=positivity)
  have b0:bend L H H=1/radius2 L:=by unfold bend radius2;field_simp [hL.ne',hH.ne'] <;>ring
  have b1:bend1 L H H=1/radius2 L:=by unfold bend1 radius2;field_simp [hL.ne',hH.ne'] <;>ring
  have r:=chart_limit H y;have q:=chart_limit H b
  have rr:=br.tendsto.comp r;have qq:=br.tendsto.comp q;have dd:=dr.tendsto.comp r
  rw [b0] at rr qq;rw [b1] at dd
  have eps:Tendsto (fun ε:ℝ=>ε) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have M:=((q.pow 2).const_mul (b^2)).mul qq
  have e:=(rr.const_mul (y^2)).sub (M.div (r.pow 2) (pow_ne_zero _ hH.ne'))
  have d:=(dd.const_mul (2*y)).add (((eps.const_mul 2).mul M).div (r.pow 3) (pow_ne_zero _ hH.ne'))
  have v1:y^2*(1/radius2 L)-b^2*H^2*(1/radius2 L)/H^2=(y^2-b^2)/radius2 L:=by field_simp [hH.ne'] <;>ring
  have v2:2*y*(1/radius2 L)+(2*0)*(b^2*H^2*(1/radius2 L))/H^3=2*y/radius2 L:=by ring
  rw [v1] at e;rw [v2] at d
  constructor
  · apply e.congr'
    filter_upwards [self_mem_nhdsWithin,q.eventually (Ioi_mem_nhds hH),r.eventually (Ioi_mem_nhds hH)] with ε hε hq hr
    exact (scaled_coefficients hL hH ha hε b y hq hr).1.symm
  · apply d.congr'
    filter_upwards [self_mem_nhdsWithin,q.eventually (Ioi_mem_nhds hH),r.eventually (Ioi_mem_nhds hH)] with ε hε hq hr
    rw [(scaled_coefficients hL hH ha hε b y hq hr).2];dsimp;ring
#print axioms coeff_limit
end AdS5CFT4.Gauge.RNVector.IR
