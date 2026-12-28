import AdS5CFT4.Moduli.STUHorizon
import AdS5CFT4.Gauge.MagneticWaveMode
/-! Actual compactification of the homogeneous spin-two STU response,
with arbitrary three nonnegative charges Q_i and strictly positive
nonextremal-temperature condition 2+Σκ_i−κ₁κ₂κ₃>0.
The old magnetic/neutral Banach Fredholm operator is reused as a
mathematical lemma, but both compact mass and lapse and seed below
come independently from the actual charged metric. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUTensor
open Real Set Filter AdS5CFT4.Moduli.STU ShearVolterra
open scoped Topology

def a(Q:Charge)(h:ℝ)(i:Fin 3):ℝ:=Q i/h^2
def s1(Q:Charge)(h:ℝ):ℝ:=a Q h 0+a Q h 1+a Q h 2
def s2(Q:Charge)(h:ℝ):ℝ:=a Q h 0*a Q h 1+a Q h 0*a Q h 2+a Q h 1*a Q h 2
def s3(Q:Charge)(h:ℝ):ℝ:=a Q h 0*a Q h 1*a Q h 2
def g(Q:Charge)(h y:ℝ):ℝ:=(1+a Q h 0*y^2)*(1+a Q h 1*y^2)*(1+a Q h 2*y^2)
def b(Q:Charge)(h y:ℝ):ℝ:=1+(1+s1 Q h)*y^2-s3 Q h*y^4
def seedPoly(Q:Charge)(h y:ℝ):ℝ:=1+(1+s1 Q h)*y^2+(1+s1 Q h+s2 Q h)*y^4

theorem g_expanded(Q:Charge)(h y:ℝ):g Q h y=1+s1 Q h*y^2+s2 Q h*y^4+s3 Q h*y^6:=by unfold g s1 s2 s3;ring
theorem g_pos {Q:Charge}(qp:∀i,0≤Q i)(h y:ℝ):0<g Q h y:=by
  unfold g a
  positivity [qp 0,qp 1,qp 2]
theorem b_pos {Q:Charge}(qp:∀i,0≤Q i)(h:ℝ)(pos:0<2+s1 Q h-s3 Q h){y:ℝ}(hy:0≤y)(yt:y≤1):0<b Q h y:=by
  have S:0≤s3 Q h:=by unfold s3 a;positivity [qp 0,qp 1,qp 2]
  have Y: y^4≤y^2:=by nlinarith [mul_nonneg (sq_nonneg y) (show 0≤1-y^2 by nlinarith)]
  have v:s3 Q h*y^4≤s3 Q h*y^2:=mul_le_mul_of_nonneg_left Y S
  have M:0≤y^2:=sq_nonneg _
  have N:y^2≤1:=by nlinarith
  unfold b
  by_cases E:0≤1+s1 Q h-s3 Q h
  · nlinarith only [v,mul_nonneg E M]
  · have T: (1+s1 Q h-s3 Q h)*1≤(1+s1 Q h-s3 Q h)*y^2:=
      mul_le_mul_of_nonpos_left N (le_of_not_ge E)
    nlinarith only [v,T,pos]

theorem compact_lapse_factored(Q:Charge)(h y:ℝ):
    g Q h y-g Q h 1*y^4=(1-y)*(1+y)*b Q h y:=by
  rw [g_expanded,g_expanded]
  unfold b;ring
theorem compact_seed_factored(Q:Charge)(h y:ℝ):
    g Q h y-g Q h 1*y^6=(1-y)*(1+y)*seedPoly Q h y:=by
  rw [g_expanded,g_expanded]
  unfold seedPoly;ring

def area(Q:Charge)(L r:ℝ):ℝ:=rootP Q r^3/L^3
def Pflux(Q:Charge)(L h r:ℝ):ℝ:=fEF Q (horizonM Q h) L r/cEF Q r*area Q L r
def massC(Q:Charge)(L h y:ℝ):ℝ:=h^3/L^3*sqrt (g Q h y)
def lapseC(Q:Charge)(L h y:ℝ):ℝ:=h/L^2*(1+y)*b Q h y/sqrt (g Q h y)
def sourceC(Q:Charge)(h y:ℝ):ℝ:=(1+y)*seedPoly Q h y/
    (sqrt (g Q h y)*(sqrt (g Q h y)+y^3*sqrt (g Q h 1)))

theorem actual_mass_compact {Q:Charge}{L h y:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(yp:0<y):
    massC Q L h y=y^3*area Q L (h/y):=by
  have r:0<h/y:=by positivity
  have P:P Q (h/y)=(h/y)^6*g Q h y:=by
    unfold P B g a;field_simp [hp.ne',yp.ne'] <;>ring
  unfold massC area
  rw [root_three r qp]
  have E:entropy0 Q (h/y)=(h/y)^3*sqrt (g Q h y):=by
    unfold entropy0;rw [P,sqrt_mul (by positivity :0≤(h/y)^6)]
    rw [show (h/y)^6=((h/y)^3)^2 by ring,sqrt_sq (by positivity)]
  rw [E];field_simp [yp.ne',lp.ne'] <;>ring

theorem actual_flux_factor {Q:Charge}{L h r:ℝ}(lp:0<L)(rp:0<r):
    Pflux Q L h r=D Q (horizonM Q h) r/(L^5*r):=by
  unfold Pflux fEF cEF area;field_simp [lp.ne',rp.ne',(root_pos Q r).ne'] <;>ring

theorem actual_lapse_compact {Q:Charge}{L h y:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(yp:0<y):
    (1-y)*lapseC Q L h y=
      y^2/h*fEF Q (horizonM Q h) L (h/y)/cEF Q (h/y):=by
  have r:0<h/y:=by positivity
  have P0:P Q (h/y)=(h/y)^6*g Q h y:=by unfold P B g a;field_simp [hp.ne',yp.ne'] <;>ring
  have P1:P Q h=h^6*g Q h 1:=by unfold P B g a;field_simp [hp.ne'] <;>ring
  have R:rootP Q (h/y)^3=(h/y)^3*sqrt (g Q h y):=by
    rw [root_three r qp];unfold entropy0
    rw [P0,sqrt_mul (by positivity:0≤(h/y)^6),show (h/y)^6=((h/y)^3)^2 by ring,sqrt_sq (by positivity)]
  have D0:D Q (horizonM Q h) (h/y)=(h/y)^6*(g Q h y-g Q h 1*y^4):=by
    unfold D horizonM;rw [P0,P1];field_simp [yp.ne',hp.ne'] <;>ring
  have G:0<sqrt (g Q h y):=sqrt_pos.mpr (g_pos qp h y)
  have E:fEF Q (horizonM Q h) L (h/y)/cEF Q (h/y)=D Q (horizonM Q h) (h/y)/(L^2*(h/y)*rootP Q (h/y)^3):=by
    unfold fEF cEF;field_simp [lp.ne',hp.ne',yp.ne',(root_pos Q (h/y)).ne'] <;>ring
  rw [show y^2/h*fEF Q (horizonM Q h) L (h/y)/cEF Q (h/y)=y^2/h*(fEF Q (horizonM Q h) L (h/y)/cEF Q (h/y)) by ring,E,D0,R,compact_lapse_factored]
  unfold lapseC
  field_simp [hp.ne',lp.ne',yp.ne',G.ne'] <;>ring

theorem measured_source {Q:Charge}{h L y:ℝ}(hp:0<h)(lp:0<L)(qp:∀i,0≤Q i)(yp:0<y):
    (1-y)*sourceC Q h y=1-area Q L h/area Q L (h/y):=by
  have G:0<sqrt (g Q h y):=sqrt_pos.mpr (g_pos qp h y)
  have S:0<sqrt (g Q h y)+y^3*sqrt (g Q h 1):=by positivity [sqrt_nonneg (g Q h 1)]
  have M:=actual_mass_compact lp hp qp yp
  have H':massC Q L h 1=area Q L h:=by simpa using actual_mass_compact (Q:=Q) lp hp qp (y:=(1:ℝ)) zero_lt_one
  have R:area Q L (h/y)≠0:=by unfold area;positivity [root_pos Q (h/y)]
  have E:area Q L h/area Q L (h/y)=y^3*sqrt (g Q h 1)/sqrt (g Q h y):=by
    have V:area Q L (h/y)=massC Q L h y/y^3:=by field_simp [yp.ne'];linear_combination -M
    rw [←H',V]
    unfold massC;field_simp [hp.ne',lp.ne',yp.ne',G.ne'] <;>ring
  rw [E]
  unfold sourceC
  rw [show (1-y)*((1+y)*seedPoly Q h y/(sqrt (g Q h y)*(sqrt (g Q h y)+y^3*sqrt (g Q h 1))))=
      ((1-y)*(1+y)*seedPoly Q h y)/(sqrt (g Q h y)*(sqrt (g Q h y)+y^3*sqrt (g Q h 1))) by ring,←compact_seed_factored]
  have N:g Q h y-g Q h 1*y^6=(sqrt (g Q h y))^2-(sqrt (g Q h 1))^2*y^6:=by rw [sq_sqrt (g_pos qp h y).le,sq_sqrt (g_pos qp h 1).le]
  rw [N]
  field_simp [G.ne',S.ne'] <;>ring

/-- Genuine compact coefficients for the already verified bounded
complex fixed point. No source or wave amplitude fitted. -/
def coeff(Q:Charge)(L h:ℝ)(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)
    (th:0<2+s1 Q h-s3 Q h):MagneticShear.Compact.Coeff where
  L:=⟨fun y=>lapseC Q L h y,by
    unfold lapseC
    have G:Continuous (fun y:Seg=>sqrt (g Q h y)):=by unfold g a;fun_prop
    have B:Continuous (fun y:Seg=>h/L^2*(1+(y:ℝ))*b Q h y):=by unfold b s1 s3 a;fun_prop
    exact B.div G (fun y=>(sqrt_pos.mpr (g_pos qp h y)).ne')⟩
  M:=⟨fun y=>massC Q L h y,by unfold massC g a;fun_prop⟩
  S:=⟨fun y=>sourceC Q h y,by
    unfold sourceC
    have G:ContinuousOn (fun y:ℝ=>sqrt (g Q h y)*(sqrt (g Q h y)+y^3*sqrt (g Q h 1))) (Icc 0 1):=by unfold g;fun_prop
    have N:∀y∈Icc (0:ℝ) 1,sqrt (g Q h y)*(sqrt (g Q h y)+y^3*sqrt (g Q h 1))≠0:=by
      intro y hy;exact (mul_pos (sqrt_pos.mpr (g_pos qp h y)) (by positivity [hy.1,sqrt_pos.mpr (g_pos qp h y),sqrt_nonneg (g Q h 1)])).ne'
    have P:ContinuousOn (fun y:ℝ=>(1+y)*seedPoly Q h y) (Icc 0 1):=by unfold seedPoly;fun_prop
    exact (continuousOn_iff_continuous_restrict.mp (P.div G N))⟩
  lp:=fun y=>by
    change 0<lapseC Q L h (y:ℝ)
    unfold lapseC;positivity [g_pos qp h (y:ℝ),b_pos qp h th y.property.1 y.property.2,y.property.1]
  mp:=fun y=>by
    change 0<massC Q L h (y:ℝ)
    unfold massC;positivity [g_pos qp h (y:ℝ)]

#print axioms actual_flux_factor
#print axioms actual_lapse_compact
#print axioms measured_source
#print axioms coeff
end AdS5CFT4.Gauge.STUTensor
