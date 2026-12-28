import AdS5CFT4.Gauge.IIBShearGeometry
import AdS5CFT4.Gauge.IIBShearWald
/-! # Glue the actual metric family to the ten-dimensional action jet
The internal sphere and mixed product curvatures stay fixed. With
volume determinant unchanged the scalar-R and W coefficients below are
the original action-density coefficients, not a proposed master field. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open Polynomial AdS5CFT4.Localization BlackStringCartan BlackStringWeyl BlackStringProduct BlackR4Contraction AdS5CFT4.Moduli.Black
def metricR (L H r ε v d:ℝ):Weight Ten ℝ
 | .inl i,.inl j=>sectionK (qShift L H r ε v) (dShift L H r ε v d) i j
 | i,j=>sectionalR L H r i j
def dR (L H r v d:ℝ):Weight Ten ℝ:=R1 code10 (P (lapse L H r) (lapseD L H r) r v d) (Q (lapseD L H r) v) (T (lapse L H r) r v)
def ddR (L H r v:ℝ):Weight Ten ℝ:=R2 code10 (U (lapse L H r) v)
theorem metric_curve {L H r:ℝ} (hL:0<L) (hH:0≤H) (hr:H<r) (ε v d:ℝ):
    metricR L H r ε v d=sectionalR L H r+ε • dR L H r v d+ε^2 • ddR L H r v:=by
  have Z:∀h (i:Ten) (k:Fin 5),raw code10 h i (.inr k)=0 ∧ raw code10 h (.inr k) i=0:=by decide
  have G:∀h i j,raw code10 h (.inl i) (.inl j)=raw code5 h i j:=by decide
  funext i j;cases i <;>cases j
  case inl.inl i j =>
    rw [metricR,sectional_jet hL hH hr]
    simp [sectionalR,shearJet,dR,ddR,R1,R2,realW,G];ring
  all_goals simp [metricR,dR,ddR,R1,R2,realW,(Z _ _ _).1,(Z _ _ _).2]
def metricPolynomial (L H r v d:ℝ):Polynomial ℝ:=
  response (X L H r • realW extweight) (weyl 10 (dR L H r v d)) (weyl 10 (ddR L H r v))
theorem true_quartic {L H r:ℝ} (hL:0<L) (hH:0≤H) (hr:H<r) (ε v d:ℝ):
    twiceW (diagonal (weyl 10 (metricR L H r ε v d)))/2=(metricPolynomial L H r v d).eval ε:=by
  rw [metric_curve hL hH hr,weyl_add,weyl_add,weyl_scale,weyl_scale,geometric_base hL hH hr,metricPolynomial,original,offshell]
  · ring
  · intro i
    have zA:∀j,extweight j j=0:=by decide
    simp [weyl,realW,zA]
  · intro i j
    have sA:∀k l,extweight k l=extweight l k:=by decide
    have sR:∀h k l,raw code10 h k l=raw code10 h l k:=by decide
    by_cases e:i=j
    · subst j;rfl
    · simp [weyl,dR,ddR,R1,R2,realW,e,Ne.symm e,sR _ i j,sA i j];ring
theorem trace_dir (h):Sc (realW (raw code10 h))=(traceC h:ℝ):=by
  have E (i):Ric (realW (raw code10 h)) i=(ricC h (code10 i):ℝ):=by unfold Ric realW;exact_mod_cast contractions10.1 h i
  unfold Sc;simp_rw [E];exact_mod_cast contractions10.2 h
theorem actual_einstein {L H r:ℝ} (hL:0<L) (hH:0≤H) (hr:H<r) (ε v d:ℝ):
    Sc (metricR L H r ε v d)=Sc (sectionalR L H r)+ε^2*(2*U (lapse L H r) v):=by
  have a (k m:Weight Ten ℝ):Sc (k+m)=Sc k+Sc m:=by simp [Sc,Ric,Finset.sum_add_distrib]
  have b (k:Weight Ten ℝ) (t:ℝ):Sc (t • k)=t*Sc k:=by simp [Sc,Ric,←Finset.mul_sum]
  rw [metric_curve hL hH hr];simp only [dR,ddR,R1,R2,a,b,trace_dir,traceC];push_cast;ring
theorem metric_quadratic (L H r v d:ℝ):let f:=lapse L H r;let ft:=lapseD L H r;let x:=X L H r;let p:=P f ft r v d;let q:=Q ft v;let t:=T f r v;
    (metricPolynomial L H r v d).coeff 2=shear5 x p q t (U f v)+(5/2)*x^2*(p+q+t)^2:=variation10 _ _ _ _ _
#print axioms true_quartic
#print axioms actual_einstein
#print axioms metric_quadratic
end AdS5CFT4.Gauge.IIBShear
