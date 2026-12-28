import AdS5CFT4.Gauge.SO5UpliftAdSGraph
import AdS5CFT4.Gauge.SO5UpliftMetric
import AdS5CFT4.Gauge.SO5UpliftRicciValue
/-! Nonround SO(5) exact 10d Einstein block equality. The metric is
the pullback in SO5UpliftProfile and Metric; signed graph and round
sphere graph give the genuine intrinsic second jets. The formula
includes every external, radial, S4, and off-block component at the
normal points, at arbitrary physical angle θ. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO5Uplift
open Ix Real Set AdS5CFT4.Moduli.Localized
theorem actual_all_Ricci_parts {a t:ℝ}(ha:0<a)(ht:t∈Ioo 0 π)(i j:Ix):
    fullRicci (LA a) (LB a) (LC a) (-3*a^2/2) t i j=
    radialComponents (LA a t) (LB a t) (LC a t) (AP a t) (BP a t) (CP a t)
       (APP a t) (CPP a t) i j+intrinsicComponents (-3*a^2/2) i j:=by
  rw [fullRicci_split,actual_base_Ricci,radial_components ht
    (fun r _=>LA_jet ha r) (fun r _=>LB_jet ha r)
    (fun _ h=>LC_jet ha h) (AP_jet ha t) (AP_jet ha t) (CP_jet ha ht)]

def rrSource(a t:ℝ)(i j:Ix):ℝ:=
  (match i with | x _=> -1 | _=>1)*(fluxAmp a t)^2/4*
    g (LA a t) (LB a t) (LC a t) i j
theorem exact_radial_factor {a t:ℝ}(ha:0<a)(ht:t∈Ioo 0 π):
    rrTerm (AP a t) (BP a t) (CP a t) (APP a t) (CPP a t)=
      (fluxAmp a t)^2/4*E (LB a t):=by
  have h:=exact_scaled_rad ha ht
  have J:=stress_scaled ha t
  change _=Q a t at h
  change sqrt (Delta a t)*(fluxAmp a t)^2/4 = Q a t at J
  rw [←J] at h
  rw [radial_scale ha]
  field_simp [ha.ne']
  linarith
theorem exact_external_factor {a t:ℝ}(ha:0<a)(ht:t∈Ioo 0 π):
    E (LA a t)/E (LB a t)*xxTerm (AP a t) (BP a t) (CP a t) (APP a t)+
       4*(-3*a^2/2)= -(fluxAmp a t)^2/4*E (LA a t):=by
  rw [external_scale ha,radial_scale ha]
  have d:=sqrt_pos.2 (Delta_pos ha t)
  have R:sqrt (Delta a t)/(sqrt (Delta a t)/(3*a^2))=3*a^2:=by
    field_simp [ha.ne',d.ne']
  rw [R]
  have h:=exact_scaled_ext ha ht
  have J:=stress_scaled ha t
  change _= -Q a t at h
  change sqrt (Delta a t)*(fluxAmp a t)^2/4 = Q a t at J
  rw [←J] at h
  linarith
theorem exact_sphere_factor {a t:ℝ}(ha:0<a)(ht:t∈Ioo 0 π):
    E (LC a t)/E (LB a t)*ssTerm (AP a t) (BP a t) (CP a t) (CPP a t)+3=
      (fluxAmp a t)^2/4*E (LC a t):=by
  have e:=exact_scaled_sphere ha ht
  have J:=stress_scaled ha t
  change _=Q a t at e
  change sqrt (Delta a t)*(fluxAmp a t)^2/4 = Q a t at J
  rw [←J] at e
  rw [sphere_scale ha ht,radial_scale ha]
  have d:=sqrt_pos.2 (Delta_pos ha t)
  have D:sqrt (Delta a t)^2=Delta a t:=sq_sqrt (Delta_pos ha t).le
  have sn:sin t≠0:=(sine_pos ht).ne'
  have hd:Delta a t≠0:=(Delta_pos ha t).ne'
  have R:sin t^2/(a*sqrt (Delta a t))/(sqrt (Delta a t)/(3*a^2))=3*a*sin t^2/Delta a t:=by
    field_simp [ha.ne',d.ne',hd];rw [D]
  rw [R]
  calc
    _= (3*a*Delta a t/sin t^2+3*a^2*ssTerm (AP a t) (BP a t) (CP a t) (CPP a t))*
       (sin t^2/(a*Delta a t)):=by field_simp [ha.ne',sn,hd];ring
    _= (sqrt (Delta a t)*(fluxAmp a t)^2/4)*(sin t^2/(a*Delta a t)):=by rw [e]
    _= _:=by rw [←D,sqrt_sq d.le];field_simp [ha.ne',d.ne'] <;> ring

theorem exact_10d_Einstein {a t:ℝ}(ha:0<a)(ht:t∈Ioo 0 π)(i j:Ix):
    fullRicci (LA a) (LB a) (LC a) (-3*a^2/2) t i j=rrSource a t i j:=by
  rw [actual_all_Ricci_parts ha ht]
  have r:=exact_radial_factor ha ht
  have x:=exact_external_factor ha ht
  have s:=exact_sphere_factor ha ht
  cases i<;>cases j<;>simp [radialComponents,intrinsicComponents,rrSource,g,r]
  · rename_i i j
    linear_combination (eta i*δ i j)*x
  · rename_i i j
    linear_combination (δ i j)*s
#print axioms actual_all_Ricci_parts
#print axioms exact_10d_Einstein
end AdS5CFT4.Gauge.SO5Uplift
