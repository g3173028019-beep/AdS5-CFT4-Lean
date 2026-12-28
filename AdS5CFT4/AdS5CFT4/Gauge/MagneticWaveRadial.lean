import AdS5CFT4.Gauge.MagneticWaveMode
import AdS5CFT4.Gauge.MagneticWaveFrames
/-! # Magnetic EF solution obeys the original mixed Einstein momentum
With P=K_h+∫ₓ¹ Kfₓ the exact original constitutive relation is
x n K fₓ=s(K f−P); hence its physical canonical momentum is sP.
P' is taken using FTC on the actual interval, not a defining ODE. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.Compact
open MagneticHot ShearVolterra MeasureTheory Set Real
open scoped Topology Interval
def mom (C:Coeff) (s:ℂ) (x:ℝ):ℂ:=C.M (1:unitInterval)+∫t in x..1,weightAt ((cx C.M)*(solution C s)) t
theorem mom_hor (C:Coeff) (s:ℂ):mom C s 1=C.M (1:unitInterval):=by simp [mom]
theorem momD (C:Coeff) (s:ℂ) {x:ℝ} (hx:0<x) (xl:x≤1):
    HasDerivAt (mom C s) (-weightAt ((cx C.M)*(solution C s)) x) x:=by
  let X:ShearVolterra.Space:=(cx C.M)*(solution C s)
  have measurable:Measurable (weightAt X):=(valCont X).measurable.div (Complex.continuous_ofReal.measurable.pow_const 3)
  exact (intervalIntegral.integral_hasDerivAt_left (weightInt X hx xl) measurable.stronglyMeasurable.stronglyMeasurableAtFilter (weightCont X hx)).const_add _
private theorem veq {m:Warp} {B:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) {x:ℝ} (hx:0<x) (xl:x<1):let C:=coeff bg H u c
    let t:Seg:=⟨x,hx.le,xl.le⟩
    C.L t=la m x ∧ C.M t=ma c m x ∧ C.S t=src c m x ∧ C.M (1:unitInterval)=k c m 0:=by
  exact ⟨at_internal (lapse_edge bg H u) _ hx xl,at_internal (mass_edge bg H u c) _ hx xl,at_internal (source_edge bg H u c) _ hx xl,(at_edge (mass_edge bg H u c)).2⟩
theorem weighted_eq {m:Warp} {B:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) {x:ℝ} (hx:0<x) (xl:x<1) (s:ℂ):
    let C:=coeff bg H u c
    weightAt (cx C.M*solution C s) x=(k c m (rho x):ℂ)*wf C s x:=by
  let C:=coeff bg H u c;let t:Seg:=⟨x,hx.le,xl.le⟩
  have T:clip x=t:=projIcc_of_mem zero_le_one t.property
  change ((C.M (clip x):ℂ)*solution C s (clip x))/(x:ℂ)^3=(k c m (rho x):ℂ)*solution C s (clip x)
  rw [T,(veq bg H u c hx xl).2.1,ma,Complex.ofReal_mul,Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr hx.ne']
private lemma momentum_alg {d x l m k n S h X U V Y s:ℂ} (d0:d≠0) (K:k≠0) (M:m≠0)
    (l0:l≠0) (lc:d*l=x*n) (mc:m=x^3*k) (sc:d*S=1-h/k) (fix:s*(l⁻¹*(S-Y))=X)
    (ker:d*Y=U+m⁻¹*x^3*V):x*n*k*X=s*(k*(1-U)-(h+V)):=by
  have hX:l*X=s*(S-Y):=by rw [←fix];field_simp [l0]
  have hM:k*(m⁻¹*x^3)=1:=by field_simp [M];linear_combination -mc
  calc
    _=k*(d*(l*X)):=by rw [←lc];ring
    _=s*(k*(d*S)-k*(d*Y)):=by rw [hX];ring
    _=_:=by rw [sc,ker];field_simp [K] at *;linear_combination -s*V*hM
theorem constitutive {m:Warp} {B:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) {x:ℝ} (hx:0<x) (xl:x<1) {s:ℂ}
    (small:Near (coeff bg H u c) s):let C:=coeff bg H u c
    (x:ℂ)*m.n (rho x)*k c m (rho x)*wf C s x=s*((k c m (rho x):ℂ)*mode C s x-mom C s x):=by
  let C:=coeff bg H u c;let t:Seg:=⟨x,hx.le,xl.le⟩
  obtain ⟨lv,mv,sv,hv⟩:=veq bg H u c hx xl
  have r:=rho_pos hx xl;obtain ⟨_,z,w⟩:=bg.positive _ r
  have T:clip x=t:=projIcc_of_mem zero_le_one t.property
  have f:=congrArg (fun X:ShearVolterra.Space=>X t) (fixed small)
  change s*((C.L t:ℂ)⁻¹*((C.S t:ℂ)-kernel (cx C.M) (cinv C.M C.mp) (solution C s) t))=solution C s t at f
  have g:=kernel_frame (cx C.M) (cinv C.M C.mp) (solution C s) t hx
  change ((1-x:ℝ):ℂ)*kernel (cx C.M) (cinv C.M C.mp) (solution C s) t=(∫v in x..1,wf C s v)+(C.M t:ℂ)⁻¹*(x:ℂ)^3*∫v in x..1,weightAt (cx C.M*solution C s) v at g
  change _*_*_*solution C s (clip x)=s*(_*(1-∫v in x..1,wf C s v)-((C.M (1:unitInterval):ℂ)+_))
  rw [T,hv]
  apply momentum_alg (d:=((1-x:ℝ):ℂ)) (l:=C.L t) (m:=C.M t) (S:=C.S t)
    (Complex.ofReal_ne_zero.mpr (sub_pos.mpr xl).ne') (Complex.ofReal_ne_zero.mpr (kpos c z w).ne')
    (Complex.ofReal_ne_zero.mpr (C.mp t).ne') (Complex.ofReal_ne_zero.mpr (C.lp t).ne') ?_ ?_ ?_ f g
  · rw [lv,la];push_cast;field_simp [sub_ne_zero.mpr (Ne.symm (Complex.ofReal_ne_one.mpr xl.ne))]
  · rw [mv,ma];push_cast;rfl
  · rw [sv,src];push_cast;field_simp [sub_ne_zero.mpr (Ne.symm (Complex.ofReal_ne_one.mpr xl.ne))]
#print axioms constitutive
end AdS5CFT4.Gauge.MagneticShear.Compact
