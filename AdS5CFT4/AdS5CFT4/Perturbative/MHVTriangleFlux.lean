import AdS5CFT4.Perturbative.MHVBoxReduction
import AdS5CFT4.Perturbative.MHVTrianglePeriod

/-! # Four independent boundary faces give the usual two infrared scales

All four triangle fluxes from the original massive-box integration by
parts are evaluated; their dependence is only on S/m and T/m separately.
This is essential: an arbitrary shape-dependent finite subtraction could
otherwise manufacture a desired four-point answer. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Box.Triangle
open Real Set MeasureTheory Function LongWave
open scoped Interval
set_option linter.unusedSimpArgs false

abbrev Nice2 (f : ℝ→ℝ→ℝ) :=Continuous (fun z : ℝ×ℝ=>f (clip z.1) (clip z.2))
theorem slabCube (f : ℝ→ℝ→ℝ) : cube (fun r x _=>f r x)=slab 1 f:=by simp [cube,slab]
theorem add_rect (f g : ℝ→ℝ→ℝ) (F : Nice2 f) (G : Nice2 g) : slab 1 (fun r x=>f r x+g r x)=slab 1 f+slab 1 g:=by
  have H:=cube_add (fun r x _=>f r x) (fun r x _=>g r x) (F.comp continuous_fst) (G.comp continuous_fst)
  simpa only [slabCube] using H
theorem mul_rect (a : ℝ) (f : ℝ→ℝ→ℝ) : slab 1 (fun r x=>a*f r x)=a*slab 1 f:=by simp [slab,intervalIntegral.integral_const_mul]
def phi (s m r q : ℝ) :=1/(m+J r*s*q)
def paired (s m : ℝ) :=slab 1 (phi s m)

theorem paired_value {s m : ℝ} (S : 0<s) (M : 0<m) : s*paired s m=period (s/m) :=by
  let v:=s/m
  have V : 0<v:=div_pos S M
  have E : s*paired s m=v*slab 1 (fun r q=>it (v*q) r):=by
    rw [paired,←mul_rect,←mul_rect];unfold slab;apply intervalIntegral.integral_congr;intro r R;apply intervalIntegral.integral_congr;intro q Q
    have q0 : 0≤q:=by simpa using (uIcc_of_le (by norm_num : (0:ℝ)≤1) ▸ Q).1
    change s*phi s m r q=v*it (v*q) r
    rw [phys (mul_nonneg V.le q0) R];unfold phi v
    rw [show 1+(s/m*q)*J r=(m+J r*s*q)/m by field_simp <;>ring];simp only [div_div_eq_mul_div,one_mul,div_eq_mul_inv,mul_inv_rev,inv_inv];field_simp <;>ring
  rw [E];unfold slab
  have D : Continuous (fun z : ℝ×ℝ=>(v*z.2,z.1)):=(continuous_const.mul continuous_snd).prodMk continuous_fst
  have C:=it_cont.comp D
  rw [swap2 (f:=fun r q=>it (v*q) r) C];change v*(∫q in (0:ℝ)..1,sh (v*q))=period v
  simpa only [smul_eq_mul,mul_zero,mul_one,period] using intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) sh v

theorem face_value {s t m : ℝ} (S : 0<s) (T : 0<t) (M : 0<m) :
    s*t/2*pinches s t m=(period (s/m)+period (t/m))/2 :=by
  let u:=fun r q=>phi s m r (1-q);let v:=phi t m
  have CR : Continuous (fun z : ℝ×ℝ=>clip z.1):=cclip.comp continuous_fst
  have CQ : Continuous (fun z : ℝ×ℝ=>clip z.2):=cclip.comp continuous_snd
  have CJ : Continuous (fun z : ℝ×ℝ=>J (clip z.1)):=by unfold J;fun_prop
  have P (r q : ℝ) : 0≤J (clip r) ∧ 0≤clip q ∧ 0≤1-clip q:=⟨mul_nonneg (clip_in _).1 (sub_nonneg.mpr (clip_in _).2),(clip_in _).1,sub_nonneg.mpr (clip_in _).2⟩
  have a : Nice2 u:=by
    apply continuous_const.div (by change Continuous (fun z : ℝ×ℝ=>m+J (clip z.1)*s*(1-clip z.2));fun_prop)
    intro z;obtain ⟨jr,q0,q1⟩:=P z.1 z.2;change m+J (clip z.1)*s*(1-clip z.2)≠0;positivity
  have b : Nice2 v:=by
    apply continuous_const.div (by change Continuous (fun z : ℝ×ℝ=>m+J (clip z.1)*t*clip z.2);fun_prop)
    intro z;obtain ⟨jr,q0,q1⟩:=P z.1 z.2;change m+J (clip z.1)*t*clip z.2≠0;positivity
  let f:=fun r q=>(1/t)*u r q;let g:=fun r q=>(1/s)*v r q
  have ca : Nice2 f:=continuous_const.mul a;have cb : Nice2 g:=continuous_const.mul b
  have Eq : (fun r q=>f r q+g r q)=triangleRow s t m:=by funext r q;unfold f g u v phi triangleRow;ring
  have c : Nice2 (triangleRow s t m):=Eq ▸ ca.add cb
  have X : Nice2 (triangleX s t m):=(continuous_const.sub CR).mul c
  have Y : Nice2 (triangleY s t m):=CR.mul c
  have XY : (fun r q=>triangleX s t m r q+triangleY s t m r q)=triangleRow s t m:=by funext r q;unfold triangleX triangleY;ring
  have flip : slab 1 u=paired s m:=by
    unfold slab paired;apply intervalIntegral.integral_congr;intro r _;change (∫x in (0:ℝ)..1,phi s m r (1-x))=∫x in (0:ℝ)..1,phi s m r x;simpa only [sub_self,sub_zero] using (intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) (phi s m r) 1)
  unfold pinches;rw [←add_rect _ _ X Y,XY,←Eq,add_rect _ _ ca cb];dsimp only [f,g];rw [mul_rect,mul_rect,flip]
  change _*((1/t)*paired s m+(1/s)*paired t m)=_
  rw [←paired_value S M,←paired_value T M];field_simp <;>ring

end AdS5CFT4.Perturbative.FourCusp.Box.Triangle
#print axioms AdS5CFT4.Perturbative.FourCusp.Box.Triangle.face_value
