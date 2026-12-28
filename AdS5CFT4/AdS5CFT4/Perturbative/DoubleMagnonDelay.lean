import AdS5CFT4.Perturbative.DoubleMagnonDensity

/-! # Classical time advance from two asymptotic physical stretch profiles

Track the complete spatial stretching profile along comoving rays U=vT+d,
not a prescribed worldline. Its unique incoming/outgoing maxima determine
two different offsets. Global time is t=sT and spatial length is σ=sU.
This is a classical time shift, not a quantum scattering phase. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Double
open Real Filter
open scoped Topology
set_option linter.unusedSimpArgs false

def pulse (v r : ℝ) :=(2*v*r/(v^2+r^2))^2
theorem profile {v : ℝ} (V : 0<v) (T U : ℝ) :
    scaledDensity v T U=pulse v (sinh (v*T)/cosh U):=by
  have Y:=(cosh_pos U).ne'
  unfold scaledDensity pulse D
  have I : v^2+(sinh (v*T)/cosh U)^2=(v^2*(cosh U)^2+sinh (v*T)^2)/cosh U^2:=by field_simp <;>ring
  rw [I];field_simp [Y,(denominator V U T).ne']

theorem pulse_max {v : ℝ} (V : 0<v) (r : ℝ) :
    pulse v r≤1 ∧ (pulse v r=1 ↔ r=v ∨ r= -v):=by
  have D : 0<v^2+r^2:=by positivity
  have E : (1-pulse v r)*(v^2+r^2)^2=(r-v)^2*(r+v)^2:=by unfold pulse;field_simp;ring
  constructor
  · by_contra! H;have T:=mul_neg_of_neg_of_pos (sub_neg.mpr H) (sq_pos_of_pos D)
    nlinarith [mul_nonneg (sq_nonneg (r-v)) (sq_nonneg (r+v))]
  · constructor
    · intro H;rw [H,sub_self,zero_mul] at E
      rcases mul_eq_zero.mp E.symm with A|A
      · left;exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero A)
      · right;have:=eq_zero_of_pow_eq_zero A;linarith
    · rintro (rfl|H)
      · unfold pulse;field_simp [V.ne'];ring
      · subst r;unfold pulse;field_simp [V.ne'];ring

theorem ratio_exp (a d : ℝ) : sinh a/cosh (a+d)=
    (1-exp (-a)^2)/(exp d+exp (-a)^2*exp (-d)):=by
  rw [sinh_eq,cosh_eq,exp_add,show -(a+d)= -a+(-d) by ring,exp_add,exp_neg a,exp_neg d]
  field_simp [Real.exp_ne_zero] <;>ring

theorem out_ratio {v : ℝ} (V : 0<v) (d : ℝ) :
    Tendsto (fun T=>sinh (v*T)/cosh (v*T+d)) atTop (𝓝 (exp (-d))):=by
  have A : Tendsto (fun t : ℝ=>v*t) atTop atTop:=tendsto_id.const_mul_atTop V
  have E:= (tendsto_exp_neg_atTop_nhds_zero.comp A).pow 2
  have I:=(E.const_sub 1).div ((E.mul_const (exp (-d))).const_add (exp d)) (by simp [Real.exp_ne_zero])
  simpa only [Pi.div_def,Function.comp_def,zero_pow (by decide:2≠0),sub_zero,zero_mul,add_zero,one_div,←exp_neg,
    ←ratio_exp] using I

theorem in_ratio {v : ℝ} (V : 0<v) (d : ℝ) :
    Tendsto (fun T=>sinh (v*T)/cosh (v*T+d)) atBot (𝓝 (-exp d)):=by
  have I:=(out_ratio V (-d)).neg.comp tendsto_neg_atBot_atTop
  apply (show Tendsto _ _ (𝓝 (-exp d)) from by simpa only [neg_neg] using I).congr
  intro x
  simp only [Function.comp_apply,Pi.neg_apply,mul_neg,sinh_neg,neg_div,neg_neg]
  rw [show - (v*x)+ -d= -(v*x+d) by ring,cosh_neg]

theorem scattering_profiles {v : ℝ} (V : 0<v) (d : ℝ) :
    Tendsto (fun T=>scaledDensity v T (v*T+d)) atBot (𝓝 (pulse v (-exp d))) ∧
    Tendsto (fun T=>scaledDensity v T (v*T+d)) atTop (𝓝 (pulse v (exp (-d)))):=by
  have C : Continuous (pulse v):=by unfold pulse;fun_prop (disch:=intro x;positivity)
  constructor
  · simpa only [Function.comp_def,←profile V] using (C.tendsto _).comp (in_ratio V d)
  · simpa only [Function.comp_def,←profile V] using (C.tendsto _).comp (out_ratio V d)

theorem actual_time_advance {s v : ℝ} (S : 0<s) (V : 0<v) (L : v<1) (fixedσ : ℝ) :
    (∀d,pulse v (-exp d)=1 ↔ d=log v) ∧
    (∀d,pulse v (exp (-d))=1 ↔ d= -log v) ∧
    (fixedσ+s*log v)/v-(fixedσ-s*log v)/v=2*s*log v/v ∧ 2*s*log v/v<0:=by
  have T:=log_neg V L
  refine ⟨?_,?_,by ring,div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) T) V⟩
  · intro d;rw [(pulse_max V _).2]
    have X:=exp_pos d;constructor
    · rintro (H|H);linarith;have E : exp d=v:=by linarith
      rw [←E,log_exp]
    · rintro rfl;right;rw [exp_log V]
  · intro d;rw [(pulse_max V _).2]
    have X:=exp_pos (-d);constructor
    · rintro (H|H)
      · rw [←H,log_exp,neg_neg]
      · linarith
    · rintro rfl;left;rw [neg_neg,exp_log V]

end AdS5CFT4.Perturbative.GiantMagnon.Double
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Double.scattering_profiles
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Double.actual_time_advance
