import AdS5CFT4.Moduli.SchwingerFreeBoundary
/-! Exact ground-state factorization of the nonconstant angular
sectors of the physical free-boundary quadratic form. Use smooth
regular profiles f=sinh(u) g, so that both normal and angular jets
have a continuous polar-origin limit. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerFree
open Real Set MeasureTheory
open scoped Interval

def modeDensity(m:ℕ)(s g gp:ℝ):ℝ:=
  sinh s*((cosh s*g+sinh s*gp)^2+(m:ℝ)^2*g^2+2*(sinh s*g)^2)

def modeQ(m:ℕ)(U:ℝ)(g gp:ℝ→ℝ):ℝ:=
  (∫s in (0:ℝ)..U,modeDensity m s (g s) (gp s))-cosh U*(sinh U*g U)^2

def groundBoundary (g:ℝ→ℝ)(s:ℝ):ℝ:=cosh s*(sinh s)^2*(g s)^2
def reducedMode(m:ℕ)(s g gp:ℝ):ℝ:=sinh s^3*gp^2+((m:ℝ)^2-1)*sinh s*g^2

theorem actual_factor_jet(m:ℕ)(g:ℝ→ℝ){s gp:ℝ}(h:HasDerivAt g gp s):
    HasDerivAt (groundBoundary g) (modeDensity m s (g s) gp-reducedMode m s (g s) gp) s:=by
  have H:=((hasDerivAt_cosh s).mul ((hasDerivAt_sinh s).pow 2)).mul (h.pow 2)
  apply H.congr_deriv
  unfold modeDensity reducedMode
  simp only [Pi.mul_apply,Pi.pow_apply]
  linear_combination sinh s*(g s)^2*cosh_sq_sub_sinh_sq s

theorem factorized_mode(m:ℕ){U:ℝ}(Up:0≤U)(g gp:ℝ→ℝ)
    (gc:Continuous g)(pc:Continuous gp)(hd:∀s,HasDerivAt g (gp s) s):
    modeQ m U g gp=(∫s in (0:ℝ)..U,reducedMode m s (g s) (gp s)):=by
  have C:Continuous (fun s=>modeDensity m s (g s) (gp s)):=by unfold modeDensity;fun_prop
  have R:Continuous (fun s=>reducedMode m s (g s) (gp s)):=by unfold reducedMode;fun_prop
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=U)
    (fun s _=>actual_factor_jet m g (hd s)) ((C.sub R).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (C.intervalIntegrable _ _) (R.intervalIntegrable _ _)] at I
  unfold modeQ groundBoundary at *
  simp only [sinh_zero,zero_pow (by decide:2≠0),mul_zero,zero_mul,sub_zero] at I
  linarith

theorem mode_nonnegative {m:ℕ}(hm:1≤m){U:ℝ}(Up:0≤U)(g gp:ℝ→ℝ)
    (gc:Continuous g)(pc:Continuous gp)(hd:∀s,HasDerivAt g (gp s) s):
    0≤modeQ m U g gp:=by
  rw [factorized_mode m Up g gp gc pc hd]
  apply intervalIntegral.integral_nonneg Up
  intro s hs
  have hm':(1:ℝ)≤m:=by exact_mod_cast hm
  have M:0≤(m:ℝ)^2-1:=by nlinarith
  have H:0≤sinh s:=sinh_nonneg_iff.mpr hs.1
  unfold reducedMode
  positivity

theorem mode_positive {m:ℕ}(hm:2≤m){U:ℝ}(Up:0<U)(g gp:ℝ→ℝ)
    (gc:Continuous g)(pc:Continuous gp)(hd:∀s,HasDerivAt g (gp s) s)
    (nz:∃s∈Ioo 0 U,g s≠0):0<modeQ m U g gp:=by
  rw [factorized_mode m Up.le g gp gc pc hd]
  have hm':(2:ℝ)≤m:=by exact_mod_cast hm
  have M:0<(m:ℝ)^2-1:=by nlinarith
  have R:Continuous (fun s=>reducedMode m s (g s) (gp s)):=by unfold reducedMode;fun_prop
  apply intervalIntegral.integral_pos Up R.continuousOn
  · intro s hs
    have H:0≤sinh s:=sinh_nonneg_iff.mpr hs.1.le
    unfold reducedMode;positivity
  · obtain ⟨s,hs,hg⟩:=nz
    refine ⟨s,Ioo_subset_Icc_self hs,?_⟩
    apply add_pos_of_nonneg_of_pos
    · positivity [sinh_pos_iff.mpr hs.1]
    · positivity [sinh_pos_iff.mpr hs.1,sq_pos_of_ne_zero hg]

theorem translation_zero {U:ℝ}(Up:0≤U)(c:ℝ):
    modeQ 1 U (fun _=>c) (fun _=>0)=0:=by
  rw [factorized_mode 1 Up _ _ continuous_const continuous_const (fun s=>hasDerivAt_const s c)]
  simp [reducedMode]

theorem actual_mode_profile(g gp:ℝ→ℝ)(s:ℝ)(h:HasDerivAt g (gp s) s):
    HasDerivAt (fun t=>sinh t*g t) (cosh s*g s+sinh s*gp s) s:=
  (hasDerivAt_sinh s).mul h

#print axioms actual_factor_jet
#print axioms factorized_mode
#print axioms mode_positive
#print axioms translation_zero
end AdS5CFT4.Moduli.SchwingerFree
