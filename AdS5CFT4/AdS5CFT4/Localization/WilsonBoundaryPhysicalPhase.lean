import AdS5CFT4.Localization.WilsonBoundaryPhysicalPrimitive
/-! Physical real magnon mass-shell roots and their actual measured
unwrapped boundary phase. Equation (23) is the normalized strong
limit of the original all-g boundary contour on the moving roots,
including φ/phase normalization. -/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z zinv z_ne zinv_inv)
open CurvatureNotebookBessel (z_conj)

def pDelta(g s:ℝ):ℝ:=1/(4*g*Real.sin (angle s))
def pRadius(g s:ℝ):ℝ:=pDelta g s+B (pDelta g s)
def pPlus(g s:ℝ):ℂ:=radialX (pRadius g s) s
def pMinus(g s:ℝ):ℂ:=conj (pPlus g s)
def pPhase(g s:ℝ):ℝ:= (P g (pPlus g s)-P g (pMinus g s)).im

lemma pSin_pos{s:ℝ}(S:s∈Ioo 0 (1/4)):0<Real.sin (angle s):=
  Real.sin_pos_of_pos_of_lt_pi (angle_bounds S).1 ((angle_bounds S).2.trans (by linarith [Real.pi_pos]))
lemma pDelta_pos{g s:ℝ}(G:0<g)(S:s∈Ioo 0 (1/4)):0<pDelta g s:=by unfold pDelta;positivity [pSin_pos S]
lemma pRadius_gt{g s:ℝ}(G:0<g)(S:s∈Ioo 0 (1/4)):1<pRadius g s:=by
  unfold pRadius
  have H:=B_gt (pDelta_pos G S)
  linarith [pDelta_pos G S]
lemma pRadius_limit{s:ℝ}(S:s∈Ioo 0 (1/4)):
    Tendsto (fun g=>pRadius g s) atTop (𝓝 1):=by
  have H:Tendsto (fun g:ℝ=>g⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have D:Tendsto (fun g=>pDelta g s) atTop (𝓝 0):=by
    have A:=H.const_mul (1/(4*Real.sin (angle s)))
    simp only [mul_zero] at A
    apply A.congr'
    exact Eventually.of_forall (fun g=>by unfold pDelta;ring)
  have C:Continuous B:=Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  have J:=D.add (C.continuousAt.tendsto.comp D)
  simpa [pRadius,B,Function.comp_def] using J

lemma pRadius_relation{g s:ℝ}(G:0<g)(S:s∈Ioo 0 (1/4)):
    pRadius g s-(pRadius g s)⁻¹=2*pDelta g s:=by
  have R:0<pRadius g s:=zero_lt_one.trans (pRadius_gt G S)
  have H:pRadius g s*(B (pDelta g s)-pDelta g s)=1:=by unfold pRadius;nlinarith [B_sq (pDelta g s)]
  have J:(pRadius g s)⁻¹=B (pDelta g s)-pDelta g s:=by
    symm
    rw [←one_div]
    apply (eq_div_iff R.ne').2
    rw [mul_comm]
    exact H
  rw [J]
  unfold pRadius
  ring

lemma pPlus_norm{g s:ℝ}(G:0<g)(S:s∈Ioo 0 (1/4)):1<‖pPlus g s‖:=by
  unfold pPlus
  rw [radial_norm (zero_lt_one.trans (pRadius_gt G S)).le]
  exact pRadius_gt G S
lemma pMinus_norm{g s:ℝ}(G:0<g)(S:s∈Ioo 0 (1/4)):1<‖pMinus g s‖:=by
  unfold pMinus
  simpa using pPlus_norm G S

lemma z_inverse(s:ℝ):(z s)⁻¹=conj (z s):=by rw [←zinv_inv,←z_inversion,z_conj]

theorem physical_mass{g s:ℝ}(G:0<g)(A:s∈Ioo 0 (1/4)):
    (g:ℂ)*(W (pPlus g s)-W (pMinus g s))=I:=by
  let r:=pRadius g s
  have R:0<r:=zero_lt_one.trans (pRadius_gt G A)
  have V:pPlus g s=(r:ℂ)*z s:=rfl
  have U:pMinus g s=(r:ℂ)*conj (z s):=by unfold pMinus;rw [V,map_mul,Complex.conj_ofReal]
  have E:W (pPlus g s)-W (pMinus g s)=((r-r⁻¹:ℝ):ℂ)*(z s-conj (z s)):=by
    rw [W,W,V,U,mul_inv_rev,mul_inv_rev,z_inverse,←z_inverse,inv_inv,Complex.ofReal_sub,Complex.ofReal_inv]
    rw [z_inverse]
    ring
  have J:z s-conj (z s)=2*I*(Real.sin (angle s):ℂ):=by
    apply Complex.ext
    · simp only [Complex.sub_re,Complex.conj_re,sub_self,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num]
      ring
    · simp only [Complex.sub_im,Complex.conj_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num,z_im]
      ring
  have H:r-r⁻¹=2*pDelta g s:=pRadius_relation G A
  rw [E,H,J]
  unfold pDelta
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr G.ne',Complex.ofReal_ne_zero.mpr (pSin_pos A).ne']
  ring_nf
  rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (pSin_pos A).ne')]
  norm_num

theorem physical_momentum{g s:ℝ}(G:0<g)(A:s∈Ioo 0 (1/4)):
    pPlus g s/pMinus g s=(z s)^2:=by
  have R:pRadius g s≠0:=(zero_lt_one.trans (pRadius_gt G A)).ne'
  unfold pMinus pPlus radialX
  rw [map_mul,Complex.conj_ofReal,←z_inverse]
  field_simp [Complex.ofReal_ne_zero.mpr R,z_ne s]
  <;>ring

lemma pPhase_read(g s:ℝ):pPhase g s=2*(P g (pPlus g s)).im:=by
  unfold pPhase pMinus
  rw [←conjugation,Complex.sub_im,Complex.conj_im]
  ring
theorem phase_exponential{g s:ℝ}(G:0<g)(A:s∈Ioo 0 (1/4)):
    sigma g (pPlus g s) (pMinus g s)=Complex.exp (I*(pPhase g s:ℂ)):=by
  unfold sigma
  rw [exterior g (pPlus_norm G A),exterior g (pMinus_norm G A),←Complex.exp_sub]
  congr 1
  unfold pMinus
  rw [←conjugation,pPhase_read]
  apply Complex.ext
  · simp [Complex.sub_re,Complex.conj_re,Complex.mul_re]
  · simp [Complex.sub_im,Complex.conj_im,Complex.mul_im]
    ring

theorem actual_physical_strong{s:ℝ}(A:s∈Ioo 0 (1/4)):
    Tendsto (fun g=>pPhase g s/g) atTop
      (𝓝 (4*Real.cos (angle s)*Real.log ((1-Real.sin (angle s))/(1+Real.sin (angle s))))):=by
  have H:=actual_moving_limit s (fun g=>pRadius g s) (pRadius_limit A)
    ((eventually_gt_atTop (0:ℝ)).mono (fun g G=>pRadius_gt G A))
  have J:=((Complex.continuous_im.continuousAt.tendsto.comp H).const_mul 2)
  rw [physical_im_value A] at J
  have E:2*(2*Real.cos (angle s)*Real.log ((1-Real.sin (angle s))/(1+Real.sin (angle s))))=
      4*Real.cos (angle s)*Real.log ((1-Real.sin (angle s))/(1+Real.sin (angle s))):=by ring
  rw [E] at J
  apply J.congr'
  exact Eventually.of_forall (fun g=>by
    change 2*(P g (pPlus g s)/(g:ℂ)).im=pPhase g s/g
    rw [Complex.div_ofReal_im,pPhase_read]
    ring)

#print axioms physical_mass
#print axioms physical_momentum
#print axioms phase_exponential
#print axioms actual_physical_strong
end AdS5CFT4.Localization.BoundaryDressing
