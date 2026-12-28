import AdS5CFT4.Perturbative.FluxTubePentagonLogBeta

/-! BSV arXiv:1306.2058 Eqs.(14),(16). Physical input is the
leading double-collinear tree component for one scalar crossing
two successive squares. No multiparticle state or exact pentagon
is inferred. Actual Fourier momenta are shifted to the explicit
absolute-convergence strip before changing variables. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Heptagon
open Real MeasureTheory Filter Set

def tree(σ τ:ℝ):ℝ:=1/(exp (σ-τ)+exp (τ-σ)+exp (σ+τ))
def a(p:ℂ):ℂ:=(1+Complex.I*p)/2
def transformDensity(p q:ℂ)(σ τ:ℝ):ℂ:=
  Complex.exp (-Complex.I*(p*(σ:ℂ)+q*(τ:ℂ)))*(tree σ τ:ℂ)

theorem physical_exponent(p:ℂ): (a p).re=(1-p.im)/2:=by
  unfold a;simp [Complex.div_re,Complex.mul_re,Complex.normSq_apply]
  ring

theorem actual_coordinates(p q:ℂ)(σ τ:ℝ):
    transformDensity p q σ τ=d (a p) (a q) (-2*σ) (-2*τ):=by
  have D:0<exp (-2*σ)+exp (-2*τ)+1:=by positivity
  have A:exp (σ+τ)*exp (-2*σ)=exp (τ-σ):=by rw [←exp_add];congr 1;ring
  have B:exp (σ+τ)*exp (-2*τ)=exp (σ-τ):=by rw [←exp_add];congr 1;ring
  have T:tree σ τ=exp (-(σ+τ))/(1+exp (-2*σ)+exp (-2*τ)):=by
    unfold tree
    rw [show exp (σ-τ)+exp (τ-σ)+exp (σ+τ)=
        exp (σ+τ)*(1+exp (-2*σ)+exp (-2*τ)) by rw [mul_add,mul_add,A,B,mul_one];ring,exp_neg]
    rw [one_div,mul_inv,div_eq_mul_inv]
  have V:tree σ τ=exp (-(σ+τ)-log (1+exp (-2*σ)+exp (-2*τ))):=by
    rw [T,exp_sub,exp_log (by positivity)]
  unfold transformDensity
  rw [V,Complex.ofReal_exp,←Complex.exp_add]
  unfold d a
  congr 1;push_cast;ring

theorem scale_integrable {f:ℝ×ℝ→ℂ}(M:Measurable f)
    (I:Integrable f (volume.prod volume))
    (S:∀y:ℝ,Integrable (fun x:ℝ=>f (x,y))):
    Integrable (fun z:ℝ×ℝ=>f (-2*z.1,-2*z.2)) (volume.prod volume):=by
  have F:Measurable (fun z:ℝ×ℝ=>f (-2*z.1,-2*z.2)):=M.comp (by fun_prop)
  apply (integrable_prod_iff' F.aestronglyMeasurable).mpr
  obtain ⟨H,J⟩:=(integrable_prod_iff' I.aestronglyMeasurable).mp I
  constructor
  · filter_upwards with y
    exact (integrable_comp_mul_left_iff (fun x:ℝ=>f (x,-2*y))
      (by norm_num:(-2:ℝ)≠0)).mpr (S (-2*y))
  · have K:Integrable (fun y:ℝ=>∫x:ℝ,‖f (x,-2*y)‖):=
      (integrable_comp_mul_left_iff (fun y:ℝ=>∫x:ℝ,‖f (x,y)‖)
        (by norm_num:(-2:ℝ)≠0)).mpr J
    apply (K.const_mul (1/2:ℝ)).congr
    filter_upwards with y
    rw [Measure.integral_comp_mul_left (fun x:ℝ=>‖f (x,-2*y)‖) (-2)]
    norm_num

theorem actual_strip_L1 {p q:ℂ}(P:p.im<1)(Q:q.im<1)(R:0<p.im+q.im):
    Integrable (fun z:ℝ×ℝ=>transformDensity p q z.1 z.2) (volume.prod volume):=by
  have A:0<(a p).re:=by rw [physical_exponent];linarith
  have B:0<(a q).re:=by rw [physical_exponent];linarith
  have C:0<(1-a p-a q).re:=by simp only [Complex.sub_re,Complex.one_re,physical_exponent];linarith
  have M:Measurable (fun z:ℝ×ℝ=>d (a p) (a q) z.1 z.2):=by unfold d;fun_prop
  simp_rw [actual_coordinates]
  apply scale_integrable M (actual_abs A B C)
  intro y
  have I:=beta_L1 A (show 0<(1-a p).re by simp only [Complex.sub_re,Complex.one_re] at *;linarith)
  apply ((I.comp_sub_right (l y)).mul_const (AdS5CFT4.SUSY.BetaContour.L (a q) (1-a p-a q) y)).congr
  filter_upwards with x
  exact (actual_factor (a p) (a q) x y).symm

theorem actual_tree_fourier {p q:ℂ}(P:p.im<1)(Q:q.im<1)(R:0<p.im+q.im):
    (∫τ:ℝ,∫σ:ℝ,transformDensity p q σ τ)=
      (1/4:ℂ)*Complex.Gamma (a p)*Complex.Gamma (a q)*
        Complex.Gamma (-(Complex.I*(p+q))/2):=by
  have A:0<(a p).re:=by rw [physical_exponent];linarith
  have B:0<(a q).re:=by rw [physical_exponent];linarith
  have C:0<(1-a p-a q).re:=by simp only [Complex.sub_re,Complex.one_re,physical_exponent];linarith
  simp_rw [actual_coordinates]
  have E (τ:ℝ):(∫σ:ℝ,d (a p) (a q) (-2*σ) (-2*τ))=
      (1/2:ℂ)*(∫x:ℝ,d (a p) (a q) x (-2*τ)):=by
    rw [Measure.integral_comp_mul_left (fun x:ℝ=>d (a p) (a q) x (-2*τ)) (-2)]
    norm_num [Complex.real_smul]
  simp_rw [E]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun y:ℝ=>∫x:ℝ,d (a p) (a q) x y) (-2),
    actual_log_beta A B C]
  rw [show (1-a p-a q:ℂ)=-(Complex.I*(p+q))/2 by unfold a;ring]
  norm_num [Complex.real_smul];ring

#print axioms actual_strip_L1
#print axioms actual_tree_fourier
end AdS5CFT4.Perturbative.FluxTube.Heptagon
