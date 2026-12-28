import AdS5CFT4.Perturbative.FluxTubeGluonMeasure

/-! BSV arXiv:1306.2058, (130)–(132), selected positive-helicity
charged pentagon. Physical input: its actual leading collinear
tree data −1/(2coshσ), after stripping the stated helicity and
vacuum factors. The neutral gluonic measure is independently
integrated in FluxTubeGluonMeasure. Fourier inversion proves the
unique normalized leading factor g²h(u) among continuous factors
with integrable weighted measure. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube
open Real MeasureTheory Filter Set
open scoped FourierTransform
open AdS4CFT3.MellinContactDoubleFourier

def leadingCharge(u:ℝ):ℂ:=(u:ℂ)^2+1/4
def weighted(r:ℝ→ℂ)(u:ℝ):ℂ:=gluonWeight u*r u

theorem neutral_cont:Continuous gluonWeight:=by
  simp_rw [show gluonWeight=(fun u:ℝ=>((-1/((2*cosh (π*u))*(u^2+1/4)):ℝ):ℂ)) from
    funext actual_gluon_normalization]
  exact Complex.continuous_ofReal.comp (by fun_prop (disch:=intro u;positivity))

theorem neutral_ne_zero(u:ℝ):gluonWeight u≠0:=by
  rw [actual_gluon_normalization,Complex.ofReal_ne_zero]
  exact div_ne_zero (by norm_num) (by positivity)

theorem actual_charge_cancel(u:ℝ):weighted leadingCharge u= -bornWeight u:=by
  unfold weighted leadingCharge gluonWeight
  have E:(1+4*(u:ℂ)^2)≠0:=by exact_mod_cast (show 1+4*u^2≠0 by positivity)
  field_simp [E];ring

theorem actual_charge_L1:Integrable (weighted leadingCharge):=by
  simp_rw [show weighted leadingCharge=fun u=> -bornWeight u from funext actual_charge_cancel]
  exact bornWeight_L1.neg

theorem actual_charge_profile(σ:ℝ):
    (∫u:ℝ,weighted leadingCharge u*wave (2*u) σ)=-(profile σ:ℂ):=by
  simp_rw [actual_charge_cancel,neg_mul,integral_neg]
  exact congrArg Neg.neg (actual_tree_measure σ)

theorem unique_charge {r:ℝ→ℂ}(R:Continuous r)(I:Integrable (weighted r))
    (H:∀σ:ℝ,(∫u:ℝ,weighted r u*wave (2*u) σ)=-(profile σ:ℂ)):
    r=leadingCharge:=by
  let f:ℝ→ℂ:=fun u=>weighted r u+bornWeight u
  have A:Integrable f:=I.add bornWeight_L1
  have C:Continuous f:=(neutral_cont.mul R).add XXX.HalfFilled.root_cont
  have W(s:ℝ):Continuous (fun u:ℝ=>wave (2*u) s):=by unfold wave;fun_prop
  have J(s:ℝ):Integrable (fun u:ℝ=>weighted r u*wave (2*u) s):=by
    apply I.norm.mono' ((neutral_cont.mul R).mul (W s)).aestronglyMeasurable
    filter_upwards with u
    change ‖weighted r u*wave (2*u) s‖≤‖weighted r u‖
    rw [norm_mul,wave_norm,mul_one]
  have F:𝓕 f=(0:ℝ→ℂ):=by
    funext ξ
    rw [formula]
    have E(u:ℝ):phase u ξ=wave (2*u) (-π*ξ):=by unfold phase wave;congr 1;push_cast;ring
    simp_rw [E]
    have D:(fun u:ℝ=>wave (2*u) (-π*ξ)*f u)=
        (fun u=>weighted r u*wave (2*u) (-π*ξ)+bornWeight u*wave (2*u) (-π*ξ)):=by
      funext u;unfold f;ring
    rw [D,integral_add (J _) (born_wave_L1 _),H]
    change -(profile (-π*ξ):ℂ)+born (-π*ξ)=0
    rw [actual_tree_measure,neg_add_cancel]
  have K:=C.fourierInv_fourier_eq A (show Integrable (𝓕 f) by rw [F];exact integrable_zero _ _ _)
  rw [F] at K
  funext u
  have V:=congrFun K u
  rw [Real.fourierInv_eq_fourier_neg,formula] at V
  simp only [Pi.zero_apply,mul_zero,integral_zero] at V
  change (0:ℂ)=weighted r u+bornWeight u at V
  have T:weighted r u=weighted leadingCharge u:=by
    rw [actual_charge_cancel];linear_combination -V
  unfold weighted at T
  exact mul_left_cancel₀ (neutral_ne_zero u) T

#print axioms actual_charge_profile
#print axioms unique_charge
end AdS5CFT4.Perturbative.FluxTube
