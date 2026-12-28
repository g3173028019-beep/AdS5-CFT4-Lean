import AdS5CFT4.Localization.MagneticChiralPhase
import AdS5CFT4.Localization.MagneticChiralGaussian
import AdS5CFT4.Localization.ChiralSlater
/-! Measured pole wave overlap. Start with the original theta tilt
and opposite pure-imaginary shifts at the two poles. Allow arbitrary
occupied Hermite lists, prove actual complex integrability, and rotate
to the independent real source-weighted Slater overlap. -/
open Matrix Finset MeasureTheory Real
open scoped ComplexConjugate BigOperators
noncomputable section
namespace AdS5CFT4.Localization.MagneticChiral
open SelectedMagnetic MagneticHermite ChiralSlater

def tilt{N:ℕ}(B:cartan N)(z:ℂ):cartan N:=fun i↦z.re*B i
def imagShift(z:ℂ):ℂ:=(z.im:ℂ)*Complex.I
def opposite{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(z:ℂ)(x:cartan N):ℂ:=
  A ν B (imagShift z) x*A μ B (conj (imagShift z)) x
def rawDensity{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(z:ℂ)(x:cartan N):ℂ:=
  exp ((∑i,(z.im*B i)^2/2)+(∑i,tilt B z i*x i)) • opposite ν μ B z x
def raw{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(z:ℂ):ℂ:=
  ∫x,rawDensity ν μ B z x ∂gaussianCartan N

lemma shift_translate{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(r:ℝ)(w:ℂ)(x:cartan N):
    A ν B w (x+fun i↦r*B i)=A ν B (w+(r:ℂ)) x:=by
  unfold A
  congr 1
  ext i j
  unfold slaterC shift
  congr 1
  simp only [Pi.add_apply,Complex.ofReal_add,Complex.ofReal_mul]
  ring
lemma plus_re(z:ℂ):imagShift z+(z.re:ℂ)=z:=by unfold imagShift;exact (add_comm _ _).trans (Complex.re_add_im z)
lemma opposite_re(z:ℂ):conj (imagShift z)+(z.re:ℂ)=conj z:=by
  have E:=congrArg conj (plus_re z)
  simpa only [map_add,Complex.conj_ofReal] using E
lemma opposite_translate{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(z:ℂ)(x:cartan N):
    opposite ν μ B z (x+tilt B z)=A ν B z x*A μ B (conj z) x:=by
  unfold opposite tilt
  rw [shift_translate,shift_translate,plus_re,opposite_re]
theorem raw_integrable{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(z:ℂ):
    Integrable (rawDensity ν μ B z) (gaussianCartan N):=by
  have F:Integrable (fun x↦opposite ν μ B z (x+tilt B z)) (gaussianCartan N):=by
    apply (mixed_integrable ν μ B z (conj z)).congr
    filter_upwards with x
    exact (opposite_translate ν μ B z x).symm
  have H:=tilt_integrable (tilt B z) (opposite ν μ B z) F
  apply (H.smul (Real.exp (∑i,(z.im*B i)^2/2))).congr
  filter_upwards with x
  change Real.exp (∑i,(z.im*B i)^2/2) • (Real.exp (∑i,tilt B z i*x i) • opposite ν μ B z x)=rawDensity ν μ B z x
  rw [rawDensity,Real.exp_add,smul_smul]

theorem complete{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(z:ℂ):
    raw ν μ B z=exp (∑i,‖z‖^2*(B i)^2/2) •mixed ν μ B z (conj z):=by
  unfold raw
  simp only [rawDensity,exp_add,←smul_smul]
  rw [integral_smul,translate_complex (tilt B z)]
  simp_rw [opposite_translate]
  unfold mixed
  rw [smul_smul,←exp_add,←sum_add_distrib]
  congr 2
  apply sum_congr rfl;intro i _
  unfold tilt
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

lemma real_shift{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(r:ℝ)(x:cartan N):
    A ν B r x=(S (wave ν) (x+fun i↦r*B i):ℂ):=by
  unfold A S
  change (slaterC ν B (r:ℂ) x).det=Complex.ofRealHom ((Matrix.of (fun i j:Fin N↦wave ν j ((x+fun i↦r*B i) i))).det)
  rw [Complex.ofRealHom.map_det]
  congr 1
  ext i j
  unfold slaterC shift
  simp only [Matrix.map_apply,Matrix.of_apply,Pi.add_apply,←Complex.ofReal_mul,←Complex.ofReal_add,at_real]
  rfl
def electricMixed{N:ℕ}(ν μ:Fin N→ℕ)(b:cartan N):ℝ:=
  ∫x,exp (∑i,b i*x i)*(S (wave ν) x*S (wave μ) x) ∂gaussianCartan N
theorem real_completed{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(r:ℝ):
    electricMixed ν μ (fun i↦r*B i)=
      exp (∑i,(r*B i)^2/2)*∫x,S (wave ν) (x+fun i↦r*B i)*
        S (wave μ) (x+fun i↦r*B i) ∂gaussianCartan N:=by
  unfold electricMixed
  exact CartanCameronMartin.translate (fun i↦r*B i) (fun x↦S (wave ν) x*S (wave μ) x)
theorem real_overlap{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(r:ℝ):
    exp (∑i,(r*B i)^2/2) • mixed ν μ B (r:ℂ) (r:ℂ)=
      (electricMixed ν μ (fun i↦r*B i):ℂ):=by
  unfold mixed
  rw [real_completed,Complex.ofReal_mul,←integral_complex_ofReal,Complex.real_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [real_shift,real_shift,Complex.ofReal_mul]

theorem phase_dictionary{N:ℕ}(ν μ:Fin N→ℕ)(B:cartan N)(z:ℂ)(Z:z≠0)
    (J:ℕ)(G:(∑i,ν i)=(∑i,μ i)+J):
    raw ν μ B z=(z/(‖z‖:ℂ))^J*(electricMixed ν μ (fun i↦‖z‖*B i):ℂ):=by
  have nz:(‖z‖:ℂ)≠0:=by exact_mod_cast (norm_pos_iff.2 Z).ne'
  let s:=z/(‖z‖:ℂ)
  let t:=conj z/(‖z‖:ℂ)
  have ST:s*t=1:=by unfold s t;rw [div_mul_div_comm,Complex.mul_conj'];push_cast;field_simp [nz]
  have H:=grade_phase ν μ B (‖z‖:ℂ) (‖z‖:ℂ) s t ST J G
  rw [show s*(‖z‖:ℂ)=z from div_mul_cancel₀ _ nz,show t*(‖z‖:ℂ)=conj z from div_mul_cancel₀ _ nz] at H
  rw [complete,H,show (∑i,‖z‖^2*(B i)^2/2)=(∑i,(‖z‖*B i)^2/2) by simp_rw [mul_pow]]
  rw [Complex.real_smul,mul_left_comm,←Complex.real_smul,real_overlap]
#print axioms raw_integrable
#print axioms complete
#print axioms phase_dictionary
end AdS5CFT4.Localization.MagneticChiral
