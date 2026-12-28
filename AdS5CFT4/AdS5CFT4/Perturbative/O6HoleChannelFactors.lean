import AdS5CFT4.Perturbative.O6HoleAuxiliaryRoots
import AdS5CFT4.Perturbative.SO6RMatrix
/-! True auxiliary-root scattering factors in the adjoint and
singlet flavor channels (1306.1741 Eq.87). Bind to the
independently proved SO(6) vector R-matrix rather than
postulating a new flavor projector. Scalar dynamical phase
is not determined by the auxiliary roots. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Holes
open Complex SO6R

theorem adjoint_root(δ:ℝ):phase (-δ) (1/2)*phase δ (1/2)=1:=by
  rw [phase_negx _ _ (by norm_num),mul_comm]
  exact phase_reversal δ _ (by norm_num)

def singletPhase(δ q:ℝ):ℂ:=phase (δ-q) (1/2)*phase (δ+q) (1/2)

theorem singlet_factor(δ q:ℝ)(H:3*q^2=δ^2+1/4):
    singletPhase δ q=phase δ (1/2)*phase δ 1:=by
  have A:=den_ne (δ-q) (1/2) (by norm_num)
  have B:=den_ne (δ+q) (1/2) (by norm_num)
  have C:=den_ne δ (1/2) (by norm_num)
  have D:=den_ne δ 1 (by norm_num)
  unfold singletPhase phase
  simp only [Complex.ofReal_add,Complex.ofReal_sub] at A B C D ⊢
  have Num:((δ:ℂ)-q+((1/2:ℝ):ℂ)*I)*((δ:ℂ)+q+((1/2:ℝ):ℂ)*I)=
    (2/3:ℂ)*((δ:ℂ)+((1/2:ℝ):ℂ)*I)*((δ:ℂ)+I):=by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> nlinarith only [H]
  have Den:((δ:ℂ)-q-((1/2:ℝ):ℂ)*I)*((δ:ℂ)+q-((1/2:ℝ):ℂ)*I)=
    (2/3:ℂ)*((δ:ℂ)-((1/2:ℝ):ℂ)*I)*((δ:ℂ)-I):=by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> nlinarith only [H]
  rw [div_mul_div_comm,Num,Den]
  simp only [Complex.ofReal_one,one_mul] at D ⊢
  field_simp [C,D] <;> ring

theorem actual_channels(δ:ℝ):
    singletPhase δ (qRoot δ)=phase δ (1/2)*phase δ 1:=singlet_factor _ _ (qroot_sq δ)

def channel20(z:ℝ):ℂ:=1
def channel15(z:ℝ):ℂ:=phase z 1
def channel1(z:ℝ):ℂ:=phase z 1*phase z 2

theorem scale_phase(x a:ℝ)(A:a≠0):phase (2*x) (2*a)=phase x a:=by
  have B:=den_ne x a A
  have C:=den_ne (2*x) (2*a) (by positivity)
  unfold phase
  push_cast at C ⊢
  field_simp [B,C] <;> ring

theorem measured_singlet_channel(δ:ℝ):singletPhase δ (qRoot δ)=channel1 (2*δ):=by
  rw [actual_channels]
  unfold channel1
  have A:=scale_phase δ (1/2) (by norm_num)
  have B:=scale_phase δ 1 (by norm_num)
  norm_num at A B
  rw [A,B]

def rationalMatrix(z:ℝ)(f:Pair ℂ):Pair ℂ:=
  fun a b=>((z:ℂ)/((z:ℂ)-I))*f a b-
    (I/((z:ℂ)-I))*f b a+
    (I*(z:ℂ)/(((z:ℂ)-I)*((z:ℂ)-2*I)))*traceOp f a b

theorem rational_from_R(z:ℝ)(f:Pair ℂ)(a b:Fin 6):
    rationalMatrix z f a b=R (I*(z:ℂ)) f a b/
      ((I*(z:ℂ)+1)*(I*(z:ℂ)+2)):=by
  have A:((z:ℂ)-I)≠0:=by simpa using den_ne z 1 (by norm_num)
  have B:((z:ℂ)-2*I)≠0:=by simpa using den_ne z 2 (by norm_num)
  have C:I*(z:ℂ)+1≠0:=by
    intro H;have E:=congrArg Complex.re H
    simp [Complex.mul_re] at E
  have D:I*(z:ℂ)+2≠0:=by
    intro H;have E:=congrArg Complex.re H
    norm_num [Complex.mul_re] at E
  have E1:I*(z:ℂ)+1=I*((z:ℂ)-I):=by
    rw [mul_sub,←pow_two,Complex.I_sq];ring
  have E2:I*(z:ℂ)+2=I*((z:ℂ)-2*I):=by
    ring_nf
    rw [Complex.I_sq]
    ring
  unfold rationalMatrix R
  rw [E1,E2]
  field_simp [A,B,Complex.I_ne_zero]
  ring_nf
  simp only [Complex.I_sq,show I^3=-I by rw [pow_succ,Complex.I_sq];ring,
    show I^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num]
  have B':-(I*2)+(z:ℂ)≠0:=by convert B using 1 <;> ring
  field_simp [B']
  ring_nf
  rw [Complex.I_sq]
  ring

#print axioms actual_channels
#print axioms measured_singlet_channel
#print axioms rational_from_R
end AdS5CFT4.Perturbative.O6Holes
