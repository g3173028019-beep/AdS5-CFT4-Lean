import AdS5CFT4.Perturbative.StringSpreadOscillator
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Finite M free flat-space light-cone closed-string transverse
oscillator cutoff. At σ=τ=0 the original left/right combination
i√(α'/2)Σ_{n>0}(a_n−a_n†)/√n equals
-Σ√(α'/n) p_n for each canonically normalized oscillator,
including the independent left/right copies. Each of eight physical
transverse coordinates has that measured finite Gaussian readout.
This is the free string oscillator sector, not an interacting state.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.StringSpread
open Real Complex MeasureTheory Filter Finset
open scoped BigOperators Topology ComplexConjugate

def momentumGround(p:ℝ):ℂ:=(Real.sqrt (2*Real.pi):ℂ)⁻¹*
    ∫ x:ℝ,Complex.exp (-(Complex.I)*(p:ℂ)*(x:ℂ))*(groundWave x:ℂ)

set_option maxHeartbeats 500000 in
theorem momentum_ground_eq(p:ℝ):momentumGround p=(groundWave p:ℂ):=by
  have G:(∫ x:ℝ,Complex.exp (-Complex.I*(p:ℂ)*(x:ℂ))*
      Complex.exp (-(x:ℂ)^2/2))=(Real.sqrt (2*Real.pi):ℂ)*Complex.exp (-(p:ℂ)^2/2):=by
    have H:=fourierIntegral_gaussian (b:=(1/2:ℂ)) (by norm_num) (-(p:ℂ))
    have E:(fun x:ℝ=>Complex.exp (Complex.I*(-(p:ℂ))*(x:ℂ))*Complex.exp (-(1/2:ℂ)*(x:ℂ)^2))=
        (fun x:ℝ=>Complex.exp (-Complex.I*(p:ℂ)*(x:ℂ))*Complex.exp (-(x:ℂ)^2/2)):=by
      funext x
      rw [show Complex.I*(-(p:ℂ))*(x:ℂ)= -Complex.I*(p:ℂ)*(x:ℂ) by ring,
        show -(1/2:ℂ)*(x:ℂ)^2= -(x:ℂ)^2/2 by ring]
    rw [E] at H
    rw [H]
    have F:(Real.sqrt (2*Real.pi):ℂ)=((2*Real.pi:ℂ))^(1/2:ℂ):=by
      rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity:0≤2*Real.pi)]
      norm_num
    rw [F,show (Real.pi:ℂ)/(1/2)=2*Real.pi by ring,
      show -(-(p:ℂ))^2/(4*(1/2:ℂ))= -(p:ℂ)^2/2 by ring]
  unfold momentumGround groundWave
  have J(x:ℝ):Complex.exp (-Complex.I*(p:ℂ)*(x:ℂ))*((Real.exp (-x^2/2)/√√Real.pi:ℝ):ℂ)=
      (√√Real.pi:ℂ)⁻¹*(Complex.exp (-Complex.I*(p:ℂ)*(x:ℂ))*Complex.exp (-(x:ℂ)^2/2)):=by
    push_cast
    ring
  simp_rw [J]
  rw [integral_const_mul,G]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (sqrt_pos.mpr Real.pi_pos)).ne',
    Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (by positivity : 0<2*Real.pi)).ne']
  <;>ring

def annihilator(q p:ℝ):ℂ:=((q:ℂ)+Complex.I*(p:ℂ))/(Real.sqrt 2:ℂ)

def scale (α:ℝ){M:ℕ}(n:Fin M):ℝ:=Real.sqrt (α/(n.val+1))

/-- Canonical quadrature normalization of the original light-cone
oscillator mode. The coefficient sqrt(α'/n)/sqrt 2 is exactly
sqrt(α'/2)/sqrt n for positive n and α'. -/
theorem mode_quadrature (α:ℝ){M:ℕ}(n:Fin M)(q p:ℝ):
    Complex.I*((scale α n:ℂ)/(Real.sqrt 2:ℂ))*(annihilator q p-conj (annihilator q p))=
      -(scale α n*p:ℝ):=by
  unfold annihilator
  simp only [map_div₀,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  have H:(Real.sqrt (2:ℝ):ℂ)^2=2:=by rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)];norm_num
  have nz:(Real.sqrt (2:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [nz,Complex.I_sq]
  rw [H,show Complex.I*(scale α n:ℂ)*((q:ℂ)+Complex.I*(p:ℂ)-((q:ℂ)+ -(Complex.I*(p:ℂ))))=
    Complex.I^2*2*(scale α n:ℂ)*(p:ℂ) by ring,Complex.I_sq]
  ring

abbrev Mode(M:ℕ):=Fin M×Fin 2×Fin 8
abbrev Beam:=Fin 8→ℝ
def spreadRead {M:ℕ}(α:ℝ)(p:Mode M→ℝ)(i:Fin 8):ℝ:=
  -∑n:Fin M,scale α n*(p (n,0,i)+p (n,1,i))
def beamNormSq(q:Beam):ℝ:=∑i:Fin 8,q i^2
def coeff {M:ℕ}(α:ℝ)(q:Beam)(m:Mode M):ℝ:=-q m.2.2*scale α m.1

theorem literal_phase {M:ℕ}(α:ℝ)(q:Beam)(p:Mode M→ℝ):
    (∑i:Fin 8,q i*spreadRead α p i)=∑m:Mode M,coeff α q m*p m:=by
  unfold spreadRead coeff
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp_rw [←Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_neg,mul_sum,←sum_neg_distrib]
  apply sum_congr rfl
  intro n _
  ring

theorem harmonic_fin(M:ℕ):(∑n:Fin M,((n.val:ℝ)+1)⁻¹)=(harmonic M:ℝ):=by
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>((i:ℝ)+1)⁻¹) M]
  unfold harmonic
  push_cast
  rfl

theorem coeff_norm {M:ℕ}{α:ℝ}(ha:0≤α)(q:Beam):
    (∑m:Mode M,coeff α q m^2)=2*α*(harmonic M:ℝ)*beamNormSq q:=by
  have E(m:Mode M):coeff α q m^2=q m.2.2^2*(α/(m.1.val+1)):=by
    unfold coeff scale
    rw [mul_pow,neg_pow_two,Real.sq_sqrt (by positivity)]
  simp_rw [E,Fintype.sum_prod_type,Fin.sum_univ_two,←Finset.sum_add_distrib]
  unfold beamNormSq
  have H(n:Fin M):(∑i:Fin 8,(q i^2*(α/(n.val+1))+q i^2*(α/(n.val+1))))=
      (2*α*((n.val:ℝ)+1)⁻¹)*(∑i:Fin 8,q i^2):=by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [H]
  rw [←sum_mul,←mul_sum,harmonic_fin]

def spreadMeasure (M:ℕ):Measure (Mode M→ℝ):=Measure.pi (fun _=>oscMeasure)
def spreadChar (M:ℕ)(α:ℝ)(q:Beam):ℂ:=
  ∫ p,Complex.exp (Complex.I*((∑i:Fin 8,q i*spreadRead α p i):ℂ)) ∂spreadMeasure M

def spreadWidth (M:ℕ)(α:ℝ):ℝ:=α*(harmonic M:ℝ)/2

theorem spread_characteristic (M:ℕ){α:ℝ}(ha:0≤α)(q:Beam):
    spreadChar M α q=(Real.exp (-spreadWidth M α*beamNormSq q):ℝ):=by
  unfold spreadChar spreadMeasure
  have E:(fun p:Mode M→ℝ=>Complex.exp (Complex.I*((∑i:Fin 8,q i*spreadRead α p i):ℂ)))=
      (fun p=>∏ m:Mode M,Complex.exp (Complex.I*(coeff α q m:ℂ)*(p m:ℂ))):=by
    funext p
    simp_rw [←Complex.ofReal_mul]
    rw [←Complex.ofReal_sum,literal_phase,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
    apply prod_congr rfl
    intro m _
    push_cast
    congr 1
    ring
  rw [E]
  have T:=integral_fintype_prod_eq_prod
    (fun m:Mode M=>fun x:ℝ=>Complex.exp (Complex.I*(coeff α q m:ℂ)*(x:ℂ))) (μ:=fun _=>oscMeasure)
  rw [T]
  change (∏ m:Mode M,charOsc (coeff α q m))=_
  simp_rw [osc_char]
  rw [←Complex.ofReal_prod,←Real.exp_sum]
  congr 2
  rw [←sum_div,sum_neg_distrib,coeff_norm (M:=M) ha q,spreadWidth]
  ring

#print axioms momentum_ground_eq
#print axioms mode_quadrature
#print axioms literal_phase
#print axioms coeff_norm
#print axioms spread_characteristic
end AdS5CFT4.Perturbative.StringSpread
