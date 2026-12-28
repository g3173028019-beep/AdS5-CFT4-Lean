import AdS5CFT4.Perturbative.NearBMNFiniteBoxHomogeneous
import AdS5CFT4.Perturbative.NarainCircleMomentum

/-! Literal finite-circle normalized traveling waves and the
measured two-mode normal-ordering projection. For distinct
opposite nonzero momenta the only surviving occupation symbol
is the four-source marked coefficient times all four mode
normalizations; no infinite-line LSZ factor is substituted. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN.FiniteBox
open Complex Finset MvPolynomial MeasureTheory
open AdS5CFT4.Protected.Gaussian AdS5CFT4.Perturbative.BargmannTransport PPWave

def normalWeighted(P:Poly)(amp:Fin 4→ℂ):Fock:=
  ∑ d∈P.support,C (P.coeff d*(∏ i:Fin 4,amp i^(d i)))*normalMonomial d

theorem weighted_expectation(P:Poly)(amp:Fin 4→ℂ)(H:∀d∈P.support,quarticLabel d):
    inner pairVector (normalWeighted P amp)=readout P*(∏i:Fin 4,amp i):=by
  unfold normalWeighted readout
  rw [inner_sum_right]
  have E(d:Fin 4→₀ℕ)(hd:d∈P.support):
      inner pairVector (C (P.coeff d*(∏i:Fin 4,amp i^(d i)))*normalMonomial d)=
        if d=marked then P.coeff marked*(∏i:Fin 4,amp i) else 0:=by
    rw [pairRead,coeff_C_mul,←pairRead,normal_read d (H d hd)]
    by_cases he:d=marked
    · subst d
      simp [marked_apply]
    · simp [he]
  rw [Finset.sum_congr rfl E,Finset.sum_ite_eq']
  have T:marked=AdS5CFT4.Localization.DefectQuarticSource.target:=by
    ext i
    fin_cases i <;>simp [marked,AdS5CFT4.Localization.DefectQuarticSource.target]
  rw [←T]
  by_cases K:marked∈P.support
  · simp [K]
  · simp [K,MvPolynomial.notMem_support_iff.mp K]

def modeC(w L:ℝ):ℝ:=1/Real.sqrt (2*w*L)
def modeWave(w L p σ:ℝ):ℂ:=(modeC w L:ℂ)*cexp (I*(p:ℂ)*(σ:ℂ))
def boxMomentum(L:ℝ)(n:ℤ):ℝ:=2*Real.pi*(n:ℝ)/L

theorem mode_periodic {L:ℝ}(hL:0<L)(w:ℝ)(n:ℤ):
    Function.Periodic (modeWave w L (boxMomentum L n)) L:=by
  intro x
  unfold modeWave boxMomentum
  push_cast
  rw [mul_add,Complex.exp_add]
  have E:I*(2*Real.pi*(n:ℂ)/(L:ℂ))*(L:ℂ)=(n:ℂ)*(2*Real.pi*I):=by
    field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne'] <;> ring
  rw [E,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem mode_norm {w L:ℝ}(hw:0<w)(hL:0<L)(p σ:ℝ):
    ‖modeWave w L p σ‖^2=1/(2*w*L):=by
  have Cpos:0<modeC w L:=by unfold modeC;positivity
  unfold modeWave
  rw [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Cpos]
  simp [Complex.mul_re,Complex.mul_im,modeC,div_pow,Real.sq_sqrt (by positivity:0≤2*w*L)]

theorem measured_KG_norm {w L:ℝ}(hw:0<w)(hL:0<L)(p:ℝ):
    2*w*(∫σ in (0:ℝ)..L,‖modeWave w L p σ‖^2)=1:=by
  simp_rw [mode_norm hw hL]
  simp
  field_simp [hw.ne',hL.ne']

def amp4(w L p σ:ℝ)(i:Fin 4):ℂ:=
  modeWave w L (if i=0∨i=3 then p else -p) σ

theorem pair_phase(w L p σ:ℝ):modeWave w L p σ*modeWave w L (-p) σ=(modeC w L:ℂ)^2:=by
  unfold modeWave
  push_cast
  rw [show I*(-(p:ℂ))*(σ:ℂ)= -(I*(p:ℂ)*(σ:ℂ)) by ring,Complex.exp_neg]
  field_simp [Complex.exp_ne_zero] <;> ring

theorem four_mode_factor {w L:ℝ}(hw:0<w)(hL:0<L)(p σ:ℝ):
    (∏ i:Fin 4,amp4 w L p σ i)=((1/(4*w^2*L^2):ℝ):ℂ):=by
  simp [amp4,Fin.prod_univ_succ]
  rw [show modeWave w L p σ*(modeWave w L (-p) σ*(modeWave w L (-p) σ*modeWave w L p σ))=
    (modeWave w L p σ*modeWave w L (-p) σ)^2 by ring,pair_phase]
  rw [←pow_mul]
  have T:(modeC w L)^4=1/(4*w^2*L^2):=by
    unfold modeC
    rw [div_pow,one_pow,show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity:0≤2*w*L)]
    ring
  rw [show (2:ℕ)*2=4 by decide]
  have C:=congrArg Complex.ofReal T
  push_cast at C
  rw [C]
  ring

#print axioms weighted_expectation
#print axioms measured_KG_norm
#print axioms four_mode_factor
end AdS5CFT4.Perturbative.NearBMN.FiniteBox
