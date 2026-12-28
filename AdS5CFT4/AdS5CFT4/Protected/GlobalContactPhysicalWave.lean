import AdS5CFT4.Protected.GlobalContactNullRaise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! Actual global AdS5 ambient coordinates and scalar wave
readout. Integer Δ>0 gives the physical KK powers. The
normalizable radial n=0 KG mode and harmonic angular condition
are independent historical bulk inputs, not guessed from the
vanishing contact calculation. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalContactSpin
open Complex Finset Real
def point(t r:ℝ)(s:Fin 4→ℝ):Ambient:=
 (Complex.exp (I*(t:ℂ))/(Real.cos r:ℂ),Complex.exp (-I*(t:ℂ))/(Real.cos r:ℂ),
  fun i=>(Real.sin r:ℂ)/(Real.cos r:ℂ)*(s i:ℂ))
def castS(s:Fin 4→ℝ):Vec:=fun i=>(s i:ℂ)

theorem point_original(t r:ℝ)(s:Fin 4→ℝ)(hr:0<Real.cos r)(hs:∑i:Fin 4,s i^2=1):
 hyper (point t r s)=1:=by
 unfold hyper point
 have E:(∑i:Fin 4,(s i:ℂ)^2)=1:=by exact_mod_cast hs
 have D:(Real.cos r:ℂ)≠0:=by exact_mod_cast hr.ne'
 have A:Complex.exp (I*(t:ℂ))*Complex.exp (-I*(t:ℂ))=1:=by
   rw [←Complex.exp_add,show I*(t:ℂ)+ -I*(t:ℂ)=0 by ring,Complex.exp_zero]
 have B:bil (fun i=>(Real.sin r:ℂ)/(Real.cos r:ℂ)*(s i:ℂ))
    (fun i=>(Real.sin r:ℂ)/(Real.cos r:ℂ)*(s i:ℂ))=
    ((Real.sin r:ℂ)/(Real.cos r:ℂ))^2:=by
   unfold bil
   calc _=∑i:Fin 4,((Real.sin r:ℂ)/(Real.cos r:ℂ))^2*(s i:ℂ)^2:=by
          apply sum_congr rfl;intro i _;ring
        _=_:=by rw [←mul_sum,E,mul_one]
 rw [B,div_mul_div_comm,A]
 field_simp [D]
 exact_mod_cast (by linarith [Real.sin_sq_add_cos_sq r]:
     1-Real.sin r^2=Real.cos r^2)

lemma point_nonzero(t r:ℝ)(s:Fin 4→ℝ)(hr:0<Real.cos r):(point t r s).1≠0:=
 div_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast hr.ne')

lemma point_projection(v:Vec)(t r:ℝ)(s:Fin 4→ℝ):
 bil v (point t r s).2.2=((Real.sin r:ℂ)/(Real.cos r:ℂ))*bil v (castS s):=by
 unfold point bil castS
 rw [mul_sum]
 apply sum_congr rfl;intro i _;ring

lemma inverse_U(t r:ℝ)(s:Fin 4→ℝ):
 ((point t r s).1)⁻¹=(Real.cos r:ℂ)*Complex.exp (-I*(t:ℂ)):=by
 unfold point
 rw [inv_div,div_eq_mul_inv,←Complex.exp_neg,neg_mul]

/-- Exact actual ambient raising wave in the physical global
chart: frequency d+j, angle (v·s)^j, radial sin^j cos^d. -/
theorem actual_wave_profile(d j:ℕ)(v:Vec)(t r:ℝ)(s:Fin 4→ℝ)(hr:0<Real.cos r):
 wave d j v (point t r s)=
 (2:ℂ)^j*rise d j*(bil v (castS s))^j*
 (Real.sin r:ℂ)^j*(Real.cos r:ℂ)^d*Complex.exp (-I*((d+j:ℕ):ℂ)*(t:ℂ)):=by
 rw [wave,point_projection,mul_pow,←inv_pow,inverse_U,mul_pow,pow_add (Real.cos r:ℂ) d j]
 have J:Complex.exp (-I*(t:ℂ))^(d+j)=Complex.exp (-I*((d+j:ℕ):ℂ)*(t:ℂ)):=by
   rw [←Complex.exp_nat_mul]
   congr 1;ring
 rw [J,div_pow]
 field_simp [show (Real.cos r:ℂ)≠0 by exact_mod_cast hr.ne'] <;>ring

#print axioms point_original
#print axioms point_nonzero
#print axioms actual_wave_profile
end AdS5CFT4.Protected.GlobalContactSpin
