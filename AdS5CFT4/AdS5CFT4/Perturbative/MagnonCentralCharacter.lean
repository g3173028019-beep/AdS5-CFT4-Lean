import AdS5CFT4.Perturbative.MagnonBraiding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Solving the residual central charge and constructing unitary short states

An elastic permutation intertwiner can exist only if the two central
characters computed on the tensor product agree in either order. Solving
that condition fixes the complete momentum dependence, not the coupling
scale g or a dressing phase. Conversely a concrete unitary fundamental
module exists for every momentum, including the zero character. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep
open Real Complex
open scoped ComplexConjugate
def phase (p : ℝ) : ℂ:=Complex.exp ((p:ℂ)*Complex.I)
def charge (g p : ℝ) : ℂ:=(g:ℂ)*(1-phase p)
def energy (g p : ℝ) :=Real.sqrt (1+16*g^2*Real.sin (p/2)^2)

theorem phase_add (p q : ℝ) : phase (p+q)=phase p*phase q:=by simp only [phase,Complex.ofReal_add,add_mul,Complex.exp_add]
theorem marker (p : ℝ) : phase (p/2)^2=phase p:=by rw [sq,←phase_add];congr 1;ring
theorem negative_marker (p : ℝ) : phase (-p)=(phase p)⁻¹:=by unfold phase;rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg]
theorem phase_pi : phase Real.pi= -1:=by simp [phase,Complex.exp_mul_I]
theorem character_from_exchange (P : ℝ→ℂ) (exchange : ∀p q,P p+phase p*P q=P q+phase q*P p) (p : ℝ) :
    P p=P Real.pi/2*(1-phase p):=by
  have H:=exchange p Real.pi;rw [phase_pi] at H;linear_combination H/2

theorem closed_word (g : ℝ) (ps : List ℝ) :
    ps.foldr (fun p v=>charge g p+phase p*v) 0=(g:ℂ)*(1-phase ps.sum):=by
  induction ps with
  | nil=>simp [phase]
  | cons p ps ih=>rw [List.foldr_cons,ih,List.sum_cons,phase_add,charge];ring

theorem charge_norm (g p : ℝ) : Complex.normSq (charge g p)=4*g^2*Real.sin (p/2)^2:=by
  have H : 1-Real.cos p=2*Real.sin (p/2)^2:=by
    rw [show p=2*(p/2) by ring] at ⊢
    rw [Real.cos_two_mul];simp only [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ)≠0)]
    linarith [Real.sin_sq_add_cos_sq (p/2)]
  have J : (charge g p).re=g*(1-Real.cos p) ∧ (charge g p).im= -g*Real.sin p:=by
    simp only [charge,phase,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos]
    simp [Complex.mul_re,Complex.mul_im,Complex.sin_ofReal_re,Complex.cos_ofReal_re]
  rw [Complex.normSq_apply,J.1,J.2]
  linear_combination g^2*(Real.sin_sq_add_cos_sq p)+2*g^2*H

theorem energy_pos (g p : ℝ) : 0<energy g p:=by unfold energy;positivity
theorem energy_sq (g p : ℝ) : energy g p^2=1+4*Complex.normSq (charge g p):=by
  rw [energy,Real.sq_sqrt (by positivity),charge_norm];ring

def aa (g p : ℝ) :=Real.sqrt ((energy g p+1)/2)
def bb (g p : ℝ) :=charge g p/(aa g p : ℂ)
theorem realization (g p : ℝ) :
    let a:ℂ:=aa g p;let b:=bb g p
    a*conj a-b*conj b=1 ∧ a*b=charge g p ∧ conj b*conj a=conj (charge g p) ∧
    a*conj a+b*conj b=(energy g p:ℂ):=by
  let e:=energy g p;let x:=aa g p;let y:=charge g p
  have E : 0<e:=energy_pos _ _
  have X : x^2=(e+1)/2:=Real.sq_sqrt (by positivity)
  have N : x≠0:=by dsimp [x,aa];exact (Real.sqrt_pos.mpr (by linarith [energy_pos g p])).ne'
  have NZ : (x:ℂ)≠0:=by exact_mod_cast N
  have H : e^2=1+4*normSq y:=energy_sq g p
  have J : normSq y/x^2=(e-1)/2:=by
    apply (div_eq_iff (pow_ne_zero 2 N)).2;rw [X];nlinarith
  have K : y/(x:ℂ)*conj (y/(x:ℂ))=(normSq y/x^2:ℝ):=by
    rw [map_div₀,Complex.conj_ofReal,div_mul_div_comm,Complex.mul_conj];push_cast;rw [sq]
  change (x:ℂ)*conj (x:ℂ)-y/x*conj (y/x)=1 ∧ (x:ℂ)*(y/x)=y ∧ conj (y/x)*conj (x:ℂ)=conj y ∧
    (x:ℂ)*conj (x:ℂ)+y/x*conj (y/x)=(e:ℂ)
  rw [K,J,Complex.conj_ofReal,←Complex.ofReal_mul x x,←sq,X]
  refine ⟨?_,?_,?_,?_⟩
  · push_cast;ring
  · field_simp
  · rw [map_div₀,Complex.conj_ofReal,div_mul_cancel₀ _ NZ]
  · push_cast;ring

/-- Unitarity selects the positive root of the actual short anticommutators. -/
theorem short_energy {a b : ℂ} {g p : ℝ} (unit : a*conj a-b*conj b=1) (momentum : a*b=charge g p) :
    normSq a+normSq b=energy g p:=by
  have H:=shortening a b (conj b) (conj a) unit
  have K : conj b*conj a=conj (a*b):=by rw [map_mul];ring
  rw [K,momentum,Complex.mul_conj,Complex.mul_conj,Complex.mul_conj] at H
  have E : ((normSq a+normSq b)/2)^2-normSq (charge g p)=1/4:=by
    apply Complex.ofReal_injective;push_cast;exact H
  have S:=energy_sq g p
  nlinarith [energy_pos g p,normSq_nonneg a,normSq_nonneg b]
end AdS5CFT4.Perturbative.MagnonRep
#print axioms AdS5CFT4.Perturbative.MagnonRep.realization
#print axioms AdS5CFT4.Perturbative.MagnonRep.short_energy
