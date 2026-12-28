import AdS5CFT4.Localization.OneBoxFirstMoment
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Cubic local insertion in the one-box sector with independent
oscillatory sources. The equivariant Chern-character shift
a^3+(a-2i)^3-2(a-i)^3 is computed, not postulated as a linear source.
We use the LOWER conjugate convention of the actual fixed-point
residues (Eq.2.19 of arXiv:2209.06639 uses the upper convention).
Real source jets of the conjugate sector coincide after simultaneous
source reversal. The source normalization is the polynomial convention:
both explicit π powers from τ'_3 are stripped off. -/
noncomputable section
open MeasureTheory Finset Complex
namespace AdS5CFT4.Localization.OneBox

def cubicShift(b:ℝ):ℂ:=(b:ℂ)^3+((b:ℂ)-2*Complex.I)^3-2*((b:ℂ)-Complex.I)^3

theorem cubic_shift(b:ℝ):cubicShift b= -6*((b:ℂ)-Complex.I):=by
  unfold cubicShift
  ring_nf
  rw [Complex.I_sq,show Complex.I^3= -Complex.I by rw [pow_succ,Complex.I_sq];ring]
  ring

def cubicTrace{N:ℕ}(a:Fin N→ℝ):ℝ:=∑i:Fin N,(a i)^3

def phase(z:ℂ)(u:ℝ):ℂ:=Complex.exp (Complex.I*(u:ℂ)*z)

theorem phase_jet(z:ℂ)(u:ℝ):HasDerivAt (phase z) (Complex.I*z*phase z u) u:=by
  have H:=(((hasDerivAt_id' u).ofReal_comp.const_mul Complex.I).mul_const z).cexp
  unfold phase
  convert H using 1
  simp only [Complex.ofReal_one,mul_one]
  ring

@[simp] theorem phase_zero(z:ℂ):phase z 0=1:=by simp [phase]

def sourceFactor{N:ℕ}(a:Fin N→ℝ)(i:Fin N)(u v:ℝ):ℂ:=
  phase ((cubicTrace a:ℂ)-cubicShift (a i)) u * phase (cubicTrace a) v

theorem source_bound{N:ℕ}(a:Fin N→ℝ)(i:Fin N)(u v:ℝ):
    ‖sourceFactor a i u v‖=Real.exp (6*u):=by
  unfold sourceFactor phase
  rw [norm_mul,Complex.norm_exp,Complex.norm_exp,cubic_shift]
  simp [Complex.mul_re,Complex.mul_im,Complex.sub_im,Complex.add_im]
  ring_nf

def sourcedPoint{N:ℕ}(a:Fin N→ℝ)(m u v:ℝ):ℂ:=
  ∑i:Fin N,sourceFactor a i u v*
    EllipsoidInstantonCorner.fixedPoint a (singleton i) 1 1 (shifted m)

def sourceColour{N:ℕ}(a:Fin N→ℝ)(m u v:ℝ):ℂ:=
  ∑i:Fin N,sourceFactor a i u v*(∏j∈univ.erase i,ratio m (a j-a i))

theorem sourced_fixed_point{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(m u v:ℝ):
    sourcedPoint a m u v=-(m:ℂ)^2*sourceColour a m u v:=by
  unfold sourcedPoint sourceColour
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [fixedPoint_one a A]
  ring

theorem source_colour_smooth{N:ℕ}(a:Fin N→ℝ)(u v:ℝ):
    ContDiff ℝ 2 (fun m:ℝ↦(sourceColour a m u v).re):=by
  change ContDiff ℝ 2 (Complex.reCLM ∘ fun m:ℝ↦sourceColour a m u v)
  apply Complex.reCLM.contDiff.comp
  change ContDiff ℝ 2 (fun m:ℝ↦∑i:Fin N,sourceFactor a i u v*(∏j∈univ.erase i,
    ((((a j-a i:ℝ):ℂ)+Complex.I)^2-(Complex.ofRealCLM m)^2)/(((a j-a i:ℝ):ℂ)*(((a j-a i:ℝ):ℂ)+2*Complex.I))))
  fun_prop

def sourcedMassHessian{N:ℕ}(a:Fin N→ℝ)(u v:ℝ):ℝ:=
    -2*(∑i:Fin N,sourceFactor a i u v*colourTerm a i).re

theorem sourced_mass_actual{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(u v:ℝ):
    deriv (deriv (fun m:ℝ↦(sourcedPoint a m u v).re)) 0=sourcedMassHessian a u v:=by
  have E:(fun m:ℝ↦(sourcedPoint a m u v).re)=fun m↦ -m^2*(sourceColour a m u v).re:=by
    funext m
    rw [sourced_fixed_point a A]
    push_cast
    simp [Complex.mul_re,pow_two]
  rw [E,mass_hessian_formula _ (source_colour_smooth a u v)]
  rfl

theorem source_v_jet{N:ℕ}(a:Fin N→ℝ)(u v:ℝ):
    HasDerivAt (fun v↦sourcedMassHessian a u v)
      (-2*(∑i:Fin N,sourceFactor a i u v*colourTerm a i*(Complex.I*(cubicTrace a:ℂ))).re) v:=by
  have H:HasDerivAt (fun v↦∑i:Fin N,sourceFactor a i u v*colourTerm a i)
      (∑i:Fin N,sourceFactor a i u v*colourTerm a i*(Complex.I*(cubicTrace a:ℂ))) v:=by
    apply HasDerivAt.fun_sum
    intro i _
    have E:=(((phase_jet (cubicTrace a) v).const_mul
      (phase ((cubicTrace a:ℂ)-cubicShift (a i)) u)).mul_const (colourTerm a i))
    convert E using 1 <;> simp only [sourceFactor] <;>ring
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt v H).const_mul (-2)

theorem source_u_jet_at_zero{N:ℕ}(a:Fin N→ℝ):
    HasDerivAt (fun u:ℝ↦-2*(∑i:Fin N,sourceFactor a i u 0*colourTerm a i*(Complex.I*(cubicTrace a:ℂ))).re)
      (-2*(∑i:Fin N,-((cubicTrace a:ℂ)-cubicShift (a i))*(cubicTrace a:ℂ)*colourTerm a i).re) 0:=by
  have H:HasDerivAt
      (fun u:ℝ↦∑i:Fin N,sourceFactor a i u 0*colourTerm a i*(Complex.I*(cubicTrace a:ℂ)))
      (∑i:Fin N,-((cubicTrace a:ℂ)-cubicShift (a i))*(cubicTrace a:ℂ)*colourTerm a i) 0:=by
    apply HasDerivAt.fun_sum
    intro i _
    have E:=((((phase_jet ((cubicTrace a:ℂ)-cubicShift (a i)) 0).mul_const
      (phase (cubicTrace a) 0)).mul_const (colourTerm a i)).mul_const (Complex.I*(cubicTrace a:ℂ)))
    convert E using 1
    · funext y
      simp only [sourceFactor,phase_zero,mul_one]
    · simp only [phase_zero,mul_one]
      ring_nf
      rw [Complex.I_sq]
      ring
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 H).const_mul (-2)

def cubicMarkedHessian{N:ℕ}(a:Fin N→ℝ):ℝ:=12/Real.pi*firstMoment a

theorem cubic_mixed_local{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a):
    -(deriv (fun u:ℝ↦deriv (fun v:ℝ↦sourcedMassHessian a u v) 0) 0)=
       (cubicTrace a)^2*regularHessian a-cubicTrace a*cubicMarkedHessian a:=by
  have E:(fun u:ℝ↦deriv (fun v:ℝ↦sourcedMassHessian a u v) 0)=
      fun u:ℝ↦-2*(∑i:Fin N,sourceFactor a i u 0*colourTerm a i*(Complex.I*(cubicTrace a:ℂ))).re:=by
    funext u
    exact (source_v_jet a u 0).deriv
  rw [E,(source_u_jet_at_zero a).deriv]
  unfold cubicMarkedHessian regularHessian
  rw [first_moment_eq_marked a A,finite_colour_integral a A]
  have Col:(colour a 0).re=∑i:Fin N,(colourTerm a i).re:=by rw [colour,Complex.re_sum];rfl
  rw [Col]
  rw [show -(2/Real.pi)*(Real.pi*∑i:Fin N,(colourTerm a i).re)=
      -2*∑i:Fin N,(colourTerm a i).re by field_simp [Real.pi_ne_zero]]
  rw [show 12/Real.pi*(Real.pi*∑i:Fin N,(markedTerm a i).re)=
      12*∑i:Fin N,(markedTerm a i).re by field_simp [Real.pi_ne_zero]]
  simp only [cubic_shift,Complex.re_sum,markedTerm,mul_sum,←sum_neg_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp [Complex.mul_re,Complex.mul_im]
  ring

#print axioms cubic_shift
#print axioms sourced_mass_actual
#print axioms cubic_mixed_local
end AdS5CFT4.Localization.OneBox
