import AdS5CFT4.Perturbative.KonishiSOvPhysicalCutoff

/-! The two growing homogeneous large-rapidity terms in the literal
lowest bottom moment (m=n=0, zero-based), spin-two Konishi,
arXiv:2611.21843v1 Eq.(4),(7). The fundamental Q asymptotics
and gluing coefficients are the physical inputs; we isolate their
leading homogeneous monomials, not the exact QSC functions. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open Real Complex
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def spin2Power(Δ:ℝ)(i:Fin 4):ℝ:=![Δ/2-1,Δ/2,-Δ/2-1,-Δ/2] i
def glueIndex(i:Fin 4):Fin 4:=![2,3,0,1] i
def resonanceDim(p ε:ℝ):ℝ:=2*p+2+2*ε
def resonantZ(h u:ℝ):ℂ:=(u:ℂ)+Complex.I*(h:ℂ)
def radialSq(h u:ℝ):ℝ:=u^2+h^2
def leadingMonomial(Δ p:ℝ)(i j:Fin 4)(h u:ℝ):ℂ:=
  (resonantZ h u)^(↑(spin2Power Δ i-p-1):ℂ)*
    (conj (resonantZ h u))^(↑(spin2Power Δ (glueIndex j)-p-2):ℂ)

theorem source_growing_exponents(p ε:ℝ):
    spin2Power (resonanceDim p ε) 1-p-1=ε ∧
    spin2Power (resonanceDim p ε) (glueIndex 2)-p-2=ε-2 ∧
    spin2Power (resonanceDim p ε) 0-p-1=ε-1 ∧
    spin2Power (resonanceDim p ε) (glueIndex 3)-p-2=ε-1:=by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [spin2Power,glueIndex,resonanceDim] <;> ring

theorem source_decaying_exponents(p ε:ℝ):
    spin2Power (resonanceDim p ε) 3-p-1= -2*p-2-ε ∧
    spin2Power (resonanceDim p ε) (glueIndex 0)-p-2= -2*p-4-ε ∧
    spin2Power (resonanceDim p ε) 2-p-1= -2*p-3-ε ∧
    spin2Power (resonanceDim p ε) (glueIndex 1)-p-2= -2*p-3-ε:=by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [spin2Power,glueIndex,resonanceDim] <;> ring

theorem radial_pos{h:ℝ}(H:0<h)(u:ℝ):0<radialSq h u:=by unfold radialSq;positivity

theorem shifted_normSq(h u:ℝ):‖resonantZ h u‖^2=radialSq h u:=by
  rw [←Complex.normSq_eq_norm_sq]
  simp [resonantZ,radialSq,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,pow_two]

theorem shifted_ne_zero{h:ℝ}(H:0<h)(u:ℝ):resonantZ h u≠0:=by
  intro E
  have L:=congrArg Complex.im E
  simp [resonantZ,Complex.add_im,Complex.mul_im] at L
  linarith

theorem shifted_arg_ne_pi{h:ℝ}(H:0<h)(u:ℝ):(resonantZ h u).arg≠π:=by
  intro E
  have L:=(Complex.arg_eq_pi_iff.mp E).2
  simp [resonantZ,Complex.add_im,Complex.mul_im] at L
  linarith

theorem paired_shift_power{h:ℝ}(H:0<h)(u r:ℝ):
    (resonantZ h u)^(r:ℂ)*(conj (resonantZ h u))^(r:ℂ)=((radialSq h u)^r:ℝ):=by
  let z:=resonantZ h u
  rw [Complex.conj_cpow _ _ (shifted_arg_ne_pi H u)]
  simp only [Complex.conj_ofReal,Complex.mul_conj',Complex.norm_cpow_real]
  have E: (‖z‖^r)^2=(radialSq h u)^r:=by
    rw [←shifted_normSq h u]
    change (‖z‖^r)^2=(‖z‖^2)^r
    rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg z),←Real.rpow_natCast (x:=‖z‖),
      ←Real.rpow_mul (norm_nonneg z)]
    congr 1;ring
  exact_mod_cast E

theorem physical_growth_pair(p ε:ℝ){h:ℝ}(H:0<h)(u:ℝ):
    leadingMonomial (resonanceDim p ε) p 1 2 h u=
      (resonantZ h u)^2*((radialSq h u)^(ε-2):ℝ) ∧
    leadingMonomial (resonanceDim p ε) p 0 3 h u=((radialSq h u)^(ε-1):ℝ):=by
  obtain ⟨A,B,C,D⟩:=source_growing_exponents p ε
  unfold leadingMonomial
  rw [A,B,C,D]
  refine ⟨?_,paired_shift_power H u _⟩
  let z:=resonantZ h u
  have Z:z≠0:=shifted_ne_zero H u
  have E:z^(ε:ℂ)=z^((ε-2:ℝ):ℂ)*z^2:=by
    rw [show (ε:ℂ)=((ε-2:ℝ):ℂ)+2 by push_cast;ring,Complex.cpow_add _ _ Z]
    norm_num
  change z^(ε:ℂ)*(conj z)^((ε-2:ℝ):ℂ)=_
  rw [E]
  calc
    _=z^2*(z^((ε-2:ℝ):ℂ)*(conj z)^((ε-2:ℝ):ℂ)):=by ring
    _=_:=by rw [paired_shift_power H u (ε-2)]

#print axioms source_growing_exponents
#print axioms physical_growth_pair
end AdS5CFT4.Perturbative.KonishiSOv
