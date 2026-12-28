import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic
/-! Actual relativistic scalar phase in the strong GKP O(6)
regime (1306.1741 Eq.126). Source supplies the scalar Γ ratio,
and suppression of physical homogeneous density corrections
at fixed rapidity is a separate physical input. Here prove
the ratio's real-axis unitarity and meromorphic crossing using
the actual Γ recurrence, with reciprocal Γ rather than
singular unreduced denominators. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Holes
open Complex

def invG(w:ℂ):ℂ:=(Gamma w)⁻¹

def numerator(w:ℂ):ℂ:=
  Gamma (1+w)*Gamma (1/2-w)*Gamma (3/4+w)*Gamma (1/4-w)

def denominator(w:ℂ):ℂ:=
  Gamma (1-w)*Gamma (1/2+w)*Gamma (3/4-w)*Gamma (1/4+w)

def scalarX(w:ℂ):ℂ:= -numerator w/denominator w
def wCoord(z:ℂ):ℂ:=I*z/4
def strongScalar(z:ℂ):ℂ:=scalarX (wCoord z)

theorem denominator_neg(w:ℂ):denominator (-w)=numerator w:=by
  unfold denominator numerator
  simp only [neg_neg,←sub_eq_add_neg,sub_neg_eq_add]

theorem numerator_neg(w:ℂ):numerator (-w)=denominator w:=by
  unfold denominator numerator
  simp only [neg_neg,←sub_eq_add_neg,sub_neg_eq_add]

theorem factors_nonzero(w:ℂ)(W:w.re=0):numerator w≠0 ∧ denominator w≠0:=by
  have h1:Gamma (1+w)≠0:=Gamma_ne_zero_of_re_pos (by simp [W])
  have h2:Gamma (1/2-w)≠0:=Gamma_ne_zero_of_re_pos (by norm_num [W])
  have h3:Gamma (3/4+w)≠0:=Gamma_ne_zero_of_re_pos (by norm_num [W])
  have h4:Gamma (1/4-w)≠0:=Gamma_ne_zero_of_re_pos (by norm_num [W])
  have h5:Gamma (1-w)≠0:=Gamma_ne_zero_of_re_pos (by simp [W])
  have h6:Gamma (1/2+w)≠0:=Gamma_ne_zero_of_re_pos (by norm_num [W])
  have h7:Gamma (3/4-w)≠0:=Gamma_ne_zero_of_re_pos (by norm_num [W])
  have h8:Gamma (1/4+w)≠0:=Gamma_ne_zero_of_re_pos (by norm_num [W])
  exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4,
    mul_ne_zero (mul_ne_zero (mul_ne_zero h5 h6) h7) h8⟩

theorem scalar_unitarity(w:ℂ)(W:w.re=0):scalarX w*scalarX (-w)=1:=by
  obtain ⟨A,B⟩:=factors_nonzero w W
  unfold scalarX
  rw [numerator_neg,denominator_neg]
  field_simp [A,B] <;> ring

theorem wCoord_real(z:ℝ):(wCoord z).re=0:=by simp [wCoord,Complex.mul_re,Complex.div_ofNat_re]

theorem strong_unitarity(z:ℝ):strongScalar z*strongScalar (-z)=1:=by
  unfold strongScalar
  rw [show wCoord (- (z:ℂ))= -wCoord z by unfold wCoord;ring]
  exact scalar_unitarity _ (wCoord_real z)

theorem inverse_shift(w:ℂ)(W:w≠0):invG (w+1)=invG w/w:=by
  unfold invG
  rw [Gamma_add_one _ W,mul_inv]
  ring

theorem inverse_rec(w:ℂ):invG w=w*invG (w+1):=
  one_div_Gamma_eq_self_mul_one_div_Gamma_add_one w

theorem scalar_inverse_form(w:ℂ):
    scalarX w= -numerator w*invG (1-w)*invG (1/2+w)*invG (3/4-w)*invG (1/4+w):=by
  unfold scalarX denominator invG
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem crossingX(w:ℂ)(W:w.re=0):
    scalarX (-1/2-w)=w/(w+1/2)*scalarX w:=by
  have A:w+1/2≠0:=by intro E;have H:=congrArg Complex.re E;norm_num [W] at H
  have B:w+1/4≠0:=by intro E;have H:=congrArg Complex.re E;norm_num [W] at H
  rw [scalar_inverse_form,scalar_inverse_form]
  have E1:numerator (-1/2-w)=numerator w:=by
    unfold numerator
    rw [show 1+(-1/2-w)=1/2-w by ring,show 1/2-(-1/2-w)=1+w by ring,
      show 3/4+(-1/2-w)=1/4-w by ring,show 1/4-(-1/2-w)=3/4+w by ring]
    ring
  rw [E1,show 1-(-1/2-w)=1/2+w+1 by ring,show 1/2+(-1/2-w)= -w by ring,
    show 3/4-(-1/2-w)=1/4+w+1 by ring,
    show 1/4+(-1/2-w)= -(1/4+w) by ring]
  rw [inverse_shift _ (by rwa [add_comm]),inverse_shift _ (by rwa [add_comm])]
  rw [inverse_rec (-w),inverse_rec (-(1/4+w))]
  rw [show -w+1=1-w by ring,show -(1/4+w)+1=3/4-w by ring]
  have A':(1/2:ℂ)+w≠0:=by rwa [add_comm]
  have B':(1/4:ℂ)+w≠0:=by rwa [add_comm]
  have C:((-w)*(-(1/4+w)))/((1/2+w)*(1/4+w))=w/(w+1/2):=by
    rw [show (-w)*(-(1/4+w))=w*(1/4+w) by ring,mul_div_mul_right _ _ B',add_comm (1/2:ℂ) w]
  calc
    _=(((-w)*(-(1/4+w)))/((1/2+w)*(1/4+w)))*
        (-numerator w*invG (1-w)*invG (1/2+w)*invG (3/4-w)*invG (1/4+w)):=by
      simp only [div_eq_mul_inv,mul_inv_rev];ring
    _=_:=by rw [C]

theorem strong_crossing(z:ℝ):
    strongScalar (2*I-z)=(z:ℂ)/((z:ℂ)-2*I)*strongScalar z:=by
  unfold strongScalar
  have E:wCoord (2*I-z)= -1/2-wCoord z:=by unfold wCoord;ring_nf;rw [Complex.I_sq];ring
  rw [E,crossingX _ (wCoord_real z)]
  have A:(wCoord z+1/2)≠0:=by
    intro H; have J:=congrArg Complex.re H;norm_num [wCoord_real z] at J
  have B:((z:ℂ)-2*I)≠0:=by
    intro H;have J:=congrArg Complex.im H;norm_num at J
  have C:wCoord z+1/2=I/4*((z:ℂ)-2*I):=by
    unfold wCoord
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [C]
  unfold wCoord
  field_simp [B,Complex.I_ne_zero] <;> ring

#print axioms strong_unitarity
#print axioms strong_crossing
end AdS5CFT4.Perturbative.O6Holes
