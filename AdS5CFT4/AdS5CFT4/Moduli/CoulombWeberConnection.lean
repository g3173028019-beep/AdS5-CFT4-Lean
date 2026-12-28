import AdS5CFT4.Moduli.CoulombWeberNormalization
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Selected U(a,z) exact connection identity from NIST DLMF
12.2.19 (lower signs), with the usual conjugate branch. These
are explicit special-function inputs. The actual Bogoliubov
coefficients and their phase/magnitude are derived below. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombWeber
open Real Complex
open scoped Topology ComplexConjugate

def beta(v m2:ℝ):ℂ:=-Complex.I*Complex.exp ((-Real.pi*kappa v m2:ℝ):ℂ)
def alpha(v m2:ℝ):ℂ:=
  (Real.sqrt (2*Real.pi):ℂ)/Complex.Gamma (1/2-par v m2)*
    Complex.exp (((-Real.pi*kappa v m2/2:ℝ):ℂ)+Complex.I*((Real.pi/4:ℝ):ℂ))

def sourceBeta(v m2:ℝ):ℂ:=-Complex.I*Complex.exp (-Complex.I*(Real.pi:ℂ)*(-par v m2))
def sourceAlpha(v m2:ℝ):ℂ:=
  (Real.sqrt (2*Real.pi):ℂ)/Complex.Gamma (1/2+(-par v m2))*
    Complex.exp (-Complex.I*(Real.pi:ℂ)*((-par v m2)/2-1/4))

structure Branches(v m2:ℝ) where
  outW:Weber (par v m2)
  conjugateW:Weber (-par v m2)
  conjugacy:∀z,conjugateW.U (conj z)=conj (outW.U z)
  sourceConnection:∀z,conjugateW.U z=
    sourceBeta v m2*conjugateW.U (-z)+sourceAlpha v m2*outW.U (-Complex.I*z)

theorem actual_source_beta(v m2:ℝ):sourceBeta v m2=beta v m2:=by
  unfold sourceBeta beta par
  congr 1
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem actual_source_alpha(v m2:ℝ):sourceAlpha v m2=alpha v m2:=by
  unfold sourceAlpha alpha
  rw [←sub_eq_add_neg]
  congr 1
  congr 1
  unfold par
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem actual_char_neg(v t:ℝ):charZ v (-t)= -charZ v t:=by unfold charZ;push_cast;ring

theorem actual_mode_connection {v:ℝ}(vp:0<v)(m2:ℝ)(F:Branches v m2)(t:ℝ):
    (reverseConj (outMode vp m2 F.outW)).Y t=
      alpha v m2*(outMode vp m2 F.outW).Y t+
      beta v m2*conj ((outMode vp m2 F.outW).Y t):=by
  change conj ((normFactor v m2:ℂ)*F.outW.U (charZ v (-t)))=_
  rw [map_mul,Complex.conj_ofReal,←F.conjugacy,actual_char_neg,map_neg,F.sourceConnection,
    actual_source_beta,actual_source_alpha]
  have J:-Complex.I*(-conj (charZ v t))=charZ v t:=by
    rw [neg_conj_char,neg_mul,←mul_assoc,←pow_two,Complex.I_sq]
    ring
  rw [J,neg_neg,F.conjugacy]
  change _=alpha v m2*((normFactor v m2:ℂ)*F.outW.U (charZ v t))+
      beta v m2*conj ((normFactor v m2:ℂ)*F.outW.U (charZ v t))
  rw [map_mul,Complex.conj_ofReal]
  ring

theorem beta_normSq(v m2:ℝ):Complex.normSq (beta v m2)=Real.exp (-2*Real.pi*kappa v m2):=by
  unfold beta
  rw [Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_I,one_mul,←Complex.sq_norm,
    Complex.norm_exp,Complex.ofReal_re,pow_two,←Real.exp_add]
  congr 1
  ring

theorem actual_selected_particle_coefficient {v:ℝ}(vp:0<v)(m2:ℝ):
    Complex.normSq (beta v m2)=Real.exp (-Real.pi*m2/v):=by
  rw [beta_normSq]
  unfold kappa
  congr 1
  field_simp [vp.ne'] <;>ring

theorem gamma_half_norm(k:ℝ):
    Complex.normSq (Complex.Gamma (1/2-Complex.I*(k:ℂ)))=Real.pi/Real.cosh (Real.pi*k):=by
  let z:ℂ:=1/2-Complex.I*(k:ℂ)
  have C:conj z=1-z:=by
    unfold z
    rw [map_sub,map_div₀,map_one,map_ofNat,map_mul,Complex.conj_I,Complex.conj_ofReal]
    ring
  have S:Complex.sin ((Real.pi:ℂ)*z)=(Real.cosh (Real.pi*k):ℂ):=by
    unfold z
    rw [show (Real.pi:ℂ)*(1/2-Complex.I*(k:ℂ))=(Real.pi:ℂ)/2-((Real.pi*k:ℝ):ℂ)*Complex.I by push_cast;ring,
      Complex.sin_pi_div_two_sub,Complex.cos_mul_I]
    push_cast
    rfl
  have G:=Complex.Gamma_mul_Gamma_one_sub z
  rw [←C,Complex.Gamma_conj,S] at G
  rw [mul_comm (Complex.Gamma z),←Complex.normSq_eq_conj_mul_self] at G
  have H:=congrArg Complex.re G
  change Complex.normSq (Complex.Gamma z)=_ 
  simpa only [Complex.ofReal_re,←Complex.ofReal_div] using H

#print axioms actual_mode_connection
#print axioms gamma_half_norm
#print axioms actual_selected_particle_coefficient
end AdS5CFT4.Moduli.CoulombWeber
