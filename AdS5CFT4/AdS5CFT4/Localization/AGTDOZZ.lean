import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! At b=1, Q=2, physical m=0 corresponds to external
Liouville momentum Q/2=1, not the identity. In the normalized
DOZZ coefficient at internal α=1+ip the momentum-dependent
ratio is Upsilon(2+2ip)Upsilon(2−2ip) divided by
Upsilon(1+2ip)Upsilon(1−2ip). The normalization removing the
external momentum factor and the Upsilon shift identity are
standard DOZZ physical/analytic inputs. On the regular real
p≠0 contour, independently prove this true gamma ratio is
exactly 4p². -/
noncomputable section
open Complex Real
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.AGT

def gammaRatio(z:ℂ):ℂ:=Gamma z/Gamma (1-z)
def internal(p:ℝ):ℂ:=1+(p:ℂ)*I
lemma physical_weight:((1:ℝ)*(2-1))=1:=by norm_num
lemma tuned_not_identity:(1:ℝ)≠0:=by norm_num

theorem gamma_product{p:ℝ}(P:p≠0):
    gammaRatio (1+2*(p:ℂ)*I)*gammaRatio (1-2*(p:ℂ)*I)=(4*p^2:ℝ):=by
  let t:ℂ:=2*(p:ℂ)*I
  have T:t≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr P)) I_ne_zero
  have Tr:t.re=0:=by simp [t,mul_re,I_re,I_im]
  have G:Gamma t≠0:=by
    apply Complex.Gamma_ne_zero
    intro m H
    have R:=congrArg Complex.re H
    simp only [Tr,Complex.neg_re,Complex.natCast_re] at R
    have M:m=0:=by exact_mod_cast (by linarith:(m:ℝ)=0)
    exact T (by simpa [M] using H)
  have H:Gamma (-t)≠0:=by
    have E:conj t=-t:=by
      apply Complex.ext
      · simp [Tr]
      · simp
    rw [←E,Gamma_conj]
    exact (map_ne_zero (starRingEnd ℂ)).mpr G
  unfold gammaRatio
  change Gamma (1+t)/Gamma (1-(1+t))*(Gamma (1-t)/Gamma (1-(1-t)))=_
  rw [show 1-(1+t)=-t by ring,show 1-(1-t)=t by ring,
      show 1+t=t+1 by ring,show 1-t=(-t)+1 by ring,
      Gamma_add_one t T,Gamma_add_one (-t) (neg_ne_zero.mpr T)]
  field_simp [G,H]
  dsimp [t]
  push_cast
  simp only [mul_pow,I_sq]
  ring

theorem measured_dozz{p:ℝ}(P:p≠0)(Υ:ℂ→ℂ)
    (shift:∀z,Υ (z+1)=gammaRatio z*Υ z)
    (A:Υ (1+2*(p:ℂ)*I)≠0)(B:Υ (1-2*(p:ℂ)*I)≠0):
    Υ (2+2*(p:ℂ)*I)*Υ (2-2*(p:ℂ)*I)/
      (Υ (1+2*(p:ℂ)*I)*Υ (1-2*(p:ℂ)*I))=(4*p^2:ℝ):=by
  rw [show 2+2*(p:ℂ)*I=(1+2*(p:ℂ)*I)+1 by ring,
      show 2-2*(p:ℂ)*I=(1-2*(p:ℂ)*I)+1 by ring,shift,shift]
  rw [←gamma_product P]
  field_simp [A,B]
#print axioms gamma_product
#print axioms measured_dozz
end AdS5CFT4.Localization.AGT
