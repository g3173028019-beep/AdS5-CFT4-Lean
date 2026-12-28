import AdS5CFT4.SUSY.HahnResidue
import AdS5CFT4.SUSY.PositiveMellinPowers
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # External double pole and its physical log U term
This is the local Laurent coefficient of the original 2222 inverse
Mellin integrand. We do not infer a global contour displacement of the
full nonperturbative correlator from this local computation. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.Hahn
open StrongIntegrated Schwinger BetaContour

def gammaCore (M:Amp)(q p:ℂ):=(Complex.Gamma (2-p)*Complex.Gamma (2-q)*Complex.Gamma (p+q))^2*M p q (2-p-q)
def regCore (M:Amp)(q p:ℂ):=(Complex.Gamma (3-p)*Complex.Gamma (2-q)*Complex.Gamma (p+q))^2*M p q (2-p-q)
def mulU (U:ℝ)(M:Amp)(q p:ℂ):=powc U p*(p-2)^2*gammaCore M q p

theorem remove_pole (M:Amp)(q p:ℂ)(h:p≠2):(p-2)^2*gammaCore M q p=regCore M q p:=by
  have n:2-p≠0:=sub_ne_zero.mpr h.symm
  unfold gammaCore regCore;rw [show 3-p=(2-p)+1 by ring,Complex.Gamma_add_one _ n];ring

theorem value_at (M:Amp)(t:ℝ):regCore M (freq t) 2=(pair 2 2 t)^2*M 2 (freq t) (-freq t):=by
  unfold regCore;rw [show (3:ℂ)-2=1 by norm_num,Complex.Gamma_one,one_mul,sub_self,zero_sub];unfold pair;push_cast;ring

theorem gamma_diff {z:ℂ}(h:0<z.re):DifferentiableAt ℂ Complex.Gamma z:=by
  apply Complex.differentiableAt_Gamma;intro n H;rw [H] at h;simp at h;exact (not_lt_of_ge (Nat.cast_nonneg (α:=ℝ) n)) h

theorem reg_diff {M:Amp}(t:ℝ)(h:DifferentiableAt ℂ (fun p↦M p (freq t) (2-p-freq t)) 2):
    DifferentiableAt ℂ (regCore M (freq t)) 2:=by
  have A:DifferentiableAt ℂ (fun p:ℂ↦Complex.Gamma (3-p)) 2:=
    DifferentiableAt.comp (f:=fun p:ℂ↦3-p) 2 (gamma_diff (by norm_num)) (by fun_prop)
  have B:DifferentiableAt ℂ (fun p:ℂ↦Complex.Gamma (p+freq t)) 2:=
    DifferentiableAt.comp (f:=fun p:ℂ↦p+freq t) 2 (gamma_diff (by norm_num [freq])) (by fun_prop)
  exact (((A.mul_const _).mul B).pow 2).mul h

theorem pow2 {u:ℝ}(U:0<u):powc u 2=(u:ℂ)^2:=by
  rw [show (2:ℂ)=1+1 by norm_num,pc_add,pc_one U];ring

theorem residue {M:Amp}(t:ℝ){u:ℝ}(U:0<u)(h:DifferentiableAt ℂ (fun p↦M p (freq t) (2-p-freq t)) 2):
    deriv (fun p↦powc u p*regCore M (freq t) p) 2 =
      (u:ℂ)^2*(log u:ℂ)*(pair 2 2 t)^2*M 2 (freq t) (-freq t)+(u:ℂ)^2*deriv (regCore M (freq t)) 2:=by
  have D:HasDerivAt (powc u) (powc u 2*(log u:ℂ)) 2:=by
    unfold powc
    convert (((hasDerivAt_id' (2:ℂ)).const_mul (log u:ℂ)).cexp) using 1 <;> first | rfl | simp | ring
  have K:=(D.fun_mul (reg_diff t h).hasDerivAt).deriv
  rw [K,pow2 U,value_at];ring

theorem punctured_germ (M:Amp)(t u:ℝ):mulU u M (freq t)=ᶠ[𝓝[≠] (2:ℂ)] (fun p↦powc u p*regCore M (freq t) p):=by
  filter_upwards [self_mem_nhdsWithin] with p h;unfold mulU
  rw [mul_assoc,remove_pole M (freq t) p h]

#print axioms residue
end AdS5CFT4.SUSY.Hahn
