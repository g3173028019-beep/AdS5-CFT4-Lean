import AdS5CFT4.Perturbative.QSCKonishiPolynomialAnsatz
import AdS5CFT4.Perturbative.QSCShortCutBoundaryLimit

/-! Actual physical cut-angle coordinate and Laurent
source evaluation at either short-cut bank, including
the endpoints. Trial Laurent functions are genuine
polynomials, so no boundary convergence is presumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Real Filter Set
open AdS5CFT4.Perturbative.QSC.ShortCut
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false

theorem upperRoot_continuous_all(g:ℝ):Continuous (upperRoot g):=by
  have E:(upperRoot g)=(fun c:ℝ=>((c/(2*g):ℝ):ℂ)+((√(1-(c/(2*g))^2):ℝ):ℂ)*I):=by
    funext c
    apply Complex.ext <;> simp only [upperRoot,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,I_re,I_im,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero]
  rw [E]
  fun_prop

theorem upperRoot_ne_all(g:ℝ)(G:0<g)(c:ℝ):upperRoot g c≠0:=by
  intro H
  have T:=congrArg Complex.re H
  change c/(2*g)=0 at T
  have c0:c=0:= (div_eq_zero_iff.mp T).resolve_right (by positivity)
  subst c
  have J:=congrArg Complex.im H
  norm_num [upperRoot] at J

theorem upperRoot_at_zero(g:ℝ):upperRoot g 0=I:=by apply Complex.ext <;>simp [upperRoot]

def laurentAtRoot(f:Fin 4→ℂ→ℂ)(x:ℂ):Vec4:=fun a=>x⁻¹^(kinMInt a)*f a ((x⁻¹)^2)

def trialBankP(g d:ℝ)(c:Fin 4→Polynomial ℂ)(continued:Bool)(t:ℝ):Vec4:=
  laurentAtRoot (trialLaurent g d c) (if continued then (upperRoot g t)⁻¹ else upperRoot g t)

theorem laurentAtRoot_continuousAt(g d:ℝ)(c:Fin 4→Polynomial ℂ)(x:ℂ)(X:x≠0):
    ContinuousAt (laurentAtRoot (trialLaurent g d c)) x:=by
  apply continuousAt_pi.mpr
  intro a
  have I0:ContinuousAt (fun u:ℂ=>u⁻¹) x:=continuousAt_id.inv₀ X
  have A:ContinuousAt (fun u:ℂ=>u⁻¹^(kinMInt a)) x:=
    I0.zpow₀ _ (Or.inl (inv_ne_zero X))
  have B:ContinuousAt (trialLaurent g d c a) ((x⁻¹)^2):=(trialLaurent_differentiable g d c a).continuous.continuousAt
  have V:ContinuousAt (fun u:ℂ=>u⁻¹^2) x:=I0.pow 2
  exact A.mul (ContinuousAt.comp (f:=fun u:ℂ=>u⁻¹^2) (g:=trialLaurent g d c a) B V)

theorem trialBankP_continuous(g d:ℝ)(G:0<g)(c:Fin 4→Polynomial ℂ)(b:Bool):
    Continuous (trialBankP g d c b):=by
  apply continuous_iff_continuousAt.mpr
  intro t
  have A:ContinuousAt (upperRoot g) t:=(upperRoot_continuous_all g).continuousAt
  have Z:=upperRoot_ne_all g G t
  cases b
  · exact (laurentAtRoot_continuousAt g d c _ Z).comp A
  · have W:ContinuousAt (fun t:ℝ=>(upperRoot g t)⁻¹) t:=A.inv₀ Z
    exact ContinuousAt.comp (f:=fun t:ℝ=>(upperRoot g t)⁻¹) (g:=laurentAtRoot (trialLaurent g d c)) (laurentAtRoot_continuousAt g d c _ (inv_ne_zero Z)) W

theorem actual_trialP_upper_bank(g d:ℝ)(G:0<g)(c:Fin 4→Polynomial ℂ)(t:ℝ)(T:|t|<2*g):
    Tendsto (laurentP g (trialLaurent g d c)) (𝓝[upperSide] (t:ℂ)) (𝓝 (trialBankP g d c false t)):=
  (laurentAtRoot_continuousAt g d c _ (upperRoot_ne_all g G t)).tendsto.comp (actual_upper_limit g t G T)

theorem actual_trialP_lower_bank(g d:ℝ)(G:0<g)(c:Fin 4→Polynomial ℂ)(t:ℝ)(T:|t|<2*g):
    Tendsto (laurentP g (trialLaurent g d c)) (𝓝[lowerSide] (t:ℂ)) (𝓝 (trialBankP g d c true t)):=by
  have J:conj (upperRoot g t)=(upperRoot g t)⁻¹:=(true_cut_jump g t G T).2.symm
  have H:=actual_lower_limit g t G T
  rw [J] at H
  exact (laurentAtRoot_continuousAt g d c _ (inv_ne_zero (upperRoot_ne_all g G t))).tendsto.comp H

#print axioms trialBankP_continuous
#print axioms actual_trialP_upper_bank
#print axioms actual_trialP_lower_bank
end AdS5CFT4.Perturbative.QSC.MixedQ
