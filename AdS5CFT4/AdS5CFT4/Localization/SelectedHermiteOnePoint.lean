import AdS5CFT4.Localization.SelectedHermiteKernel
/-! Actual one-point polynomial-growth test for the selected finite
orbital sea, derived from the true ordered two-point marginal and
orthogonality. Both observations use the original selected Slater
weight. In particular the additional B or C axis roots are not
treated as independent of their squared-root Vandermonde. -/
open MeasureTheory ProbabilityTheory Finset Real
noncomputable section
namespace AdS5CFT4.Localization.SelectedJoint
open SelectedHermiteIntegral
lemma one_integrable{N:ℕ}(ν:Fin N→ℕ)(g:ℝ→ℝ)(M:Measurable g){C:ℝ}(C0:0≤C)
    (D:∀z,|g z|≤C*(1+z^2))(a b:Fin N):
    Integrable (fun x:ℝ↦g x*orb ν a b x) stdGaussian:=by
  have I:=orb_int ν a b
  have J:Integrable (fun x:ℝ↦x^2*orb ν a b x) stdGaussian:=
    JointHermite.weighted_orbital_integrable (idx ν a) (idx ν b) 2
  apply ((I.norm.add J.norm).const_mul C).mono'
    ((M.mul (show Continuous (orb ν a b) by unfold orb JointHermite.orbitalPair WilsonMultiplicative.hfun;fun_prop).measurable).aestronglyMeasurable)
  filter_upwards with x
  change ‖g x*orb ν a b x‖≤C*(‖orb ν a b x‖+‖x^2*orb ν a b x‖)
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,sq_abs]
  calc
    _≤(C*(1+x^2))*|orb ν a b x|:=mul_le_mul_of_nonneg_right (D _) (abs_nonneg _)
    _=_:=by ring
lemma first_admissible{N:ℕ}(ν:Fin N→ℕ)(g:ℝ→ℝ)(M:Measurable g){C:ℝ}(C0:0≤C)
    (D:∀z,|g z|≤C*(1+z^2)):admissible ν (fun p↦g p.1):=by
  intro a b c d
  exact (one_integrable ν g M C0 D a b).mul_prod (orb_int ν c d)
lemma gram_first{N:ℕ}{ν:Fin N→ℕ}(V:Function.Injective ν)(g:ℝ→ℝ)(a b c d:Fin N):
    gram ν (fun p↦g p.1) a b c d=
      (∫x:ℝ,g x*orb ν a b x ∂stdGaussian)*(if c=d then 1 else 0):=by
  unfold gram
  rw [integral_prod_mul (fun x:ℝ↦g x*orb ν a b x) (orb ν c d),orb_integral V]
lemma direct_first{N:ℕ}{ν:Fin N→ℕ}(V:Function.Injective ν)(g:ℝ→ℝ)(a b:Fin N):
    directExchange ν (fun p↦g p.1) a b=
      if a=b then 0 else ∫x:ℝ,g x*orb ν a a x ∂stdGaussian:=by
  unfold directExchange
  rw [gram_first V,gram_first V]
  by_cases E:a=b
  · subst b;simp
  · simp [E,Ne.symm E]
def oneObserved{N:ℕ}(ν:Fin N→ℕ)(g:ℝ→ℝ):ℝ:=
  (∫x:cartan N,weight ν x*(∑i:Fin N,g (x i)) ∂gaussianCartan N)/part ν
lemma first_observed(n:ℕ)(ν:Fin (n+2)→ℕ)(g:ℝ→ℝ):
    observed n ν (fun p↦g p.1)=(n+1:ℝ)*oneObserved ν g:=by
  unfold observed oneObserved
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  simp_rw [show ∀x:cartan (n+2),weight ν x*((n+1:ℕ)*∑i,g (x i))=(n+1:ℕ)*(weight ν x*∑i,g (x i)) by intro x;ring]
  rw [integral_const_mul,Nat.cast_succ]
  ring
theorem actual_one(n:ℕ)(ν:Fin (n+2)→ℕ)(V:Function.Injective ν)(g:ℝ→ℝ)(M:Measurable g)
    {C:ℝ}(C0:0≤C)(D:∀z,|g z|≤C*(1+z^2)):
    oneObserved ν g=∫x:ℝ,g x*kernel ν x x ∂stdGaussian:=by
  have H:=observed_exchange n ν V (fun p↦g p.1) (first_admissible ν g M C0 D)
  rw [first_observed] at H
  simp_rw [direct_first V] at H
  have E(a:Fin (n+2)):(∑b:Fin (n+2),if a=b then 0 else ∫x:ℝ,g x*orb ν a a x ∂stdGaussian)=
      (n+1:ℝ)*(∫x:ℝ,g x*orb ν a a x ∂stdGaussian):=by
    rw [Fin.sum_univ_succAbove _ a]
    simp [Fin.ne_succAbove]
  simp_rw [E,←mul_sum] at H
  have H':oneObserved ν g=∑a:Fin (n+2),∫x:ℝ,g x*orb ν a a x ∂stdGaussian:=
    mul_left_cancel₀ (show (n+1:ℝ)≠0 by positivity) H
  rw [H',←integral_finsetSum _ (fun a _↦one_integrable ν g M C0 D a a)]
  apply integral_congr_ae
  filter_upwards with x
  simp [kernel,term_diag,mul_sum]
#print axioms actual_one
end AdS5CFT4.Localization.SelectedJoint
