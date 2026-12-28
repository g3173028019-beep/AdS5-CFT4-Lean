import AdS5CFT4.Protected.ShadowStarTriangle

/-! Scalar Euclidean OPE shadow integral for distinct insertions.
The absolutely convergent short range is n/2<Δ<n and
|Δ₁−Δ₂|<n−Δ. In particular this is not an unrestricted
shadow-square identity, nor a Lorentzian inversion formula.
The scalar three-point input is the conformally fixed kinematic
profile before any dynamical OPE coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.Shadow
open Real MeasureTheory
open AdS5CFT4.Protected.Witten (E)
variable {n:ℕ}[Nonempty (Fin n)]

def three(d1 d2 Δ:ℝ)(p q x:E n):ℝ:=
  (dist p q)^(-(d1+d2-Δ))*(dist x p)^(-(d1+Δ-d2))*(dist x q)^(-(d2+Δ-d1))
def shadowCoeff(n:ℕ)(d1 d2 Δ:ℝ):ℝ:=
  starCoeff n ((n:ℝ)-Δ) ((d1+Δ-d2)/2) ((d2+Δ-d1)/2)
def shadowIntegrand(d1 d2 Δ:ℝ)(p q x y:E n):ℝ:=
  distRiesz ((n:ℝ)-Δ) x y*three d1 d2 Δ p q y
lemma profile_eq(d1 d2 Δ:ℝ)(p q x y:E n):shadowIntegrand d1 d2 Δ p q x y=
    (dist p q)^(-(d1+d2-Δ))*tripleRiesz ((n:ℝ)-Δ) ((d1+Δ-d2)/2) ((d2+Δ-d1)/2) x p q y:=by
  unfold shadowIntegrand three tripleRiesz distRiesz
  rw [show -2*((d1+Δ-d2)/2)=-(d1+Δ-d2) by ring,
    show -2*((d2+Δ-d1)/2)=-(d2+Δ-d1) by ring]
  ring
lemma edge_profile(d1 d2 Δ:ℝ)(p q x:E n)(hpq:p≠q):
    (dist p q)^(-(d1+d2-Δ))*starEdges ((n:ℝ)-Δ) ((d1+Δ-d2)/2) ((d2+Δ-d1)/2) x p q=
      three d1 d2 ((n:ℝ)-Δ) p q x:=by
  unfold starEdges three
  rw [dist_comm q x]
  rw [show -2*((n:ℝ)/2-((n:ℝ)-Δ))=(n:ℝ)-2*Δ by ring,
    show -2*((n:ℝ)/2-(d1+Δ-d2)/2)=-(d2+((n:ℝ)-Δ)-d1) by ring,
    show -2*((n:ℝ)/2-(d2+Δ-d1)/2)=-(d1+((n:ℝ)-Δ)-d2) by ring]
  calc _=((dist p q)^(-(d1+d2-Δ))*(dist p q)^((n:ℝ)-2*Δ))*
      ((dist x p)^(-(d1+((n:ℝ)-Δ)-d2))*(dist x q)^(-(d2+((n:ℝ)-Δ)-d1))) :=by ring
       _=_:=by
         rw [←Real.rpow_add (dist_pos.mpr hpq),show -(d1+d2-Δ)+((n:ℝ)-2*Δ)=-(d1+d2-((n:ℝ)-Δ)) by ring]
         ring
lemma weight_range(d1 d2 Δ:ℝ)(hΔ:(n:ℝ)/2<Δ)(hΔ':Δ<n)(h12:|d1-d2|<(n:ℝ)-Δ):
    0<(n:ℝ)-Δ ∧ 0<(d1+Δ-d2)/2 ∧ 0<(d2+Δ-d1)/2 ∧
    (n:ℝ)-Δ<(n:ℝ)/2 ∧ (d1+Δ-d2)/2<(n:ℝ)/2 ∧ (d2+Δ-d1)/2<(n:ℝ)/2:=by
  have H:=abs_lt.mp h12
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
set_option maxHeartbeats 500000 in
theorem actual_shadow_L1(d1 d2 Δ:ℝ)(hΔ:(n:ℝ)/2<Δ)(hΔ':Δ<n)(h12:|d1-d2|<(n:ℝ)-Δ)
    (p q x:E n)(hpq:p≠q)(hxp:x≠p)(hxq:x≠q):Integrable (shadowIntegrand d1 d2 Δ p q x):=by
  obtain ⟨ha,hb,hc,hA,hB,hC⟩:=weight_range (n:=n) d1 d2 Δ hΔ hΔ' h12
  have I:=actual_star_L1 ((n:ℝ)-Δ) ((d1+Δ-d2)/2) ((d2+Δ-d1)/2) ha hb hc hA hB hC (by ring) x p q hxp hxq hpq
  rw [show shadowIntegrand d1 d2 Δ p q x = fun y=>
    (dist p q)^(-(d1+d2-Δ))*tripleRiesz ((n:ℝ)-Δ) ((d1+Δ-d2)/2) ((d2+Δ-d1)/2) x p q y from funext (profile_eq d1 d2 Δ p q x)]
  exact I.const_mul _
theorem actual_shadow_OPE(d1 d2 Δ:ℝ)(hΔ:(n:ℝ)/2<Δ)(hΔ':Δ<n)(h12:|d1-d2|<(n:ℝ)-Δ)
    (p q x:E n)(hpq:p≠q)(hxp:x≠p)(hxq:x≠q):
    (∫y,shadowIntegrand d1 d2 Δ p q x y)=shadowCoeff n d1 d2 Δ*three d1 d2 ((n:ℝ)-Δ) p q x:=by
  obtain ⟨ha,hb,hc,hA,hB,hC⟩:=weight_range (n:=n) d1 d2 Δ hΔ hΔ' h12
  simp_rw [profile_eq]
  rw [integral_const_mul,actual_star_triangle _ _ _ ha hb hc hA hB hC (by ring) x p q hxp hxq hpq]
  unfold shadowCoeff
  rw [show (dist p q)^(-(d1+d2-Δ))*(starCoeff n ((n:ℝ)-Δ) ((d1+Δ-d2)/2) ((d2+Δ-d1)/2)*
      starEdges ((n:ℝ)-Δ) ((d1+Δ-d2)/2) ((d2+Δ-d1)/2) x p q)=
      starCoeff n ((n:ℝ)-Δ) ((d1+Δ-d2)/2) ((d2+Δ-d1)/2)*
      ((dist p q)^(-(d1+d2-Δ))*starEdges ((n:ℝ)-Δ) ((d1+Δ-d2)/2) ((d2+Δ-d1)/2) x p q) by ring,
      edge_profile d1 d2 Δ p q x hpq]
theorem scalar_shadow_gamma_equal(d Δ:ℝ):shadowCoeff n d d Δ=
    π^((n:ℝ)/2)*Real.Gamma (Δ-(n:ℝ)/2)*Real.Gamma (((n:ℝ)-Δ)/2)^2/
      (Real.Gamma ((n:ℝ)-Δ)*Real.Gamma (Δ/2)^2):=by
  unfold shadowCoeff starCoeff
  rw [show (d+Δ-d)/2=Δ/2 by ring,
    show (n:ℝ)/2-((n:ℝ)-Δ)=Δ-(n:ℝ)/2 by ring,
    show (n:ℝ)/2-Δ/2=((n:ℝ)-Δ)/2 by ring]
  ring
#print axioms actual_shadow_L1
#print axioms actual_shadow_OPE
#print axioms scalar_shadow_gamma_equal
end AdS5CFT4.Protected.Shadow
