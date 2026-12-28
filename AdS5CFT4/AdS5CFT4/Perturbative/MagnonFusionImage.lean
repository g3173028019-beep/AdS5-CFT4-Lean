import AdS5CFT4.Perturbative.MagnonPoleRank
import AdS5CFT4.Perturbative.MagnonFusedCenters
import AdS5CFT4.Perturbative.MagnonPhysicalIntertwiner
/-! # The actual rank-eight fusion image is an invariant short sector.
The incoming and outgoing two-particle primitive operators intertwine
even at T=0 for the unnormalized polynomial numerator. Hence the
computed eight-dimensional image is a genuine invariant subspace on
the outgoing tensor, not a count of formal eigenvalues. The central
charge-two dispersion follows if continued momenta have real total p
and the continued energy is the real nonnegative branch. Existence on
the physical string sheet and scalar-pole/dressing identification
remain explicitly separate. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
open Complex Real
set_option backward.isDefEq.respectTransparency false
theorem fusion_Q_invariant (g u v c1 c2:ℂ) (R:residual g u v c1 c2=0) (i j:Bool) (w:Tensor)
    (H:w∈LinearMap.range (scatterLinear (solution g u v c1 c2))):
    braided v (qmap 1 (bpar g v) i j) (qmap 1 (bpar g u) i j) w∈
      LinearMap.range (scatterLinear (solution g u v c1 c2)):=by
  rcases H with ⟨z,rfl⟩
  refine ⟨braided u (qmap 1 (bpar g u) i j) (qmap 1 (bpar g v) i j) z,?_⟩
  funext x y;exact oddQ _ _ _ _ _ (solve_Q _ _ _ _ _ R) _ _ _ _ _
theorem fusion_S_invariant (g u v c1 c2:ℂ) (U:u≠0) (V:v≠0) (R:residual g u v c1 c2=0)
    (i j:Bool) (w:Tensor) (H:w∈LinearMap.range (scatterLinear (solution g u v c1 c2))):
    braided v⁻¹ (smap c2 (dpar g v c2) j i) (smap c1 (dpar g u c1) j i) w∈
      LinearMap.range (scatterLinear (solution g u v c1 c2)):=by
  rcases H with ⟨z,rfl⟩
  refine ⟨braided u⁻¹ (smap c1 (dpar g u c1) j i) (smap c2 (dpar g v c2) j i) z,?_⟩
  funext x y;exact oddS _ _ _ _ _ _ _ U V (solve_S _ _ _ _ _ R) _ _ _ _ _
theorem k_character (g u c:ℂ) (U:u≠0) (A:u^2*c*dpar g u c+bpar g u=0):
    c*dpar g u c=g*(1-(u⁻¹)^2):=by
  calc _= -(bpar g u)/u^2:=by apply (eq_div_iff (pow_ne_zero _ U)).mpr;linear_combination A
       _=_:=by unfold bpar;field_simp [U] <;>ring
theorem closed_centers (g u v c1 c2:ℂ) (U:u≠0) (V:v≠0)
    (A:u^2*c1*dpar g u c1+bpar g u=0) (B:v^2*c2*dpar g v c2+bpar g v=0):
    totalP g u v=g*(1-(u*v)^2) ∧ totalK g u v c1 c2=g*(1-((u*v)⁻¹)^2):=by
  constructor
  · unfold totalP bpar;ring
  · rw [totalK,k_character _ _ _ U A,show (u⁻¹)^2*c2*dpar g v c2=(u⁻¹)^2*(c2*dpar g v c2) by ring,k_character _ _ _ V B]
    field_simp [U,V] <;>ring
theorem fused_dispersion (g p E:ℝ) (u v c1 c2:ℂ) (U:u≠0) (V:v≠0)
    (A:u^2*c1*dpar g u c1+bpar g u=0) (B:v^2*c2*dpar g v c2+bpar g v=0)
    (T0:T u c1 c2=0) (Moment:u*v=phase (p/2))
    (HE:totalC g u v c1 c2=(E:ℂ)/2) (E0:0≤E):
    E=Real.sqrt (4+16*g^2*Real.sin (p/2)^2):=by
  have H:=fused_shortening g u v c1 c2 U T0
  obtain ⟨P,K⟩:=closed_centers g u v c1 c2 U V A B
  rw [HE,P,K,Moment,marker,inv_pow,marker,←negative_marker] at H
  have F:(g:ℂ)*(1-phase p)=charge g p:=rfl
  rw [F,←charge_conj,Complex.mul_conj] at H
  have J:(E/2)^2-normSq (charge g p)=1:=by
    apply Complex.ofReal_injective;push_cast;exact H
  rw [charge_norm] at J
  have Q:Real.sqrt (4+16*g^2*Real.sin (p/2)^2)^2=4+16*g^2*Real.sin (p/2)^2:=Real.sq_sqrt (by positivity)
  nlinarith [Real.sqrt_nonneg (4+16*g^2*Real.sin (p/2)^2)]
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.fusion_Q_invariant
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.fusion_S_invariant
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.fused_dispersion
