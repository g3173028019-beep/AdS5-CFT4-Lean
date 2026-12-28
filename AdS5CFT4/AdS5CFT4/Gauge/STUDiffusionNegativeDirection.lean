import AdS5CFT4.Gauge.STUDiffusionSpectrum
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Matrix Real AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.HydroSpectrum
open scoped BigOperators

theorem physical_two_large_charges_negative{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(tp:0<Temp Q 1 h)
    (q0:h^2<Q 0)(q1:h^2<Q 1):∃a:STUIncoherent.Vec,STUDC.dot a (susceptibility Q G h a)<0:=by
  let x:=STUDC.ratio Q h
  let y:STUIncoherent.Vec:=![x 1,-x 0,0]
  let a:=STUDC.isochoricDrift x y
  have dp:0<STUDC.tempFactor x:=STUDC.tempFactor_pos (by norm_num:0<(1:ℝ)) hp qp tp
  have xp(i:Fin 3)(H:h^2<Q i):1<(x i)^2:=by
    change 1<(j0 Q h i/entropy0 Q h)^2
    rw [charge_ratio hp qp]
    exact (lt_div_iff₀ (sq_pos_of_pos hp)).mpr (by simpa only [one_mul] using H)
  have x0:=xp 0 q0
  have x1:=xp 1 q1
  have S:schur x y=2*((1-(x 0)^2)*(x 1)^2+(1-(x 1)^2)*(x 0)^2):=by
    unfold schur zdiag zsum y
    simp <;>ring
  have Neg:schur x y<0:=by
    rw [S]
    exact mul_neg_of_pos_of_neg (by norm_num) (add_neg
      (mul_neg_of_neg_of_pos (sub_neg.mpr x0) (zero_lt_one.trans x1))
      (mul_neg_of_neg_of_pos (sub_neg.mpr x1) (zero_lt_one.trans x0)))
  have K:0<common 1 G:=by unfold common;positivity
  have sp:0<entropy0 Q h:=sqrt_pos.mpr (Ppos hp qp)
  have H:STUDC.dot a (STUDC.betaResponse x a)=Real.pi/STUDC.tempFactor x*schur x y:=by
    unfold STUDC.betaResponse
    rw [show STUDC.inverseDrift x a=y from STUDC.isochoric_left_inverse dp y]
    exact STUDC.actual_beta_pairing dp y
  refine ⟨a,?_⟩
  unfold susceptibility
  rw [STUDC.susceptibility_pairing]
  change STUDC.dot a (STUDC.betaResponse x a)/(2*common 1 G*entropy0 Q h)<0
  rw [H]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (div_pos Real.pi_pos dp) Neg) (by positivity)

theorem physical_two_large_charges_growing_eigen{Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(tp:0<Temp Q 1 h)
    (q0:h^2<Q 0)(q1:h^2<Q 1):∃lam:ℝ,lam<0∧∃u:STUIncoherent.Vec,u≠0∧diffusion Q G h u=lam • u:=
  actual_negative_diffusion_eigen gp hp qp tp (physical_two_large_charges_negative gp hp qp tp q0 q1)
#print axioms physical_two_large_charges_negative
#print axioms physical_two_large_charges_growing_eigen
end AdS5CFT4.Gauge.STUIncoherent
