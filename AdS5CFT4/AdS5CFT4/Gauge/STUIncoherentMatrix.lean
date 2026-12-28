import AdS5CFT4.Gauge.STUIncoherentFlux
/-! Independent physical horizon normalization and all-source
regular conductivity. The absorption quadratic is the full mixing
A_hᵀ diag(Z_i √X) A_h, not just a projection onto zero net force.
For positive-temperature states the exact static map has no kernel;
thermodynamic Hessian can nevertheless separately become unstable. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Real AdS5CFT4.Moduli.STU
open scoped BigOperators
def transfer(Q:Charge)(h:ℝ)(i j:Fin 3):ℝ:=
  (if i=j then 1 else 0)-sqrt (Q i)*sqrt (Q j)/(2*B Q h i)
def sigmaH(Q:Charge)(G h:ℝ)(i:Fin 3):ℝ:=STUDC.horizonConductance Q 1 G h i
def regular(Q:Charge)(G h:ℝ)(i j:Fin 3):ℝ:=
  ∑k:Fin 3,sigmaH Q G h k*transfer Q h k i*transfer Q h k j
def absorption(Q:Charge)(G h:ℝ)(a:Vec):ℝ:=∑k:Fin 3,sigmaH Q G h k*(modeA Q a h k)^2
theorem actual_alpha_normalization {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    alpha Q h i/(16*π*G)=sigmaH Q G h i:=by
  have T:=STUDC.actual_physical_horizon_conductance (Q:=Q) (G:=G) (by norm_num:0<(1:ℝ)) hp qp i
  unfold STUDC.sigmaH STUDC.Kcan at T
  unfold alpha sigmaH AdS5CFT4.Gauge.STUCritical.fluxH Z X
  convert T using 1 <;>ring
theorem map_of_source (Q:Charge)(h:ℝ)(a:Vec)(i:Fin 3):
    ∑j:Fin 3,transfer Q h i j*a j=modeA Q a h i:=by
  fin_cases i <;> simp [transfer,modeA,overlap,Fin.sum_univ_succ] <;>ring
theorem absorption_is_matrix(Q:Charge)(G h:ℝ)(a:Vec):
    (∑i:Fin 3,∑j:Fin 3,a i*regular Q G h i j*a j)=absorption Q G h a:=by
  unfold regular absorption
  simp_rw [←map_of_source]
  norm_num [Fin.sum_univ_succ]
  ring
theorem symmetric(Q:Charge)(G h:ℝ)(i j:Fin 3):regular Q G h i j=regular Q G h j i:=by
  unfold regular
  apply Finset.sum_congr rfl
  intro k _
  ring
theorem temp_control {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i):
    (h^2*c Q h-1)/2 =
      Temp Q 1 h*(common 1 G*stateEntropy Q h)/(4*common 1 G*stateEnergy Q 1 h/3):=by
  have S:0<entropy0 Q h:=sqrt_pos.mpr (Ppos hp qp)
  have M:=horizonM_pos hp qp
  unfold Temp common stateEntropy stateEnergy
  norm_num
  field_simp [gp.ne',hp.ne',pi_ne_zero,S.ne',M.ne']
  rw [show P Q h=horizonM Q h*h^2 by unfold horizonM;field_simp [hp.ne']]
  ring
theorem actual_map_injective {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(T:0<Temp Q 1 h)(a:Vec)
    (H:∀i,modeA Q a h i=0):a=0:=by
  have F:0<(h^2*c Q h-1)/2:=by
    rw [temp_control (G:=1) (by norm_num) hp qp]
    exact div_pos (mul_pos T (mul_pos (by unfold common;positivity) (by unfold stateEntropy entropy0;positivity [Ppos hp qp])))
      (by unfold common stateEnergy;positivity [horizonM_pos hp qp])
  have E:=weighted_mode hp qp a
  simp [H] at E
  have O:overlap Q a=0:=by
    have E0:overlap Q a*((h^2*c Q h-1)/2)=0:=by linear_combination -E
    exact (mul_eq_zero.mp E0).resolve_right F.ne'
  funext i
  have h:=H i
  simpa [modeA,O] using h
theorem absorption_positive {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(T:0<Temp Q 1 h)(a:Vec)(an:a≠0):
    0<absorption Q G h a:=by
  have H:∃i,modeA Q a h i≠0:=by
    by_contra! H
    exact an (actual_map_injective hp qp T a H)
  obtain ⟨i,hi⟩:=H
  unfold absorption
  apply Finset.sum_pos'
  · intro k _
    exact mul_nonneg (STUDC.horizon_conductance_pos (by norm_num:0<(1:ℝ)) gp hp qp k).le (sq_nonneg _)
  · exact ⟨i,Finset.mem_univ i,mul_pos (STUDC.horizon_conductance_pos (by norm_num:0<(1:ℝ)) gp hp qp i) (sq_pos_of_ne_zero hi)⟩
#print axioms absorption_is_matrix
#print axioms actual_map_injective
#print axioms absorption_positive
end AdS5CFT4.Gauge.STUIncoherent
