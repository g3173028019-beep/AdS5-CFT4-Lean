import AdS5CFT4.Gauge.STUUpliftHorizon
import AdS5CFT4.Moduli.TenRTWarpedLift
/-! Original ten-dimensional spatial horizon cross-section. It is
gauge-free on dv=dr=0 even though the actual spacetime has all
three angular electric connections. Bind the physical diagonal
unimodular T and the actual S5 polar coordinates to the independently
proved general tangent cofactor. The angular warp cancels pointwise
in the true 8-dimensional horizon area. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUUplift
open Real Matrix AdS5CFT4.Moduli.STU AdS5CFT4.Moduli
open scoped BigOperators
namespace Area
open AdS5CFT4.Moduli.TenRT.Warped
def weights(Q:Charge)(r:ℝ):Fin 6→ℝ:=
  ![scalarX Q r 0,scalarX Q r 0,scalarX Q r 1,scalarX Q r 1,scalarX Q r 2,scalarX Q r 2]
def T(Q:Charge)(r:ℝ):Matrix (Fin 6) (Fin 6) ℝ:=Matrix.diagonal (weights Q r)
def Ti(Q:Charge)(r:ℝ):Matrix (Fin 6) (Fin 6) ℝ:=Matrix.diagonal (fun i=>(weights Q r i)⁻¹)
theorem weight_pos {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 6):0<weights Q r i:=by
  fin_cases i <;>simp [weights] <;>exact scalar_pos rp qp _
theorem T_det {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):(T Q r).det=1:=by
  rw [T,Matrix.det_diagonal]
  simp [weights,Fin.prod_univ_succ]
  have P:=scalar_product rp qp
  rw [Fin.prod_univ_three] at P
  calc
    _=(scalarX Q r 0*scalarX Q r 1*scalarX Q r 2)^2:=by ring
    _=_:=by rw [P,one_pow]
theorem actual_Tinv {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):(T Q r)⁻¹=Ti Q r:=by
  apply Matrix.inv_eq_right_inv
  unfold T Ti
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases H:i=j
  · subst j;simp [(weight_pos rp qp i).ne']
  · simp [H,Matrix.one_apply]
theorem pair_diagonal(v u w:Fin 6→ℝ):
    TenRT.Warped.pair (n:=5) (Matrix.diagonal v) u w=∑i:Fin 6,u i*v i*w i:=by
  unfold TenRT.Warped.pair
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.diagonal_apply,mul_ite,ite_mul]
theorem positive_pair {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(v:Fin 6→ℝ)(ne:v≠0):
    0<TenRT.Warped.pair (n:=5) (T Q r) v v:=by
  have E:∃i:Fin 6,v i≠0:=by
    by_contra H;push_neg at H
    apply ne;funext i;exact H i
  obtain ⟨i,ni⟩:=E
  unfold T
  rw [pair_diagonal]
  simp_rw [show ∀j:Fin 6,v j*weights Q r j*v j=weights Q r j*(v j)^2 by intro j;ring]
  apply Finset.sum_pos' (fun j _=>mul_nonneg (weight_pos rp qp j).le (sq_nonneg _))
  exact ⟨i,Finset.mem_univ _,mul_pos (weight_pos rp qp i) (sq_pos_of_ne_zero ni)⟩
def polarY(μ φ:Charge):Fin 6→ℝ:=
  ![μ 0*cos (φ 0),μ 0*sin (φ 0),μ 1*cos (φ 1),μ 1*sin (φ 1),μ 2*cos (φ 2),μ 2*sin (φ 2)]
theorem actual_polar_delta(Q:Charge)(r:ℝ)(μ φ:Charge):
    TenRT.Warped.pair (n:=5) (T Q r) (polarY μ φ) (polarY μ φ)=STUUplift.delta Q r μ:=by
  unfold T
  rw [pair_diagonal]
  norm_num [polarY,weights,STUUplift.delta,Fin.sum_univ_succ]
  linear_combination scalarX Q r 0*μ 0^2*cos_sq_add_sin_sq (φ 0)+
    scalarX Q r 1*μ 1^2*cos_sq_add_sin_sq (φ 1)+scalarX Q r 2*μ 2^2*cos_sq_add_sin_sq (φ 2)
def polarV(μ φ dμ dφ:Charge):Fin 6→ℝ:=
  ![KK.planeJet μ φ dμ dφ 0 0,KK.planeJet μ φ dμ dφ 0 1,
    KK.planeJet μ φ dμ dφ 1 0,KK.planeJet μ φ dμ dφ 1 1,
    KK.planeJet μ φ dμ dφ 2 0,KK.planeJet μ φ dμ dφ 2 1]
theorem actual_tangent_norm {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(μ φ dμ dφ:Charge):
    TenRT.Warped.pair (n:=5) (T Q r)⁻¹ (polarV μ φ dμ dφ) (polarV μ φ dμ dφ)=
      ∑i:Fin 3,(dμ i^2+μ i^2*dφ i^2)/scalarX Q r i:=by
  rw [actual_Tinv rp qp,Ti,pair_diagonal]
  norm_num [weights,polarV,Fin.sum_univ_succ]
  have J(i:Fin 3):KK.planeJet μ φ dμ dφ i 0^2+KK.planeJet μ φ dμ dφ i 1^2=dμ i^2+μ i^2*dφ i^2:=by
    simpa [Fin.sum_univ_two] using KK.true_plane_norm μ φ dμ dφ i
  rw [←J 0,←J 1,←J 2]
  ring
def extGram(Q:Charge)(L h:ℝ):Gram3:=Matrix.diagonal (fun _=>xEF Q L h)
def horizonGram(Q:Charge)(L h:ℝ)(O:Matrix (Fin 6) (Fin 6) ℝ):Matrix (Fin 3 ⊕ Fin 5) (Fin 3 ⊕ Fin 5) ℝ:=
    liftGram (extGram Q L h) (fiber (T Q h) O) (TenRT.Warped.delta (T Q h) O) L
theorem actual_warp {Q:Charge}{h:ℝ}(μ φ:Charge)(O:Matrix (Fin 6) (Fin 6) ℝ)
    (Y:TenRT.Warped.column O 0=polarY μ φ):
    TenRT.Warped.delta (T Q h) O=STUUplift.delta Q h μ:=by
  rw [actual_delta,Y,actual_polar_delta]
theorem physical_horizon_area {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)
    (O:Matrix (Fin 6) (Fin 6) ℝ)(hO:Oᵀ*O=1):
    sqrt (horizonGram Q L h O).det=entropy0 Q h*L^2:=by
  have D:=delta_positive (T Q h) O (positive_pair hp qp) hO
  have A:=actual_lift5 (extGram Q L h) (T Q h) O lp D (T_det hp qp) hO
  unfold horizonGram
  rw [A]
  have B:(extGram Q L h).det=xEF Q L h^3:=by rw [extGram,Matrix.det_diagonal];simp
  rw [B,horizon_area lp hp qp]
  field_simp [lp.ne'] <;>ring
theorem exact_entropy_matching {Q:Charge}{L h G10 G5:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)
    (g10:0<G10)(g5:0<G5)(red:EHZeroModeMatches L G10 G5)
    (O:Matrix (Fin 6) (Fin 6) ℝ)(hO:Oᵀ*O=1):
    π^3*sqrt (horizonGram Q L h O).det/(4*G10)=entropy0 Q h/(4*G5*L^3):=by
  rw [physical_horizon_area lp hp qp O hO,(EHZeroMode_iff_newton lp g10 g5).mp red]
  field_simp [lp.ne',g10.ne',pi_ne_zero] <;>ring
#print axioms actual_tangent_norm
#print axioms physical_horizon_area
#print axioms exact_entropy_matching
end Area
end AdS5CFT4.Gauge.STUUplift
