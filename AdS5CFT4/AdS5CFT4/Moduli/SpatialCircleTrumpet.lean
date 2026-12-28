import AdS5CFT4.Moduli.D3PolyakovCigar
import AdS5CFT4.Moduli.SpatialCircleWoundF1
/-! Actual local neutral string-frame spatial cigar with no B-field
and constant initial dilaton. The standard local Buscher rules
are the physical input away from the shrinking circle. This is
not global T-duality across a non-free circle action. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle.Trumpet
open Real Matrix Filter Set
open scoped Matrix Topology
open AdS5CFT4.Moduli.Polyakov

def angularJac(L H:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=Matrix.diagonal ![1,1/κ L H]
def originalCigar(L H r:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=Matrix.diagonal ![1/F L H r,F L H r]
def angularMetric(L H r:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  (angularJac L H)ᵀ*originalCigar L H r*angularJac L H

theorem angular_lift(L H θ:ℝ):HasDerivAt (fun x:ℝ=>x/κ L H) (1/κ L H) θ:=by
  simpa using (hasDerivAt_id θ).div_const (κ L H)
theorem κ_pos {L H:ℝ}(lp:0<L)(hp:0<H):0<κ L H:=by unfold κ c;positivity

theorem angular_exact {L H r:ℝ}(lp:0<L)(hp:0<H):
    angularMetric L H r=Matrix.diagonal ![1/F L H r,F L H r/(κ L H)^2]:=by
  unfold angularMetric angularJac originalCigar
  rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;>norm_num <;>field_simp [(κ_pos lp hp).ne'] <;>ring

/-- Local Buscher rule: original gθθ→α′²/gθθ, original radial
metric unchanged (g_{rθ}=B_{rθ}=0). -/
def dualFromBuscher (L H α r:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  Matrix.diagonal ![(angularMetric L H r) 0 0,α^2/(angularMetric L H r) 1 1]
def circumferenceFactor(L H α:ℝ):ℝ:=α*κ L H
def trumpetMetric(L H α r:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  Matrix.diagonal ![1/F L H r,(circumferenceFactor L H α)^2/F L H r]
def dualCoupling(L H gs α r:ℝ):ℝ:=gs*sqrt (α/(angularMetric L H r) 1 1)

theorem local_Buscher_metric {L H α r:ℝ}(lp:0<L)(hp:0<H):
    dualFromBuscher L H α r=trumpetMetric L H α r:=by
  unfold dualFromBuscher trumpetMetric circumferenceFactor
  rw [angular_exact lp hp]
  congr 1;funext i
  fin_cases i <;>simp <;>field_simp [(κ_pos lp hp).ne'] <;>ring

theorem local_coupling_exact {L H gs α r:ℝ}(lp:0<L)(hp:0<H)(ap:0<α)(hr:H<r):
    dualCoupling L H gs α r=gs*sqrt α*κ L H/sqrt (F L H r):=by
  unfold dualCoupling
  rw [angular_exact lp hp,Matrix.diagonal_apply_eq]
  have Fp:=lapse_pos lp hp hr
  rw [show ![1/F L H r,F L H r/κ L H^2] (1:Fin 2)=F L H r/κ L H^2 from rfl,
    div_div_eq_mul_div,sqrt_div (by positivity:0≤α*κ L H^2),sqrt_mul ap.le,
    sqrt_sq (κ_pos lp hp).le]
  ring

theorem scaled_coupling {L H gs α ρ:ℝ}(lp:0<L)(hp:0<H)(ap:0<α)(rp:0<ρ):
    ρ*dualCoupling L H gs α (radius L H (ρ^2))=gs*sqrt α/sqrt (a L H (ρ^2)):=by
  have hr:H<radius L H (ρ^2):=by unfold radius c;linarith [show 0<H/L^2*ρ^2 by positivity]
  rw [local_coupling_exact lp hp ap hr,show F L H (radius L H (ρ^2))=4*c L H^2*ρ^2*a L H (ρ^2) from exact_cigar_lapse lp hp (sq_nonneg ρ)]
  have cp:0<c L H:=by unfold c;positivity
  have A:=physical_a_pos lp hp (sq_nonneg ρ)
  have E:sqrt (4*c L H^2*ρ^2*a L H (ρ^2))=2*c L H*ρ*sqrt (a L H (ρ^2)):=by
    rw [sqrt_mul (by positivity),show 4*c L H^2*ρ^2=(2*c L H*ρ)^2 by ring,sqrt_sq (by positivity)]
  rw [E]
  unfold κ
  field_simp [cp.ne',rp.ne',(sqrt_pos.mpr A).ne'] <;>ring

theorem cap_coupling_scaled_limit {L H gs α:ℝ}(lp:0<L)(hp:0<H)(ap:0<α):
    Tendsto (fun ρ:ℝ=>ρ*dualCoupling L H gs α (radius L H (ρ^2))) (𝓝[>]0) (𝓝 (gs*sqrt α)):=by
  have A:a L H 0=1:=(physical_cigar_horizon lp hp).2.1
  have C:ContinuousAt (fun ρ:ℝ=>gs*sqrt α/sqrt (a L H (ρ^2))) 0:=by
    apply continuousAt_const.div
    · apply ContinuousAt.sqrt
      unfold a radius
      fun_prop (disch:=simp [hp.ne'])
    · simp [A]
  have T:Tendsto (fun ρ:ℝ=>gs*sqrt α/sqrt (a L H (ρ^2))) (𝓝[>]0)
      (𝓝 (gs*sqrt α)):=by simpa [A] using C.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ρ rp
  exact (scaled_coupling lp hp ap (show 0<ρ from rp)).symm

#print axioms angular_exact
#print axioms local_Buscher_metric
#print axioms local_coupling_exact
#print axioms cap_coupling_scaled_limit
end AdS5CFT4.Moduli.SpatialCircle.Trumpet
