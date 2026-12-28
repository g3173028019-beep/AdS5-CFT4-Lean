import AdS5CFT4.Moduli.LLMGroundShapeDeficitSharp
/-! Physical cell-normalized version of the sharp classical shape
bound. The missing area in fermion cell units is at most √J;
no assignment of arbitrary continuous shapes to quantum states. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.GroundShape
open Real Set Metric MeasureTheory

def missingCells(D:Set ℂ)(δ:ℝ)(N:ℕ):ℝ:=volume.real (ball (0:ℂ) (edge δ N)\D)/(2*π*δ)

theorem physical_hole_bound {D:Set ℂ}(dm:MeasurableSet D)(m:IntegrableOn (fun p:ℂ=>‖p‖^2) D)
    {δ:ℝ}(hd:0<δ)(N:ℕ)(area:volume D=ENNReal.ofReal (2*π*δ*N)):
    (missingCells D δ N)^2≤excitation D δ N:=by
  rw [←cell_area_exact hd N] at area
  have H:=quantitative_deficit dm m (sqrt_nonneg _) area
  unfold missingCells
  calc
    _=(volume.real (ball (0:ℂ) (edge δ N)\D))^2/π/(4*π*δ^2):=by ring
    _≤(moment D-moment (ball 0 (edge δ N)))/(4*π*δ^2):=div_le_div_of_nonneg_right H (by positivity)
    _=_:=by
      have B:moment (ball 0 (edge δ N))=2*π*δ^2*(N:ℝ)^2:=by
        rw [moment,Superstar.actual_disk_moment _ (show 0≤edge δ N from sqrt_nonneg _),
          show (edge δ N)^4=((edge δ N)^2)^2 by ring,edge_sq hd];ring
      rw [B,excitation];field_simp [hd.ne',pi_ne_zero] <;>ring

theorem missing_fraction_bound {D:Set ℂ}(dm:MeasurableSet D)(m:IntegrableOn (fun p:ℂ=>‖p‖^2) D)
    {δ:ℝ}(hd:0<δ){N:ℕ}(Np:0<N)(area:volume D=ENNReal.ofReal (2*π*δ*N)):
    missingCells D δ N/N≤sqrt (excitation D δ N)/N:=by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sq_le_sq₀ (by unfold missingCells;positivity) (sqrt_nonneg _)).mp
  rw [sq_sqrt (true_ground_shape dm m hd N area).1]
  exact physical_hole_bound dm m hd N area

#print axioms missing_fraction_bound
end AdS5CFT4.Moduli.LLM.GroundShape
