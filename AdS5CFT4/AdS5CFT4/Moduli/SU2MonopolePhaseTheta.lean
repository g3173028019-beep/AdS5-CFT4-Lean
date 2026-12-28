import AdS5CFT4.Moduli.SU2MonopolePhaseKinetic
import AdS5CFT4.Moduli.TorusCenterChernWeil
/-! Original oriented tr(F∧F) with the existing negative magnetic
unit convention, not a fitted shift to the dyon energy. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole.Phase
open Real Matrix Set MeasureTheory
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross)
open scoped BigOperators

def EBGrid(E B:Fin 3→Vec):Fin 4→Fin 4→Color 2:=
    fun i j=> (!![(0:Color 2), colour (E 0), colour (E 1), colour (E 2);
      -colour (E 0),0,colour (B 2),-colour (B 1);
      -colour (E 1),-colour (B 2),0,colour (B 0);
      -colour (E 2),colour (B 1),-colour (B 0),0] : Matrix (Fin 4) (Fin 4) (Color 2)) i j

theorem trace_color_pair(u v:Vec):
    (Matrix.trace (colour u*colour v)).re=dot u v/2:=by
  have H:=congrArg Complex.re (actual_colour_norm u v)
  norm_num [Complex.mul_re] at H
  linarith

theorem actual_EB_wedge(E B:Fin 3→Vec):
    (TorusCenter.wedgeTop (EBGrid E B)).trace.re=∑i:Fin 3,dot (E i) (B i):=by
  norm_num [TorusCenter.wedgeTop,EBGrid,Matrix.trace_add,Matrix.trace_sub,
    Matrix.mul_neg,Matrix.neg_mul,Matrix.trace_neg,Complex.add_re,Complex.sub_re,
    Complex.neg_re,trace_color_pair,dot,Fin.sum_univ_succ]
  ring

def phaseWedge (v speed r:ℝ)(n:Vec):ℝ:=
    (TorusCenter.wedgeTop (EBGrid (phaseElectric v speed r n) (baseB v r n))).trace.re

theorem actual_PS_wedge {v r:ℝ}(vp:0<v)(rp:0<r)(speed:ℝ)(n:Vec)(nn:D3BornInfeld.sq n=1):
    phaseWedge v speed r n= -speed/v*radialDensity v r:=by
  have H:baseB v r n=fun i a=> -baseD v r n i a:=by
    funext i a
    exact reduced_PS_bogomolny vp rp n nn i a
  unfold phaseWedge
  rw [actual_EB_wedge,H]
  have K:(∑i:Fin 3,dot (phaseElectric v speed r n i) (fun a=> -baseD v r n i a))=
      -speed/v*frob (baseD v r n):=by
    unfold frob
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    norm_num [phaseElectric,dot,Fin.sum_univ_succ]
    ring
  rw [K,baseD_tensor rp n nn,radial_frob nn]
  rfl

def topologicalLagrangian(v theta speed:ℝ):ℝ:=
    ∫r in Ioi (0:ℝ),theta/(8*π^2)*4*π*r^2*phaseWedge v speed r (basis 0)

theorem actual_theta_term {v:ℝ}(vp:0<v)(theta speed:ℝ):
    topologicalLagrangian v theta speed= -theta/(2*π)*speed:=by
  unfold topologicalLagrangian
  have H:(∫r in Ioi (0:ℝ),theta/(8*π^2)*4*π*r^2*phaseWedge v speed r (basis 0))=
      ∫r in Ioi (0:ℝ),(-theta/(2*π)*(speed/v))*(r^2*radialDensity v r):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change theta/(8*π^2)*4*π*r^2*phaseWedge v speed r (basis 0)=_
    rw [actual_PS_wedge vp hr speed _ unit_basis]
    field_simp [Real.pi_ne_zero,vp.ne'] <;> ring
  rw [H,integral_const_mul,measured_total_radial_energy vp]
  field_simp [vp.ne',Real.pi_ne_zero]

#print axioms actual_EB_wedge
#print axioms actual_PS_wedge
#print axioms actual_theta_term
end AdS5CFT4.Moduli.SU2Monopole.Phase
