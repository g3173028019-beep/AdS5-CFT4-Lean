import AdS5CFT4.Gauge.IIBKKTensorGLField
import AdS5CFT4.Gauge.IIBUniversalEinstein
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
/-! RR five-form for the genuinely sphere-dependent TT metric mode.
At first order its coordinate external volume variation vanishes,
because the actual determinant derivative equals det(G)Tr(G⁻¹H).
Consequently δF5=0 and the original stress variation is exactly
−4/L² h in external slots (zero mixed/internal). This is a
linearized statement: the nonlinear y-dependent external volume
does not automatically obey the nonlinear five-form Bianchi identity. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear.GL
open Real Matrix Filter
open scoped Topology BigOperators Polynomial
set_option maxRecDepth 2000
open AdS5CFT4.Gauge.IIBLinear
open AdS5CFT4.Gauge.IIBProduct (I J M MM XX block OrientedFrame pull pull_smul physical_source_left physical_source_right)
open AdS5CFT4.Moduli.IIB
open AdS5CFT4.Moduli.IIB.RR

theorem determinant_unit_jet {n:Type*}[Fintype n][DecidableEq n](H:Mat n):
    HasDerivAt (fun t:ℝ=>(1+t•H:Mat n).det) H.trace 0:=by
  let P:ℝ[X]:=((Matrix.det (1+(Polynomial.X:ℝ[X])•H.map Polynomial.C)).divX).divX
  have D:HasDerivAt (fun t:ℝ=>P.eval t*t^2) 0 0:=by
    simpa using (P.hasDerivAt (0:ℝ)).fun_mul ((hasDerivAt_id' (0:ℝ)).pow 2)
  have U:HasDerivAt (fun t:ℝ=>1+H.trace*t) H.trace 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul H.trace).const_add 1
  have T:=U.fun_add D
  convert T using 1
  · ext t;exact Matrix.det_one_add_smul t H
  · ring

theorem determinant_general_jet {n:Type*}[Fintype n][DecidableEq n](G H:Mat n)(hn:G.det≠0):
    HasDerivAt (fun t:ℝ=>(G+t•H).det) (G.det*(G⁻¹*H).trace) 0:=by
  have E(t:ℝ):G+t•H=G*(1+t•(G⁻¹*H)):=by
    rw [mul_add,mul_one,Matrix.mul_smul,←mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),one_mul]
  have Q:(fun t:ℝ=>(G+t•H).det)=fun t=>G.det*(1+t•(G⁻¹*H)).det:=by
    funext t;rw [E,Matrix.det_mul]
  rw [Q]
  exact (determinant_unit_jet (G⁻¹*H)).const_mul G.det

def volumeDensity {n:Type*}[Fintype n][DecidableEq n](G:Mat n):ℝ:=sqrt |G.det|
theorem scalar_volume_zero_jet {f:ℝ→ℝ}(D:HasDerivAt f 0 0)(hf:f 0≠0):
    HasDerivAt (fun t:ℝ=>sqrt |f t|) 0 0:=by
  have A:=hasDerivAt_abs hf
  have B:HasDerivAt (fun t:ℝ=>|f t|) 0 0:=by
    simpa only [Function.comp_def,mul_zero] using A.comp 0 D
  simpa only [zero_div] using B.sqrt (abs_ne_zero.mpr hf)
theorem true_tracefree_volume_jet {n:Type*}[Fintype n][DecidableEq n](G H:Mat n)
    (hn:G.det≠0)(ht:(G⁻¹*H).trace=0):
    HasDerivAt (fun t:ℝ=>volumeDensity (G+t•H)) 0 0:=by
  have D:=determinant_general_jet G H hn
  rw [ht,mul_zero] at D
  exact scalar_volume_zero_jet D (by simpa using hn)

theorem actual_mode_trace(g:M)(P:ModeJet):(g⁻¹*P.H).trace=modeTrace g P:=by
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,modeTrace]

theorem actual_mode_volume(g:M)(P:ModeJet)(hg:g.det≠0)(tt:TTJet g P):
    HasDerivAt (fun t:ℝ=>volumeDensity (g+t•(P.Y•P.H))) 0 0:=by
  apply true_tracefree_volume_jet _ _ hg
  rw [Matrix.mul_smul,Matrix.trace_smul,actual_mode_trace,tt.trace0,smul_zero]

def fluxValue(g s:M)(f:ℝ)(v:I→XX):ℝ:=
  f*(volumeDensity s*RR.volCoord (fun i=>(v i).2)-
    volumeDensity g*RR.volCoord (fun i=>(v i).1))

theorem actual_F5_variation_zero(g s:M)(P:ModeJet)(hg:g.det≠0)(tt:TTJet g P)(f:ℝ)(v:I→XX):
    HasDerivAt (fun t:ℝ=>fluxValue (g+t•(P.Y•P.H)) s f v) 0 0:=by
  unfold fluxValue
  have V:=(actual_mode_volume g P hg tt).mul_const (RR.volCoord (fun i=>(v i).1))
  have T:=((hasDerivAt_const (0:ℝ) (volumeDensity s*RR.volCoord (fun i=>(v i).2))).fun_sub V).const_mul f
  simpa only [zero_mul,sub_zero,mul_zero] using T

def coordinateRR(g s:M)(L:ℝ):MM:=block ((-(4/L^2):ℝ)•g) ((4/L^2:ℝ)•s)

theorem actual_RR_frame(g s:M)(E:OrientedFrame g flat5)(F:OrientedFrame s 1){L:ℝ}(lp:0<L)(i j:J):
    block (pull E.E ((-(4/L^2):ℝ)•g)) (pull F.E ((4/L^2:ℝ)•s)) i j=
      RRstress (4/L) (join i) (join j):=by
  rw [pull_smul,pull_smul,E.isometry,F.isometry]
  cases i with
  | inl i=>cases j with
    | inl j=>exact (physical_source_left lp i j).symm
    | inr j=>exact (AdS5CFT4.Moduli.IIB.mixed_src (4/L) i j).1.symm
  | inr i=>cases j with
    | inl j=>exact (AdS5CFT4.Moduli.IIB.mixed_src (4/L) j i).2.symm
    | inr j=>exact (physical_source_right lp i j).symm

def rrMode(P:ModeJet)(L:ℝ):MM:=block ((-(4/L^2):ℝ)•(P.Y•P.H)) 0
theorem actual_RR_variation(g s:M)(P:ModeJet)(L:ℝ)(i j:J):
    HasDerivAt (fun t:ℝ=>coordinateRR (g+t•(P.Y•P.H)) s L i j) (rrMode P L i j) 0:=by
  unfold coordinateRR rrMode
  cases i <;>cases j <;>simp [IIBProduct.block,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  all_goals try exact hasDerivAt_const (0:ℝ) _
  simpa [mul_assoc] using (((hasDerivAt_id' (0:ℝ)).mul_const (P.Y*P.H _ _)).const_add (g _ _)).const_mul (-(4/L^2))

#print axioms determinant_general_jet
#print axioms actual_F5_variation_zero
#print axioms actual_RR_frame
#print axioms actual_RR_variation
end AdS5CFT4.Gauge.IIBLinear.GL
