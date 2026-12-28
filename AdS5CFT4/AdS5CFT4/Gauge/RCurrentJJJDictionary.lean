import AdS5CFT4.Gauge.RCurrentJJJRenormalized
import AdS5CFT4.Protected.KKVectorSourceUnit
import AdS5CFT4.Protected.RCurrentNormalization
import AdS5CFT4.Gauge.AnomalyLedger
/-! Physical SO(6) chiral generator normalization for the parity-even
longitudinal R-current JJJ coefficient. The absolute C=L/g₅² comes from
the independent actual IIB metric+five-form reduction and geometric
unit R source, and is not inferred from the Ward relation itself.
Tree and exact measured free finite-SU(N) C_J differ by the expected
one-colour unit; no all-coupling nonrenormalization is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentJJJ
open Matrix Real Set Filter
open scoped Topology
open AdS5CFT4.Protected.BoundaryPhoton

def planeGenerator(i j:Fin 6):MatC:=Matrix.single i j 1-Matrix.single j i 1
theorem physical_plane_norm: -((planeGenerator 0 1*planeGenerator 0 1).trace)/2=1:=by
  unfold planeGenerator
  simp [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_add,
    Matrix.single_mul_single_of_ne]
theorem physical_nonzero_structure:
    colorFactor (planeGenerator 0 1) (planeGenerator 1 2) (planeGenerator 0 2)=1:=by
  have E:bracket (planeGenerator 1 2) (planeGenerator 0 2)=planeGenerator 0 1:=by
    unfold bracket planeGenerator
    norm_num [Matrix.sub_mul,Matrix.mul_sub,Matrix.single_mul_single_of_ne]
    <;>abel
  rw [colorFactor,E,physical_plane_norm]

def wardShape(μ qb qc:ℝ)(e f:Vec)(X Y Z:MatC):ℂ:=
  colorFactor X Y Z*((dot e f*(qc^2*log (μ/qc)-qb^2*log (μ/qb)):ℝ):ℂ)

theorem Ward_from_CJ(CJ C μ qb qc:ℝ)(hC:CJ=6/π^2*C)
    (hμ:0<μ)(hb:0<qb)(hc:0<qc)
    (p e q f:Vec)(Z X Y:MatC)(hp:dot p e=0)(hq:dot q f=0)
    (dp:dot p p=qb^2)(dq:dot q q=qc^2):
    Tendsto (fun ε=>renormalizedWard C μ ε qb qc p e q f Z X Y) (𝓝[>] 0)
      (𝓝 (((π^2*CJ/6:ℝ):ℂ)*wardShape μ qb qc e f X Y Z)):=by
  have E:π^2*CJ/6=C:=by rw [hC];field_simp [Real.pi_ne_zero] <;> ring
  rw [E]
  have H:=actual_renormalized_Ward C μ qb qc hμ hb hc p e q f Z X Y hp hq dp dq
  convert H using 1
  unfold wardShape
  push_cast
  ring

theorem tree_Ward_flux {gs α L G10 G r:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)
    (hG:0<G)(hr:0<r)(N:ℕ)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G)
    (μ qb qc:ℝ)(hμ:0<μ)(hb:0<qb)(hc:0<qc)
    (p e q f:Vec)(Z X Y:MatC)(hp:dot p e=0)(hq:dot q f=0)
    (dp:dot p p=qb^2)(dq:dot q q=qc^2):
    Tendsto (fun ε=>renormalizedWard (AdS5CFT4.Protected.KK.RVector.inverseCoupling L G)
      μ ε qb qc p e q f Z X Y) (𝓝[>] 0)
      (𝓝 ((((N:ℝ)^2/(8*π^2):ℝ):ℂ)*wardShape μ qb qc e f X Y Z)):=by
  obtain ⟨C,CJ⟩:=AdS5CFT4.Protected.KK.RVector.physical_source hg ha hl ht hG hr N flux iib red
  rw [←C]
  have H:=actual_renormalized_Ward (AdS5CFT4.Protected.KK.RVector.inverseCoupling L G)
    μ qb qc hμ hb hc p e q f Z X Y hp hq dp dq
  convert H using 1
  unfold wardShape
  push_cast
  ring

theorem physical_color_gap(N:ℕ)(hN:0<N):
    (N:ℝ)^2/(8*π^2)-
      π^2*(AdS5CFT4.Protected.Witten.RCurrent.freeCJ (AdS5CFT4.Gauge.Anomaly.adjointDim N))/6
      =1/(8*π^2):=by
  have H:((AdS5CFT4.Gauge.Anomaly.adjointDim N:ℕ):ℝ)+1=(N:ℝ)^2:=by
    exact_mod_cast AdS5CFT4.Gauge.Anomaly.actual_adjoint_rank N hN
  unfold AdS5CFT4.Protected.Witten.RCurrent.freeCJ
  field_simp [Real.pi_ne_zero]
  linarith [H]

/-- A simultaneous finite scale change of the true current two-point
kernel and contracted JJJ result changes only the polynomial contact
piece. The nonlocal logarithm is scheme independent, not the full
contact-inclusive difference at unequal momenta. -/
theorem Ward_scheme_change(μ ν qb qc:ℝ)(hμ:0<μ)(hν:0<ν)(hb:0<qb)(hc:0<qc)
    (e f:Vec)(X Y Z:MatC):
    wardShape ν qb qc e f X Y Z-wardShape μ qb qc e f X Y Z=
      colorFactor X Y Z*((dot e f*(qc^2-qb^2)*log (ν/μ):ℝ):ℂ):=by
  unfold wardShape
  rw [log_div hν.ne' hc.ne',log_div hν.ne' hb.ne',
    log_div hμ.ne' hc.ne',log_div hμ.ne' hb.ne',log_div hν.ne' hμ.ne']
  push_cast
  ring
#print axioms physical_nonzero_structure
#print axioms Ward_from_CJ
#print axioms tree_Ward_flux
#print axioms Ward_scheme_change
end AdS5CFT4.Gauge.RCurrentJJJ
