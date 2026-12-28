import AdS5CFT4.Moduli.TenRTWarpedLift
import AdS5CFT4.Moduli.TenRTGraphArea
/-! The actual warped S⁵ volume cancellation in the full regulated
wrapped RT area, at each external immersion point. The scalar
matrix need not be constant along the surface. No angularly averaged
replacement for the original quadratic warp is made. -/
noncomputable section
namespace AdS5CFT4.Moduli.TenRT.Warped
open Matrix MeasureTheory Set Real
open scoped BigOperators Matrix

abbrev Mat6:=Matrix (Fin (5+1)) (Fin (5+1)) ℝ
/-- Each local actual sphere frame has first column equal to the given
unit sphere point in its genuine Cartesian coordinates. We need
pointwise frames only; no global smooth framing is presumed. -/
structure PhysicalFrame(ω:FiveSphere) where
  O:Mat6
  center:∀i,O i 0=(ω:D3Transverse) i
  ortho:Oᵀ*O=1

structure ScalarGeometry(U:Set Domain) where
  T:Domain→Mat6
  positive:∀x∈U,∀v:Fin (5+1)→ℝ,v≠0→0<pair (T x) v v
  unimodular:∀x∈U,(T x).det=1
  frame:(ω:FiveSphere)→PhysicalFrame ω

def localWarped(L:ℝ){U:Set Domain}(S:ScalarGeometry U)(g:Domain→Gram3)(x:Domain)(ω:FiveSphere):ℝ:=
  sqrt (liftGram (g x) (fiber (S.T x) (S.frame ω).O)
    (delta (S.T x) (S.frame ω).O) L).det

theorem actual_local {L:ℝ}(Lp:0<L){U:Set Domain}(S:ScalarGeometry U)
    (g:Domain→Gram3){x:Domain}(hx:x∈U)(ω:FiveSphere):
    localWarped L S g x ω=L^5*sqrt (g x).det:=by
  have positive:=delta_positive (S.T x) (S.frame ω).O (S.positive x hx) (S.frame ω).ortho
  exact actual_lift5 (g x) (S.T x) (S.frame ω).O Lp positive (S.unimodular x hx) (S.frame ω).ortho

def warpedSliceArea(L:ℝ){U:Set Domain}(S:ScalarGeometry U)(g:Domain→Gram3)(ω:FiveSphere):ℝ:=
  ∫x in U,localWarped L S g x ω
def wrappedArea(L:ℝ){U:Set Domain}(S:ScalarGeometry U)(g:Domain→Gram3):ℝ:=
  ∫ω,warpedSliceArea L S g ω ∂sphereMeasure
def externalArea(U:Set Domain)(g:Domain→Gram3):ℝ:=
  ∫x in U,sqrt (g x).det

theorem true_slice_integrable {L:ℝ}(Lp:0<L){U:Set Domain}(Um:MeasurableSet U)
    (S:ScalarGeometry U)(g:Domain→Gram3)
    (h:IntegrableOn (fun x=>sqrt (g x).det) U)(ω:FiveSphere):
    IntegrableOn (fun x=>localWarped L S g x ω) U:=by
  apply (h.const_mul _).congr
  filter_upwards [ae_restrict_mem (μ:=volume) Um] with x hx
  exact (actual_local Lp S g hx ω).symm

theorem warped_slice_reduction {L:ℝ}(Lp:0<L){U:Set Domain}(Um:MeasurableSet U)
    (S:ScalarGeometry U)(g:Domain→Gram3)(ω:FiveSphere):
    warpedSliceArea L S g ω=L^5*externalArea U g:=by
  unfold warpedSliceArea externalArea
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) Um] with x hx using actual_local Lp S g hx ω

theorem warped_area_reduction {L:ℝ}(Lp:0<L){U:Set Domain}(Um:MeasurableSet U)
    (S:ScalarGeometry U)(g:Domain→Gram3):
    wrappedArea L S g=π^3*L^5*externalArea U g:=by
  unfold wrappedArea
  simp_rw [warped_slice_reduction Lp Um S g]
  rw [integral_const,fiveSphere_area,smul_eq_mul]
  ring

theorem warped_entropy {L G10 G5:ℝ}(Lp:0<L)(G10p:0<G10)(G5p:0<G5)
    (EH:EHZeroModeMatches L G10 G5){U:Set Domain}(Um:MeasurableSet U)
    (S:ScalarGeometry U)(g:Domain→Gram3):
    wrappedArea L S g/(4*G10)=externalArea U g/(4*G5):=by
  rw [warped_area_reduction Lp Um S g,(EHZeroMode_iff_newton Lp G10p G5p).mp EH]
  field_simp [G10p.ne',show Real.pi^3*L^5≠0 by positivity] <;>ring

#print axioms true_slice_integrable
#print axioms warped_area_reduction
#print axioms warped_entropy
end AdS5CFT4.Moduli.TenRT.Warped
