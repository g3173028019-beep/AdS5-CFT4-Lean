import AdS5CFT4.Gauge.KKNonAbelianAngular
import AdS5CFT4.Protected.KKVectorSourceUnit
/-! Genuine metric-only ten-dimensional Einstein-Hilbert KK
Yang-Mills reduction in the unit angular source normalization.
The fixed round metric volume and original connection curvature
were checked independently. This is one third of the physical
massless vector kinetic coefficient at the linear level; the
nonlinear five-form completion is not inferred from matching it.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open MeasureTheory Matrix Real Filter AdS5CFT4.Moduli
open scoped BigOperators Topology
open AdS5CFT4.Protected.KK.RVector (inverseCoupling newton measured_kinetic reducedVector)

def metricTenAction(L G10:ℝ)(B:Conn)(D:X→Conn)(ε:X→ℝ):ℝ:=
    L^5/(16*π*G10)*(-L^2/4)*(∫ω:FiveSphere,curvatureEnergy B D ε (fun i=>ω.val i) ∂sphereMeasure)
def metricFiveAction(L G:ℝ)(B:Conn)(D:X→Conn)(ε:X→ℝ):ℝ:=
    -L^2/(12*16*π*G)*YMnorm B D ε
def metricInverseCoupling(L G:ℝ):ℝ:=L^3/(48*π*G)

theorem actual_metric_EH_reduction {L G10 G5:ℝ}(hL:0<L)(ht:0<G10)(hG:0<G5)
    (r:EHZeroModeMatches L G10 G5)(B:Conn)(D:X→Conn)(ε:X→ℝ)
    (hb:∀μ,skew (B μ))(hd:∀μ ν,skew (D μ ν)):
    metricTenAction L G10 B D ε=metricFiveAction L G5 B D ε:=by
  unfold metricTenAction metricFiveAction
  rw [actual_curvature_angular_integral B D ε hb hd,(EHZeroMode_iff_newton hL ht hG).mp r]
  field_simp [hL.ne',ht.ne',pi_ne_zero]
  <;>ring
theorem actual_metric_gauge_normalization(L G:ℝ)(B:Conn)(D:X→Conn)(ε:X→ℝ):
    metricFiveAction L G B D ε= -metricInverseCoupling L G/(4*L)*YMnorm B D ε:=by
  by_cases h:L=0
  · subst L;simp [metricFiveAction,metricInverseCoupling]
  · unfold metricFiveAction metricInverseCoupling
    field_simp [h]
    <;> ring

theorem metric_one_third_full_linear(L G:ℝ):
    metricInverseCoupling L G=inverseCoupling L G/3:=by
  unfold inverseCoupling
  rw [measured_kinetic]
  unfold newton metricInverseCoupling
  ring
theorem actual_D3_metric_normalization {gs α L G10 G5 r:ℝ}(hg:0<gs)(ha:0<α)(hL:0<L)(ht:0<G10)(hG:0<G5)(hr:0<r)
    (N:ℕ)(flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:EHZeroModeMatches L G10 G5):
    metricInverseCoupling L G5=(N:ℝ)^2/(24*π^2):=by
  rw [metric_one_third_full_linear,(AdS5CFT4.Protected.KK.RVector.physical_source hg ha hL ht hG hr N flux iib red).1]
  ring

def dPart(D:X→Conn)(μ ν:X):Mat:=D μ ν-D ν μ
def nonabelianPart(B:Conn)(μ ν:X):Mat:=B μ*B ν-B ν*B μ
def Bscale(B:Conn)(t:ℝ):Conn:=fun μ=>t•B μ
def Dscale(D:X→Conn)(t:ℝ):X→Conn:=fun μ ν=>t•D μ ν

theorem actual_scaled_curvature(B:Conn)(D:X→Conn)(t:ℝ)(μ ν:X):
    curvature (Bscale B t) (Dscale D t) μ ν=t•dPart D μ ν+t^2•nonabelianPart B μ ν:=by
  unfold curvature Bscale Dscale dPart nonabelianPart
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_sub,pow_two]
  abel

theorem norm_expand(A B:Mat)(t:ℝ):
    adjointNorm (t•A+t^2•B) (t•A+t^2•B)=
      t^2*adjointNorm A A+2*t^3*adjointNorm A B+t^4*adjointNorm B B:=by
  unfold adjointNorm
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  rw [Matrix.trace_mul_comm B A]
  ring

def MaxwellNorm(D:X→Conn)(ε:X→ℝ):ℝ:=∑μ:X,∑ν:X,ε μ*ε ν*adjointNorm (dPart D μ ν) (dPart D μ ν)
def cubicNorm(B:Conn)(D:X→Conn)(ε:X→ℝ):ℝ:=
    ∑μ:X,∑ν:X,ε μ*ε ν*adjointNorm (dPart D μ ν) (nonabelianPart B μ ν)
def quarticNorm(B:Conn)(ε:X→ℝ):ℝ:=
    ∑μ:X,∑ν:X,ε μ*ε ν*adjointNorm (nonabelianPart B μ ν) (nonabelianPart B μ ν)

theorem actual_YMnorm_polynomial(B:Conn)(D:X→Conn)(ε:X→ℝ)(t:ℝ):
    YMnorm (Bscale B t) (Dscale D t) ε=t^2*MaxwellNorm D ε+
      2*t^3*cubicNorm B D ε+t^4*quarticNorm B ε:=by
  unfold YMnorm MaxwellNorm cubicNorm quarticNorm
  simp_rw [actual_scaled_curvature,norm_expand,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  ring

theorem scaled_skew(B:Conn)(hb:∀μ,skew (B μ))(t:ℝ)(μ:X):skew (Bscale B t μ):=by
  intro i j
  simp only [Bscale,Matrix.smul_apply,smul_eq_mul]
  rw [hb μ i j]
  ring
theorem scaled_D_skew(D:X→Conn)(hd:∀μ ν,skew (D μ ν))(t:ℝ)(μ ν:X):skew (Dscale D t μ ν):=by
  intro i j
  simp only [Dscale,Matrix.smul_apply,smul_eq_mul]
  rw [hd μ ν i j]
  ring

theorem actual_ten_EH_polynomial {L G10 G5:ℝ}(hL:0<L)(ht:0<G10)(hG:0<G5)
    (r:EHZeroModeMatches L G10 G5)(B:Conn)(D:X→Conn)(ε:X→ℝ)
    (hb:∀μ,skew (B μ))(hd:∀μ ν,skew (D μ ν))(t:ℝ):
    metricTenAction L G10 (Bscale B t) (Dscale D t) ε=
      -L^2/(12*16*π*G5)*(t^2*MaxwellNorm D ε+2*t^3*cubicNorm B D ε+t^4*quarticNorm B ε):=by
  rw [actual_metric_EH_reduction hL ht hG r _ _ _ (scaled_skew B hb t) (scaled_D_skew D hd t)]
  unfold metricFiveAction
  rw [actual_YMnorm_polynomial]

#print axioms actual_metric_EH_reduction
#print axioms actual_D3_metric_normalization
#print axioms actual_ten_EH_polynomial
end AdS5CFT4.Gauge.KKNonAbelian
