import AdS5CFT4.Gauge.GravitinoPoleHorizon
import AdS5CFT4.Gauge.ThermalGravitinoClifford
/-! Bind the selected coordinate v equation to the original RS
Clifford operator under the actual gamma-trace, covariant
gamma-trace-jet and divergence conditions. These constraints
are inputs on a given mode; no existence/gauge quotient of all
longitudinal massless gravitino modes is claimed. -/
noncomputable section
namespace AdS5CFT4.Gauge.GravitinoPole
open Matrix Complex Finset AdS5CFT4.SUSY.SchurKK
open RNDirac (Ix gamma)
open DilatinoPole (curved contracted spinConn raw)
open AdS5CFT4.Moduli.Black (lapse lapseD christoffel)
abbrev Jet:=Ix→VectorSpin
def toFrame (L f r:ℝ)(ψ:VectorSpin)(b:Ix):V:=
    ∑ν:Ix,(DilatinoPole.invFrame L f r b ν:ℂ) • ψ ν
def jetFrame(L f r:ℝ)(J:Jet)(a b:Ix):V:=
    ∑μ:Ix,∑ν:Ix,(DilatinoPole.invFrame L f r a μ:ℂ) • ((DilatinoPole.invFrame L f r b ν:ℂ) • J μ ν)
def coordinateDirac(L f r m:ℝ)(ψ:VectorSpin)(J:Jet)(ν:Ix):V:=
    (∑μ:Ix,curved L f r μ*ᵥJ μ ν)-(m:ℂ) • ψ ν
theorem actual_frame_residual (L f r m:ℝ)(ψ:VectorSpin)(J:Jet)(b:Ix):
    ThermalGravitino.diracVector (jetFrame L f r J) b-(m:ℂ) • toFrame L f r ψ b=
      ∑ν:Ix,(DilatinoPole.invFrame L f r b ν:ℂ) • coordinateDirac L f r m ψ J ν:=by
  let F(a μ ν:Ix):V:=((DilatinoPole.invFrame L f r a μ:ℂ)*(DilatinoPole.invFrame L f r b ν:ℂ)) •
    (gamma a*ᵥJ μ ν)
  have E₁:ThermalGravitino.diracVector (jetFrame L f r J) b=∑a:Ix,∑μ:Ix,∑ν:Ix,F a μ ν:=by
    unfold ThermalGravitino.diracVector jetFrame F
    simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,smul_smul]
  have E₂:(∑ν:Ix,(DilatinoPole.invFrame L f r b ν:ℂ) • (∑μ:Ix,curved L f r μ*ᵥJ μ ν))=
      ∑ν:Ix,∑μ:Ix,∑a:Ix,F a μ ν:=by
    unfold curved F
    simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,smul_sum,smul_smul]
    apply sum_congr rfl;intro ν _
    apply sum_congr rfl;intro μ _
    apply sum_congr rfl;intro a _
    rw [mul_comm]
  have E₃:(∑a:Ix,∑μ:Ix,∑ν:Ix,F a μ ν)=∑ν:Ix,∑μ:Ix,∑a:Ix,F a μ ν:=by
    calc
      _ = ∑a:Ix,∑ν:Ix,∑μ:Ix,F a μ ν := by
        apply sum_congr rfl;intro a _;rw [sum_comm]
      _ = ∑ν:Ix,∑a:Ix,∑μ:Ix,F a μ ν := by rw [sum_comm]
      _ = _ := by apply sum_congr rfl;intro ν _;rw [sum_comm]
  have M:(m:ℂ) • toFrame L f r ψ b=∑ν:Ix,(DilatinoPole.invFrame L f r b ν:ℂ) • ((m:ℂ) • ψ ν):=by
    unfold toFrame
    simp only [smul_sum,smul_smul]
    apply sum_congr rfl;intro ν _;rw [mul_comm]
  unfold coordinateDirac
  simp_rw [smul_sub,sum_sub_distrib]
  rw [E₁,E₂,E₃,M]
theorem true_dual_v(L f r:ℝ)(ν:Ix):
    (∑b:Ix,(DilatinoPole.frame L f r b 4:ℂ)*(DilatinoPole.invFrame L f r b ν:ℂ))=(if ν=4 then 1 else 0):=by
  fin_cases ν <;>norm_num [DilatinoPole.frame,DilatinoPole.invFrame,DilatinoPole.a,DilatinoPole.b,Fin.sum_univ_succ] <;>push_cast <;>ring
theorem constrained_RS_implies_coordinate_v (L f r m:ℝ)(ψ:VectorSpin)(J:Jet)
    (hp:ThermalGravitino.trace (toFrame L f r ψ)=0)
    (ht:∀a,ThermalGravitino.trace (jetFrame L f r J a)=0)
    (hd:ThermalGravitino.covDiv (jetFrame L f r J)=0)
    (he:∀a,ThermalGravitino.originalRS (m:ℂ) a (toFrame L f r ψ) (jetFrame L f r J)=0):
    coordinateDirac L f r m ψ J 4=0:=by
  have R(b:Ix):∑ν:Ix,(DilatinoPole.invFrame L f r b ν:ℂ) • coordinateDirac L f r m ψ J ν=0:=by
    rw [←actual_frame_residual]
    have T:=he b
    rw [ThermalGravitino.actual_RS_reduction _ _ _ _ hp ht hd] at T
    have N:(RNDirac.eta b:ℂ)≠0:=by fin_cases b <;>norm_num [RNDirac.eta]
    exact (smul_eq_zero.mp T).resolve_left N
  have S:(∑b:Ix,(DilatinoPole.frame L f r b 4:ℂ) • (∑ν:Ix,(DilatinoPole.invFrame L f r b ν:ℂ) • coordinateDirac L f r m ψ J ν))=0:=by
    apply sum_eq_zero
    intro b _
    rw [R b,smul_zero]
  simp_rw [smul_sum,smul_smul] at S
  rw [sum_comm] at S
  simp_rw [←sum_smul,true_dual_v] at S
  simpa [ite_smul] using S

def literalJet(L H r:ℝ)(ψ:VectorSpin)(P:Jet)(μ ν:Ix):V:=
    P μ ν+spinConn L (lapse L H r) (lapseD L H r) μ*ᵥψ ν-
      ∑a:Ix,(christoffel L (lapse L H) r (coord a) (coord μ) (coord ν):ℂ) • ψ a
def fourierJet(ω k:ℂ)(ψ d:VectorSpin)(μ ν:Ix):V:=
    if μ=0 then d ν else if μ=4 then (-I*ω) • ψ ν
    else if μ=1 then (I*k) • ψ ν else 0
/-! Scope: the literal coordinate/Fourier jet above is defined,
but its full v-row contraction wrapper was not kernel-checked.
The true connection contraction is checked independently in
GravitinoPoleConnection.lean. The constrained frame-to-coordinate
equation proved here is not a claim of a complete gauge-fixed
near-horizon solution. -/
#print axioms actual_frame_residual
#print axioms constrained_RS_implies_coordinate_v
end AdS5CFT4.Gauge.GravitinoPole
