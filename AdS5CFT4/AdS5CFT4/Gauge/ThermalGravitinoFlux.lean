import AdS5CFT4.Gauge.ThermalGravitinoStatic
import AdS5CFT4.Gauge.ThermalDilatinoFlux
import AdS5CFT4.SUSY.SchurKillingBilinear
import AdS5CFT4.Protected.DilatinoAngularNorm
/-! Actual original vector-spinor radial kinetic bilinear, retaining
both transverse vector components. In the physical selected
gamma-traceless sector the gamma triple contracts to the radial
gamma exactly. The two non-independent transverse components are
related by a unitary Clifford product; no scalar absorption
coefficient is inserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalGravitino
open Matrix Complex Finset AdS5CFT4.SUSY.SchurKK
open AdS5CFT4.SUSY.SpinBilinear (left_mul right_mul)
open RNDirac (Ix gamma)
open ThermalDilatino (gram inverseViel)
open AdS5CFT4.Moduli.Black (lapse)
open scoped BigOperators

theorem P_unitary:Pᴴ*P=1:=by
  have H(b:Ix)(hb:b≠4):(gamma b)ᴴ=gamma b:=by
    unfold RNDirac.gamma RNDirac.gammaScale
    rw [if_neg hb,one_smul,AdS5CFT4.Protected.Dilatino.gamma5_hermitian]
  have G2:gamma 2*gamma 2=1:=by rw [RNDirac.gamma_square];simp [RNDirac.eta]
  have G3:gamma 3*gamma 3=1:=by rw [RNDirac.gamma_square];simp [RNDirac.eta]
  unfold P
  rw [Matrix.conjTranspose_neg,Matrix.conjTranspose_mul,H _ (by decide),H _ (by decide),neg_mul_neg,mul_assoc]
  rw [←mul_assoc (gamma 3),G3,one_mul,G2]

lemma P_pair(v:V):
    AdS5CFT4.SUSY.SpinBilinear.pair (P*ᵥv) (P*ᵥv) (gamma 4*gamma 0)=AdS5CFT4.SUSY.SpinBilinear.pair v v (gamma 4*gamma 0):=by
  have H:(gamma 4*gamma 0)*P=P*(gamma 4*gamma 0):=by
    rw [mul_assoc,P_radial,←mul_assoc,P_time,mul_assoc]
  have U:Pᴴ*(gamma 4*gamma 0)*P=gamma 4*gamma 0:=by
    rw [mul_assoc,H,←mul_assoc,P_unitary,one_mul]
  rw [left_mul,right_mul,U]

def radialTriple(a:Ix)(ψ:VectorSpin):V:=∑c:Ix,gamma3 a 0 c*ᵥψ c

theorem actual_radial_triple(a:Ix)(ψ:VectorSpin)(h:selected ψ):
    radialTriple a ψ=gamma 0*ᵥψ a:=by
  obtain ⟨h0,h1,h4,ht⟩:=h
  have F(c:Ix):gamma3 a 0 c*ᵥψ c=
      gamma a*ᵥ(gamma 0*ᵥ(gamma c*ᵥψ c))-
      metric a 0 • (gamma c*ᵥψ c)+metric a c • (gamma 0*ᵥψ c)-
      metric 0 c • (gamma a*ᵥψ c):=by
    rw [gamma3_expand]
    simp only [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec]
  unfold radialTriple
  simp_rw [F,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,←Matrix.mulVec_sum,←smul_sum,metric_sum]
  rw [show (∑c:Ix,gamma c*ᵥψ c)=trace ψ from rfl,ht,h0,Matrix.mulVec_zero]
  fin_cases a <;>simp [RNDirac.eta,h0,h1,h4]

def radialKinetic(L H r:ℝ)(ψ:VectorSpin):ℂ:=
    -((Real.sqrt (-(gram L (lapse L H r) r).det):ℝ):ℂ)*
    ((inverseViel L (lapse L H r) r 0 0:ℝ):ℂ)*
      ∑a:Ix,AdS5CFT4.SUSY.SpinBilinear.pair (ψ a) (radialTriple a ψ) (gamma 4)

theorem actual_radial_kinetic(L H r:ℝ)(v:V):
    radialKinetic L H r (polar v)=2*ThermalDilatino.actualRadialCurrent L H r v:=by
  unfold radialKinetic ThermalDilatino.actualRadialCurrent
  simp_rw [actual_radial_triple _ _ (polar_selected v),right_mul]
  have H:
      (∑a:Ix,AdS5CFT4.SUSY.SpinBilinear.pair (polar v a) (polar v a) (gamma 4*gamma 0))=
        2*AdS5CFT4.SUSY.SpinBilinear.pair v v (gamma 4*gamma 0):=by
    have Z:AdS5CFT4.SUSY.SpinBilinear.pair (0:V) 0 (gamma 4*gamma 0)=0:=by simp [AdS5CFT4.SUSY.SpinBilinear.pair]
    norm_num [Fin.sum_univ_five,polar,Z,P_pair]
    ring
  rw [H]
  have E:AdS5CFT4.SUSY.SpinBilinear.pair v v (gamma 4*gamma 0)=∑i:Spin,star (v i)*((gamma 4*gamma 0)*ᵥv) i:=by
    unfold AdS5CFT4.SUSY.SpinBilinear.pair Matrix.mulVec dotProduct
    simp_rw [Finset.mul_sum]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  rw [E]
  ring

theorem actual_RS_ingress {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)(s:Fin 2)(a:ℂ):
    radialKinetic L H r (physicalMode L H r (ThermalDilatino.sourceSpin s a))= -4*star a*a:=by
  rw [physicalMode,actual_radial_kinetic,ThermalDilatino.actual_flux hl hh hr]
  ring
theorem normalized_RS_ingress {L H r:ℝ}(hl:0<L)(hh:0<H)(hr:H<r)(s:Fin 2)(a:ℂ):
    radialKinetic L H r
      (physicalMode L H r (ThermalDilatino.sourceSpin s (a/(ThermalDilatino.sourceCoefficient L H:ℂ))))=
        -4*((Real.pi*AdS5CFT4.Moduli.Black.hawkingT L H/Real.sqrt 2)^3:ℝ)*star a*a:=by
  rw [physicalMode,actual_radial_kinetic,ThermalDilatino.actual_source_flux hl hh hr]
  push_cast;ring

#print axioms actual_radial_triple
#print axioms actual_radial_kinetic
#print axioms normalized_RS_ingress
end AdS5CFT4.Gauge.ThermalGravitino
