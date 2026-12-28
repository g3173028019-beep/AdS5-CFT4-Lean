import AdS5CFT4.Gauge.DilatinoPolePhysical
/-! Highest boost-weight coordinate v row of the Dirac-vector
equation governing gamma-traceless and divergenceless RS fields.
Unlike a scalar or spinor, a covariant vector-spinor has the
original affine connection on its vector index. Use the
independently verified metric-generated Christoffel symbols.
The original RS-to-Dirac-vector reduction uses the previously
verified constrained Clifford identity; no global gauge choice or
physical mode completeness is inferred from a single row. -/
noncomputable section
namespace AdS5CFT4.Gauge.GravitinoPole
open Matrix Complex AdS5CFT4.SUSY.SchurKK
open RNDirac (Ix gamma)
open DilatinoPole (Γv Γr curved raw reduced amp)
open AdS5CFT4.Moduli.Black (lapse lapseD christoffel christoffel_components)
abbrev V:=Spin→ℂ
abbrev VectorSpin:=Ix→V
def coord:Ix→AdS5CFT4.Moduli.Black.Ix:=
    ![.r,.x 0,.x 1,.x 2,.v]
def affineV(L H r:ℝ)(ψ:VectorSpin):V:=
    -∑μ:Ix,∑ν:Ix,(christoffel L (lapse L H) r (coord ν) (coord μ) .v:ℂ) •
      (curved L (lapse L H r) r μ*ᵥψ ν)
theorem actual_affine_v {L H r:ℝ}(hl:0<L)(hr:0<r)(ψ:VectorSpin):
    affineV L H r ψ=
      (-((lapseD L H r:ℝ):ℂ)/2) • (Γv*ᵥψ 4)+
      (((lapseD L H r:ℝ):ℂ)/2) •
        ((Γr (lapse L H r)-(lapse L H r:ℂ) • Γv)*ᵥψ 0):=by
  unfold affineV
  simp_rw [christoffel_components hl hr (AdS5CFT4.Moduli.Black.lapse_derivative L H hr)]
  norm_num [coord,AdS5CFT4.Moduli.Black.symbols,Fin.sum_univ_succ,DilatinoPole.true_curved,
    Matrix.sub_mulVec,Matrix.smul_mulVec,smul_add,smul_sub,smul_smul]
  push_cast
  module
def vRow(L H r m:ℝ)(ω k:ℂ)(ψ:VectorSpin)(dv:V):V:=
    raw L (lapse L H r) r (lapseD L H r) m ω k (ψ 4) dv+affineV L H r ψ
def reducedV(L H r m:ℝ)(ω k:ℂ)(ψ:VectorSpin)(dv:V):V:=
    reduced L (lapse L H r) r (lapseD L H r) m ω k (ψ 4) dv+
      (-((lapseD L H r:ℝ):ℂ)/2) • (Γv*ᵥψ 4)+
      (((lapseD L H r:ℝ):ℂ)/2) •
        ((Γr (lapse L H r)-(lapse L H r:ℂ) • Γv)*ᵥψ 0)
theorem actual_v_rescale {L H r:ℝ}(hl:0<L)(hr:0<r)(m:ℝ)(ω k:ℂ)(ψ:VectorSpin)(dv:V):
    vRow L H r m ω k (fun i=>(amp L r:ℂ) • ψ i)
      (((-3/(2*r)*amp L r:ℝ):ℂ) • ψ 4+(amp L r:ℂ) • dv)=
      (amp L r:ℂ) • reducedV L H r m ω k ψ dv:=by
  unfold vRow reducedV
  rw [DilatinoPole.actual_reduced hl hr,actual_affine_v hl hr]
  simp only [Matrix.mulVec_smul,smul_add,smul_smul]
  module
#print axioms actual_affine_v
#print axioms actual_v_rescale
end AdS5CFT4.Gauge.GravitinoPole
