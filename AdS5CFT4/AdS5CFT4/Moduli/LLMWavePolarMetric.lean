import AdS5CFT4.Moduli.LLMCircularGeometry
/-! The true stationary axisymmetric LLM metric in polar coordinates
(t,φ,r,y). Invert its time-angle block including shift V, not a
static diagonal replacement. Both internal S³ factors will enter
the 10d scalar operator through their actual warped Gram matrices. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Wave
open Matrix Real Finset
open scoped Matrix BigOperators

abbrev BaseIx:=Fin 2 ⊕ Fin 2
abbrev BaseMat:=Matrix BaseIx BaseIx ℝ
abbrev Mat2:=Matrix (Fin 2) (Fin 2) ℝ

def timeBlock(A r V:ℝ):Mat2:=!![-A,-A*V;-A*V,r^2/A-A*V^2]
def timeInverse(A r V:ℝ):Mat2:=!![-A⁻¹+A*V^2/r^2,-A*V/r^2;-A*V/r^2,A/r^2]
def radialBlock(A:ℝ):Mat2:=diagonal (fun _=>A⁻¹)
def radialInverse(A:ℝ):Mat2:=diagonal (fun _=>A)
def baseMetric(A r V:ℝ):BaseMat:=fromBlocks (timeBlock A r V) 0 0 (radialBlock A)
def baseInverse(A r V:ℝ):BaseMat:=fromBlocks (timeInverse A r V) 0 0 (radialInverse A)

theorem time_det {A:ℝ}(An:A≠0)(r V:ℝ):(timeBlock A r V).det= -r^2:=by
  rw [timeBlock,det_fin_two_of]
  field_simp [An] <;>ring

theorem time_inv {A r:ℝ}(An:A≠0)(rn:r≠0)(V:ℝ):
    timeBlock A r V*timeInverse A r V=1 ∧ timeInverse A r V*timeBlock A r V=1:=by
  constructor <;>ext i j <;>fin_cases i <;>fin_cases j <;>
    simp [timeBlock,timeInverse,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
    field_simp [An,rn] <;>ring

theorem radial_inv {A:ℝ}(An:A≠0):radialBlock A*radialInverse A=1 ∧ radialInverse A*radialBlock A=1:=by
  simp [radialBlock,radialInverse,Matrix.diagonal_mul_diagonal,An,Matrix.diagonal_one]

theorem base_inv {A r:ℝ}(An:A≠0)(rn:r≠0)(V:ℝ):
    baseMetric A r V*baseInverse A r V=1 ∧ baseInverse A r V*baseMetric A r V=1:=by
  obtain ⟨h₁,h₂⟩:=time_inv An rn V
  obtain ⟨g₁,g₂⟩:=radial_inv An
  simp [baseMetric,baseInverse,Matrix.fromBlocks_multiply,h₁,h₂,g₁,g₂,Matrix.fromBlocks_one]

theorem base_det {A:ℝ}(An:A≠0)(r V:ℝ):(baseMetric A r V).det= -r^2/A^2:=by
  rw [baseMetric,det_fromBlocks_zero₂₁,time_det An,radialBlock,det_diagonal,Fin.prod_univ_two]
  field_simp [An] <;>ring

def tφ(v:BaseIx→ℝ):ℝ:=v (Sum.inl 0)
def φ(v:BaseIx→ℝ):ℝ:=v (Sum.inl 1)
def rTan(v:BaseIx→ℝ):ℝ:=v (Sum.inr 0)
def yTan(v:BaseIx→ℝ):ℝ:=v (Sum.inr 1)

theorem actual_base_pair(A r V:ℝ)(v w:BaseIx→ℝ):
    dotProduct v (baseMetric A r V *ᵥ w)=
    -A*(tφ v+V*φ v)*(tφ w+V*φ w)+
      (rTan v*rTan w+yTan v*yTan w+r^2*φ v*φ w)/A:=by
  simp [baseMetric,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,
    timeBlock,radialBlock,tφ,φ,rTan,yTan,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.diagonal_apply]
  ring

/-- Binding to the original checked polar LLM metric: the physical
azimuth jet is dφ=dψ+dt in the chart used in normMetric. Here v,w
carry the direct LLM-coordinate components. -/
theorem physical_warp_pos {y z:ℝ}(yp:0<y)(zl:-(1/2)<z)(zu:z<1/2):
    0<hInv y z ∧ 0<spherePlus y z ∧ 0<sphereMinus y z ∧
    spherePlus y z*sphereMinus y z=y^2:=by
  have P:0<1+2*z:=by linarith
  have M:0<1-2*z:=by linarith
  have D:0<1-4*z^2:=by nlinarith [mul_pos P M]
  refine ⟨by unfold hInv;positivity,by unfold spherePlus;positivity,by unfold sphereMinus;positivity,?_⟩
  unfold spherePlus sphereMinus
  rw [show y*sqrt ((1+2*z)/(1-2*z))*(y*sqrt ((1-2*z)/(1+2*z)))=
    y^2*(sqrt ((1+2*z)/(1-2*z))*sqrt ((1-2*z)/(1+2*z))) by ring,
    ←sqrt_mul (by positivity),show ((1+2*z)/(1-2*z))*((1-2*z)/(1+2*z))=1 by field_simp,
    sqrt_one,mul_one]

#print axioms base_inv
#print axioms base_det
#print axioms actual_base_pair
#print axioms physical_warp_pos
end AdS5CFT4.Moduli.LLM.Wave
