import AdS5CFT4.Moduli.LLMWavePolarMetric
/-! Actual 4+3+3 LLM metric with arbitrary angular coordinate
Gram matrices of the two round S³ factors. The volume owes its
simple y³ factor to the exact product of their physical radii,
not to an unwarped 4d wave operator. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Wave
open Matrix Real
open scoped Matrix BigOperators

abbrev SphereMat:=Matrix (Fin 3) (Fin 3) ℝ
abbrev AngIx:=Fin 3 ⊕ Fin 3
abbrev AngMat:=Matrix AngIx AngIx ℝ
abbrev TenIx:=BaseIx ⊕ AngIx
abbrev TenMat:=Matrix TenIx TenIx ℝ

def angularMetric(P M:ℝ)(Gp Gm:SphereMat):AngMat:=fromBlocks (P • Gp) 0 0 (M • Gm)
def angularInverse(P M:ℝ)(Ip Im:SphereMat):AngMat:=fromBlocks (P⁻¹ • Ip) 0 0 (M⁻¹ • Im)
def tenMetric(A r V P M:ℝ)(Gp Gm:SphereMat):TenMat:=
  fromBlocks (baseMetric A r V) 0 0 (angularMetric P M Gp Gm)
def tenInverse(A r V P M:ℝ)(Ip Im:SphereMat):TenMat:=
  fromBlocks (baseInverse A r V) 0 0 (angularInverse P M Ip Im)

theorem angular_inverse {P M:ℝ}(Pn:P≠0)(Mn:M≠0)(Gp Gm Ip Im:SphereMat)
    (hp:Gp*Ip=1)(hm:Gm*Im=1):angularMetric P M Gp Gm*angularInverse P M Ip Im=1:=by
  simp [angularMetric,angularInverse,Matrix.fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,
    smul_smul,hp,hm,Pn,Mn,Matrix.fromBlocks_one]

theorem actual_ten_inverse {A r P M:ℝ}(An:A≠0)(rn:r≠0)(Pn:P≠0)(Mn:M≠0)(V:ℝ)
    (Gp Gm Ip Im:SphereMat)(hp:Gp*Ip=1)(hm:Gm*Im=1):
    tenMetric A r V P M Gp Gm*tenInverse A r V P M Ip Im=1:=by
  simp [tenMetric,tenInverse,Matrix.fromBlocks_multiply,(base_inv An rn V).1,
    angular_inverse Pn Mn Gp Gm Ip Im hp hm,Matrix.fromBlocks_one]

theorem true_ten_det {A:ℝ}(An:A≠0)(r V P M:ℝ)(Gp Gm:SphereMat):
    (tenMetric A r V P M Gp Gm).det=(-r^2/A^2)*P^3*M^3*Gp.det*Gm.det:=by
  rw [tenMetric,det_fromBlocks_zero₂₁,base_det An,angularMetric,det_fromBlocks_zero₂₁,
    det_smul,det_smul,Fintype.card_fin]
  ring

def density(A r y:ℝ):ℝ:=r*y^3/A
def angularVolume(Gp Gm:SphereMat):ℝ:=sqrt Gp.det*sqrt Gm.det

theorem true_volume {A r y P M:ℝ}(Ap:0<A)(rp:0<r)(yp:0<y)(pm:P*M=y^2)(V:ℝ)
    (Gp Gm:SphereMat)(gp:0<Gp.det)(gm:0<Gm.det):
    sqrt (-(tenMetric A r V P M Gp Gm).det)=density A r y*angularVolume Gp Gm:=by
  rw [true_ten_det Ap.ne',show -((-r^2/A^2)*P^3*M^3*Gp.det*Gm.det)=
    (r/A)^2*(P*M)^3*(Gp.det*Gm.det) by ring,pm,
      show (r/A)^2*(y^2)^3=(density A r y)^2 by unfold density;ring,
      sqrt_mul (sq_nonneg _),sqrt_sq (by unfold density;positivity),sqrt_mul gp.le,angularVolume]

def weightedTime(A r y V:ℝ):Mat2:=!![r*y^3*(V^2/r^2-1/A^2),-y^3*V/r;-y^3*V/r,y^3/r]
def weightedRadial(r y:ℝ):Mat2:=diagonal (fun _=>r*y^3)

theorem weighted_time {A r:ℝ}(An:A≠0)(rn:r≠0)(y V:ℝ):
    density A r y • timeInverse A r V=weightedTime A r y V:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [density,timeInverse,weightedTime,Matrix.smul_apply,smul_eq_mul] <;>
    field_simp [An,rn] <;>ring

theorem weighted_radial {A:ℝ}(An:A≠0)(r y:ℝ):
    density A r y • radialInverse A=weightedRadial r y:=by
  ext i j
  by_cases h:i=j <;>simp [density,radialInverse,weightedRadial,Matrix.smul_apply,Matrix.diagonal_apply,h,An]

theorem physical_ten_volume {r y z:ℝ}(rp:0<r)(yp:0<y)(zl:-(1/2)<z)(zu:z<1/2)(V:ℝ)
    (Gp Gm:SphereMat)(gp:0<Gp.det)(gm:0<Gm.det):
    sqrt (-(tenMetric (hInv y z) r V (spherePlus y z) (sphereMinus y z) Gp Gm).det)=
      density (hInv y z) r y*angularVolume Gp Gm:=by
  obtain ⟨ha,_,_,pm⟩:=physical_warp_pos yp zl zu
  exact true_volume ha rp yp pm V Gp Gm gp gm

#print axioms actual_ten_inverse
#print axioms true_ten_det
#print axioms physical_ten_volume
#print axioms weighted_time
#print axioms weighted_radial
end AdS5CFT4.Moduli.LLM.Wave
