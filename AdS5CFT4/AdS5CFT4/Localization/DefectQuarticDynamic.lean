import AdS5CFT4.Localization.DefectQuarticPoisson
import AdS5CFT4.Localization.DefectQuarticSource
/-! # Non-topological single R tensor at arbitrary separated χ
Use actual mutually orthogonal unit real polarizations e₁,e₁,e₂,e₂
to isolate δ₁₂δ₃₄. The boundary frame is (0,χ,1,∞). The
original NG source coefficient is evaluated with six actual
Poisson gradient contractions; no Ward-based inference or
closed literature formula for the interacting amplitude.
-/
open Real Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticDynamic
open DefectQuarticSource DefectQuarticLegs

def leg(t z x:ℝ):I→ℝ:=![K 0 z x,K t z x,K 1 z x,infLeg z x]
def dotGrad(t z x:ℝ):Form:=fun i j ↦z^2*(deriv (fun v ↦leg t z v i) x*deriv (fun v ↦leg t z v j) x+
  deriv (fun v ↦leg t v x i) z*deriv (fun v ↦leg t v x j) z)
def pol:I→Fin 5→ℝ:=![![1,0,0,0,0],![1,0,0,0,0],![0,1,0,0,0],![0,1,0,0,0]]
def Rbil:Form:=fun i j ↦∑k:Fin 5,pol i k*pol j k
def B:Form:=!![1,1,0,0;1,1,0,0;0,0,1,1;0,0,1,1]

theorem actual_B:Rbil=B:=by
  funext i j;fin_cases i <;>fin_cases j <;>norm_num [Rbil,pol,B,Fin.sum_univ_succ]
theorem B_sym(i j:I):Rbil i j=Rbil j i:=by
  rw [actual_B];fin_cases i <;>fin_cases j <;>rfl
theorem D_sym(t z x:ℝ)(i j:I):dotGrad t z x i j=dotGrad t z x j i:=by unfold dotGrad;ring
theorem d01(t z x:ℝ):dotGrad t z x 0 1=grad 0 t z x:=rfl
theorem d02(t z x:ℝ):dotGrad t z x 0 2=grad 0 1 z x:=rfl
theorem d12(t z x:ℝ):dotGrad t z x 1 2=grad t 1 z x:=rfl
theorem d03(t z x:ℝ):dotGrad t z x 0 3=gradInf 0 z x:=rfl
theorem d13(t z x:ℝ):dotGrad t z x 1 3=gradInf t z x:=rfl
theorem d23(t z x:ℝ):dotGrad t z x 2 3=gradInf 1 z x:=rfl
def original(t z x:ℝ):ℝ:=coefficient (leg t z x) Rbil (dotGrad t z x)/z^2

def D(a z:ℝ):ℝ:=z^2+a^2
def raw(t a b d z:ℝ):ℝ:=3*z^2/(D a z*D b z*D d z)-
  2*(z^4/((D a z)^2*D b z*(D d z)^2)+z^4/(D a z*(D b z)^2*D d z)+
     z^4/((D a z)^2*D b z*D d z)+(1-t)^2*z^4/(D a z*(D b z)^2*(D d z)^2))+
  8*(1-t)*z^6/((D a z)^2*(D b z)^2*(D d z)^2)

theorem literal_channel {z:ℝ}(Z:0<z)(t x:ℝ):original t z x=raw t x (x-t) (x-1) z:=by
  rw [original,three_pairings _ _ _ B_sym (D_sym t z x),actual_B]
  unfold channel
  simp [B,leg,infLeg]
  simp only [D_sym t z x 1 0,D_sym t z x 2 0,D_sym t z x 3 0,D_sym t z x 2 1,D_sym t z x 3 1,D_sym t z x 3 2,
    d01,d02,d03,d12,d13,d23]
  rw [grad_pair Z,grad_pair Z,grad_pair Z,grad_infinity Z,grad_infinity Z,grad_infinity Z]
  have A:=den_pos Z 0 x;have B:=den_pos Z t x;have C:=den_pos Z 1 x
  have H₀:den 0 z x=D x z:=by unfold den D;ring
  have H₁:den t z x=D (x-t) z:=rfl
  have H₂:den 1 z x=D (x-1) z:=rfl
  rw [H₀] at A;rw [H₁] at B;rw [H₂] at C
  unfold raw K
  rw [H₀,H₁,H₂]
  field_simp [Z.ne',A.ne',B.ne',C.ne'] <;>ring
theorem raw_abs(t a b d z:ℝ):raw t a b d z=raw t |a| |b| |d| z:=by
  unfold raw D; simp only [sq_abs]

#print axioms actual_B
#print axioms literal_channel
end AdS5CFT4.Localization.DefectQuarticDynamic
