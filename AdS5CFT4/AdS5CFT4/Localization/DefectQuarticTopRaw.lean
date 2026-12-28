import AdS5CFT4.Localization.DefectQuarticSource
import AdS5CFT4.Localization.DefectQuarticLegs
/-! # Genuine separated topological projection of the quartic source
Choose boundary times t=(-1,0,1,∞), four DISTINCT points of the
compactified line. The fourth scalar and null polarization are
weight-rescaled at infinity. Use actual gradient derivatives and
the actual four-source polynomial coefficient, not the published
closed correlator. Derive the finite rational integrand. In the
topological projection all products of the two squared-distance
corrections cancel, leaving the simplified kernel.
-/
open Matrix Complex Finset Real
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticTopRaw
open DefectQuarticSource DefectQuarticLegs

def leg(z x:ℝ):I→ℝ:=![K (-1) z x,K 0 z x,K 1 z x,infLeg z x]
def dotGrad(z x:ℝ):Form:=fun i j↦z^2*(deriv (fun v ↦leg z v i) x*deriv (fun v ↦leg z v j) x+
  deriv (fun v ↦leg v x i) z*deriv (fun v ↦leg v x j) z)
def pol:I→Fin 5→ℂ:=![eps (-1),eps 0,eps 1,epsInf]
def Rbil:Form:=fun i j ↦(bil (pol i) (pol j)).re
def B:Form:=!![0,-1/2,-2,-1/2;-1/2,0,-1/2,-1/2;-2,-1/2,0,-1/2;-1/2,-1/2,-1/2,0]

theorem actual_B:Rbil=B:=by
  funext i j;fin_cases i <;>fin_cases j <;>
    simp [Rbil,B,pol,bil,eps,epsInf,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,Complex.normSq_apply] <;>norm_num

theorem B_sym(i j:I):Rbil i j=Rbil j i:=by
  rw [actual_B]
  fin_cases i <;>fin_cases j <;>rfl

theorem D_sym(z x:ℝ)(i j:I):dotGrad z x i j=dotGrad z x j i:=by unfold dotGrad;ring

theorem d01(z x:ℝ):dotGrad z x 0 1=grad (-1) 0 z x:=rfl
theorem d02(z x:ℝ):dotGrad z x 0 2=grad (-1) 1 z x:=rfl
theorem d12(z x:ℝ):dotGrad z x 1 2=grad 0 1 z x:=rfl
theorem d03(z x:ℝ):dotGrad z x 0 3=gradInf (-1) z x:=rfl
theorem d13(z x:ℝ):dotGrad z x 1 3=gradInf 0 z x:=rfl
theorem d23(z x:ℝ):dotGrad z x 2 3=gradInf 1 z x:=rfl

def original(z x:ℝ):ℝ:=coefficient (leg z x) Rbil (dotGrad z x)/z^2

def A(w x:ℝ):ℝ:=(x+1)^2+w
def rightDen(w x:ℝ):ℝ:=(x-1)^2+w
def M(w x:ℝ):ℝ:=x^2+w
def base(w x:ℝ):ℝ:=w/(A w x*M w x*rightDen w x)
def rational(w x:ℝ):ℝ:=base w x*
  (9/2-5/2*w*(1/(A w x*M w x)+1/rightDen w x+1/A w x+1/(M w x*rightDen w x))
      -4*w/(A w x*rightDen w x)-w/M w x)
theorem denominators {w:ℝ}(W:0<w)(x:ℝ):0<A w x ∧0<M w x ∧0<rightDen w x:=by
  unfold A M rightDen;exact ⟨by positivity,by positivity,by positivity⟩

theorem literal_projection {z:ℝ}(Z:0<z)(x:ℝ):original z x=rational (z^2) x:=by
  rw [original,three_pairings _ _ _ B_sym (D_sym z x),actual_B]
  unfold channel
  simp [B,leg,infLeg]
  simp only [D_sym z x 1 0,D_sym z x 2 0,D_sym z x 3 0,D_sym z x 2 1,D_sym z x 3 1,D_sym z x 3 2,
    d01,d02,d03,d12,d13,d23]
  rw [grad_pair Z,grad_pair Z,grad_pair Z,grad_infinity Z,grad_infinity Z,grad_infinity Z]
  have P:=den_pos Z (-1) x
  have Q:=den_pos Z 0 x
  have R:=den_pos Z 1 x
  have H:=denominators (sq_pos_of_pos Z) x
  have E₁:den (-1) z x=A (z^2) x:=by unfold den A;ring
  have E₂:den 0 z x=M (z^2) x:=by unfold den M;ring
  have E₃:den 1 z x=rightDen (z^2) x:=by unfold den rightDen;ring
  unfold rational base K
  rw [E₁,E₂,E₃]
  field_simp [Z.ne',H.1.ne',H.2.1.ne',H.2.2.ne'] <;>ring

#print axioms actual_B
#print axioms literal_projection
end AdS5CFT4.Localization.DefectQuarticTopRaw
