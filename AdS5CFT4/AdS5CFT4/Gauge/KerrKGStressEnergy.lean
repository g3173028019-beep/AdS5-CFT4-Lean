import AdS5CFT4.Moduli.EqualSpinKGMetric
/-! Actual KG Killing-energy density for the neutral equal-spin
Kerr-AdS5 geometry in the previously measured real Hopf tangent
frame. No repetition of the separated superradiant mode current.
Here the arbitrary local real field gradient contributes to the
stress tensor; the mass can be negative at the AdS5 BF bound.
The stationary unit time-slice normal is distinct from the horizon
Killing generator. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrKGEnergy
open Real
open AdS5CFT4.Moduli.EqualSpin
open scoped BigOperators
abbrev Covector:=Fin 5→ℝ
def N2(u w x:ℝ):ℝ:=lapse u w x/squashing u w x
def N(u w x:ℝ):ℝ:=sqrt (N2 u w x)
def n(L u w x:ℝ):Covector:=![1/N u w x,0,dragging u w x/(L*N u w x),0,0]
def K(L w:ℝ):Covector:=![1,0,w/L,0,0]
def act(p v:Covector):ℝ:=∑i:Fin 5,p i*v i
def gradient(L u w x:ℝ)(p:Covector):ℝ:=
    ∑i:Fin 5,∑j:Fin 5,p i*inverseMatrix L u w x i j*p j
def stress(L u w x m φ:ℝ)(p v z:Covector):ℝ:=
    act p v*act p z-frameMetric L u w x v z*(gradient L u w x p+m*φ^2)/2
def Kenergy(L u w x m φ:ℝ)(p:Covector):ℝ:=
    volumeDensity L x*stress L u w x m φ p (n L u w x) (K L w)/N u w x

theorem Npos {u w x:ℝ}(up:0<u)(d:0<nonext u w)(hx:u<x):0<N u w x:=by
  exact sqrt_pos.mpr (div_pos (exterior_positive up d hx) (squashing_positive up d))
theorem N_sq {u w x:ℝ}(up:0<u)(d:0<nonext u w)(hx:u<x):N u w x^2=N2 u w x:=
    sq_sqrt (div_pos (exterior_positive up d hx) (squashing_positive up d)).le

theorem actual_normal {L u w x:ℝ}(hl:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x):
    frameMetric L u w x (n L u w x) (n L u w x)= -1 ∧
    frameMetric L u w x (n L u w x) (K L w)= -N u w x ∧
    (∀v:Covector,v 0=0→frameMetric L u w x (n L u w x) v=0):=by
  have hn:=Npos up d hx
  have hN:=N_sq up d hx
  have hp:=squashing_positive up d (x:=x)
  have hf:=exterior_positive up d hx
  have xx:=lt_trans up hx
  have A: dragging u w x/(L*N u w x)-dragging u w x/L*(1/N u w x)=0:=by
    ring <;>simp
  have B:lapse u w x/squashing u w x=(N u w x)^2:=hN.symm
  refine ⟨?_,?_,?_⟩
  · norm_num [frameMetric,n,A,B]
    field_simp [hn.ne']
    field_simp [hp.ne'] at B
    linear_combination -B
  · norm_num [frameMetric,n,K,A,B]
    field_simp [hn.ne']
    field_simp [hp.ne'] at B
    linear_combination -B
  · intro v hv
    simp [frameMetric,n,hv,hl.ne',xx.ne',hp.ne']
    ring <;>simp

def temporal(L u w x:ℝ)(p:Covector):ℝ:=p 0+dragging u w x/L*p 2
def corot(L w:ℝ)(p:Covector):ℝ:=p 0+w/L*p 2
def radial(L u w x:ℝ)(p:Covector):ℝ:=4*x*lapse u w x/L^2*(p 1)^2
def fiber(L u w x:ℝ):ℝ:=1/(L^2*x*squashing u w x)
def horiz(L x:ℝ)(p:Covector):ℝ:=((p 3)^2+(p 4)^2)/(L^2*x)
def delta(L u w x:ℝ):ℝ:=(w-dragging u w x)/L

theorem actual_gradient {L u w x:ℝ}(hl:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x)(p:Covector):
    gradient L u w x p= -(temporal L u w x p)^2/N2 u w x+
      radial L u w x p+fiber L u w x*(p 2)^2+horiz L x p:=by
  have xp:=lt_trans up hx
  have fp:=exterior_positive up d hx
  have hp:=squashing_positive up d (x:=x)
  unfold gradient temporal radial fiber horiz N2
  simp [inverseMatrix,untwist,signature,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.vecMul_diagonal,Fin.sum_univ_succ]
  field_simp [hl.ne',fp.ne',hp.ne',xp.ne'] <;>ring

theorem actual_directional_acts (L u w x:ℝ)(p:Covector):
    act p (n L u w x)=temporal L u w x p/N u w x ∧
    act p (K L w)=corot L w p:=by
  simp [act,n,K,temporal,corot,Fin.sum_univ_succ]
  constructor <;>ring

theorem true_energy {L u w x:ℝ}(hl:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x)
    (m φ:ℝ)(p:Covector):
    Kenergy L u w x m φ p=volumeDensity L x/2*
      ((corot L w p)^2/N2 u w x+radial L u w x p+
        (fiber L u w x-(delta L u w x)^2/N2 u w x)*(p 2)^2+horiz L x p+m*φ^2):=by
  have hn:=Npos up d hx
  have hN:=N_sq up d hx
  obtain ⟨_,H,_⟩:=actual_normal hl up d hx
  obtain ⟨A,B⟩:=actual_directional_acts L u w x p
  rw [Kenergy,stress,H,A,B,actual_gradient hl up d hx,←hN]
  unfold temporal corot delta
  field_simp [hl.ne',hn.ne'] <;>ring

theorem actual_fiber_coefficient {L u w x:ℝ}(hl:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x):
    fiber L u w x-(delta L u w x)^2/N2 u w x=
      -generatorNorm u w x/(L^2*x*squashing u w x*N2 u w x):=by
  have xp:=lt_trans up hx
  have fp:=exterior_positive up d hx
  have hp:=squashing_positive up d (x:=x)
  unfold fiber delta N2 generatorNorm
  field_simp [hl.ne',xp.ne',fp.ne',hp.ne'] <;>ring
theorem actual_positive_fiber {L u w x:ℝ}(hl:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x)(hw:w^2≤1):
    0<fiber L u w x-(delta L u w x)^2/N2 u w x:=by
  rw [actual_fiber_coefficient hl up d hx]
  have hp:=squashing_positive up d (x:=x)
  have hN:=div_pos (exterior_positive up d hx) hp
  have hx0:=lt_trans up hx
  exact div_pos (neg_pos.mpr (globally_timelike up d hw hx)) (by unfold N2;positivity)

theorem nonnegative_mass_energy {L u w x m:ℝ}(hl:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x)
    (hw:w^2≤1)(hm:0≤m)(p:Covector)(φ:ℝ):0≤Kenergy L u w x m φ p:=by
  rw [true_energy hl up d hx]
  have fp:=exterior_positive up d hx
  have hp:=squashing_positive up d (x:=x)
  have xp:=lt_trans up hx
  have H:=actual_positive_fiber hl up d hx hw
  unfold N2 at H
  unfold N2 radial horiz volumeDensity
  positivity

#print axioms actual_normal
#print axioms actual_gradient
#print axioms true_energy
#print axioms actual_fiber_coefficient
#print axioms nonnegative_mass_energy
end AdS5CFT4.Gauge.KerrKGEnergy
