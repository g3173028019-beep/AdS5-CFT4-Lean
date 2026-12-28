import AdS5CFT4.Gauge.GPPZVectorAction
/-! Gauge-invariant longitudinal vector sector, separately from the
transverse TT-polynomial intertwiner. In rest frame use B_t=b(r)sin(ωt),
B_r=c(r)cos(ωt). The actual F_tr=−(b′+ωc)sin(ωt), longitudinal
Stueckelberg constraint and radial equation are not inferred from
the active scalar's known spectrum. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZVector
open Real Finset AdS5CFT4.Moduli.RGWall.GPPZ
open scoped BigOperators

def longField(b c ω t:ℝ)(i:Fin 5):ℝ:=if i=0 then b*sin (ω*t) else if i=4 then c*cos (ω*t) else 0
def longJet(b b1 c c1 ω t:ℝ)(i j:Fin 5):ℝ:=
    if i=0 then if j=0 then ω*b*cos (ω*t) else if j=4 then -ω*c*sin (ω*t) else 0
    else if i=4 then if j=0 then b1*sin (ω*t) else if j=4 then c1*cos (ω*t) else 0 else 0
def longF(b b1 c c1 ω t:ℝ)(i j:Fin 5):ℝ:=longJet b b1 c c1 ω t i j-longJet b b1 c c1 ω t j i
def longFsquare(A b b1 c c1 ω t:ℝ):ℝ:=
    ∑i:Fin 5,∑j:Fin 5,invDiag A i*invDiag A j*(longF b b1 c c1 ω t i j)^2
def longBsquare(A b c ω t:ℝ):ℝ:=∑i:Fin 5,invDiag A i*(longField b c ω t i)^2

theorem actual_long_contractions(A b b1 c c1 ω t:ℝ):
    longFsquare A b b1 c c1 ω t= -2*exp (-2*A)*(b1+ω*c)^2*sin (ω*t)^2 ∧
    longBsquare A b c ω t=c^2*cos (ω*t)^2-exp (-2*A)*b^2*sin (ω*t)^2:=by
  unfold longFsquare longBsquare longF longJet longField invDiag
  simp [Fin.sum_univ_succ]
  constructor <;>ring

/-- The action averaged on one nonzero-frequency period. Each real
mode sin² and cos² has weight 1/2 (standard time average), fixed at
the physical Maxwell coefficient 3/4 of the actual truncation. -/
def longDensity(A M b b1 c ω:ℝ):ℝ:=
    3/4*(exp (2*A)*(b1+ω*c)^2+exp (2*A)*M*b^2-exp (4*A)*M*c^2)

theorem actual_long_variations(A M b b1 c ω:ℝ):
    HasDerivAt (fun z=>longDensity A M z b1 c ω) (3/2*exp (2*A)*M*b) b ∧
    HasDerivAt (fun z=>longDensity A M b z c ω) (3/2*exp (2*A)*(b1+ω*c)) b1 ∧
    HasDerivAt (fun z=>longDensity A M b b1 z ω)
      (3/2*(ω*exp (2*A)*(b1+ω*c)-exp (4*A)*M*c)) c:=by
  refine ⟨?_,?_,?_⟩
  · convert ((((hasDerivAt_id' b).pow 2).const_mul (exp (2*A)*M)).const_add
      (exp (2*A)*(b1+ω*c)^2-exp (4*A)*M*c^2)).const_mul (3/4) using 1
    · funext x;unfold longDensity;simp only [Pi.pow_apply];ring
    · ring
  · have P:=(((hasDerivAt_id' b1).add_const (ω*c)).pow 2).const_mul (exp (2*A))
    convert (P.add_const (exp (2*A)*M*b^2-exp (4*A)*M*c^2)).const_mul (3/4) using 1
    · funext x;unfold longDensity;simp only [Pi.pow_apply];ring
    · ring
  · have P:=((((hasDerivAt_id' c).const_mul ω).const_add b1).pow 2).const_mul (exp (2*A))
    have Q:=((hasDerivAt_id' c).pow 2).const_mul (exp (4*A)*M)
    convert ((P.sub Q).add_const (exp (2*A)*M*b^2)).const_mul (3/4) using 1
    · funext x;unfold longDensity;simp only [Pi.sub_apply,Pi.pow_apply];ring
    · ring

def Cmass(L u:ℝ):ℝ:=exp (4*warp L u)*mass L u
def Bmass(L u:ℝ):ℝ:=exp (2*warp L u)*mass L u

theorem actual_mass_weights {L u:ℝ}(lp:0<L)(up:0<u):
    Cmass L u=4/(L^2*Z L u^2) ∧ Bmass L u=4/(L^2*gap L u):=by
  have E:exp (4*warp L u)=exp (2*warp L u)^2:=by rw [pow_two,←exp_add];congr 1;ring
  rw [Cmass,Bmass,E,(Tensor.exp_warp lp up).2,(actual_higgs_mass lp up).1]
  unfold DD
  constructor <;>field_simp [lp.ne',(gap_pos lp up).ne',(z_pos L u).ne'] <;>ring

/-- Literal radial Euler row and contracted current constraint. For
nonzero ω they reconstruct both field amplitudes uniquely from C and C′. -/
def radialRow(L u ω b1 c:ℝ):ℝ:=ω*exp (2*warp L u)*(b1+ω*c)-Cmass L u*c
def conservedRow(L u ω b C1:ℝ):ℝ:=C1-ω*Bmass L u*b
def longitudinalMaster(L u ω C CpD:ℝ):ℝ:=
    CpD+ω^2*C/Cmass L u-exp (-2*warp L u)*C

theorem reconstructed_amplitudes {L u ω C C1 b c:ℝ}(lp:0<L)(up:0<u)(om:ω≠0)
    (h:C=Cmass L u*c)(j:conservedRow L u ω b C1=0):
    c=C/Cmass L u ∧ b=C1/(ω*Bmass L u):=by
  have M:0<mass L u:=(actual_higgs_mass lp up).2
  have Cn:Cmass L u≠0:=by unfold Cmass;positivity
  have Bn:Bmass L u≠0:=by unfold Bmass;positivity
  unfold conservedRow at j
  constructor
  · field_simp [Cn];linear_combination -h
  · field_simp [om,Bn];linear_combination -j

theorem actual_master_reconstruction {L u ω C CpD:ℝ}(lp:0<L)(up:0<u)(om:ω≠0):
    radialRow L u ω (CpD/ω) (C/Cmass L u)=0 ↔ longitudinalMaster L u ω C CpD=0:=by
  have M:0<mass L u:=(actual_higgs_mass lp up).2
  have Cn:Cmass L u≠0:=by unfold Cmass;positivity
  have E:exp (-2*warp L u)*exp (2*warp L u)=1:=by rw [←exp_add,show -2*warp L u+2*warp L u=0 by ring,exp_zero]
  have h:radialRow L u ω (CpD/ω) (C/Cmass L u)=exp (2*warp L u)*longitudinalMaster L u ω C CpD:=by
    unfold radialRow longitudinalMaster
    have B:Cmass L u*(C/Cmass L u)=C:=by field_simp [Cn]
    have W:ω*(CpD/ω)=CpD:=by field_simp [om]
    calc
      _=exp (2*warp L u)*(ω*(CpD/ω)+ω^2*(C/Cmass L u))-Cmass L u*(C/Cmass L u):=by ring
      _=exp (2*warp L u)*(CpD+ω^2*(C/Cmass L u))-C:=by rw [B,W]
      _=_:=by linear_combination C*E
  rw [h,mul_eq_zero]
  simp [exp_ne_zero]
#print axioms actual_long_contractions
#print axioms actual_long_variations
#print axioms actual_master_reconstruction
end AdS5CFT4.Gauge.GPPZVector
