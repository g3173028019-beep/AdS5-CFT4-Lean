import AdS5CFT4.Moduli.D3DilatonConformalRiemann
import AdS5CFT4.Moduli.D3DilatonEulerDensity
/-! Full signed Lorentz curvature-norm identity for the actual
conformal metric. The algebraic conformal-flat relation required
by the earlier Euler path is derived by independently contracting
the actual Schouten wedge and Ricci tensor, including time signs. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDilaton
open Real Finset
open scoped BigOperators
def WedgeS(P:Mat)(k i a b:Ix):ℝ:=
  flat k a*P i b-flat k b*P i a-flat i a*P k b+flat i b*P k a
def RicS(P:Mat):Mat:=fun i j=>2*P i j+flat i j*box P
def wedgeNorm(P:Mat):ℝ:=
    ∑k:Ix,∑i:Ix,∑a:Ix,∑b:Ix,sign k*sign i*sign a*sign b*(WedgeS P k i a b)^2
def flatRicNorm(P:Mat):ℝ:=∑i:Ix,∑j:Ix,sign i*sign j*(P i j)^2

theorem true_wedge_norm_identity(P:Mat)(hs:∀i j,P i j=P j i):
    wedgeNorm P=2*flatRicNorm (RicS P)-(6*box P)^2/3:=by
  have s01:=hs 1 0;have s02:=hs 2 0;have s03:=hs 3 0
  have s12:=hs 2 1;have s13:=hs 3 1;have s23:=hs 3 2
  simp [wedgeNorm,flatRicNorm,RicS,WedgeS,flat,δ,sign,box,Fin.sum_univ_succ]
  rw [s01,s02,s03,s12,s13,s23]
  ring

def schouten(u:Scalar4)(x:Vec):Mat:=reducedSchouten (u.d x) (u.h x)
theorem schouten_sym(u:Scalar4)(x:Vec)(i j:Ix):schouten u x i j=schouten u x j i:=by
  unfold schouten reducedSchouten
  rw [u.sym x i j,flat_sym i j,mul_comm (u.d x i) (u.d x j)]
theorem schouten_trace(u:Scalar4)(x:Vec):box (schouten u x)= -(box (u.h x)+minkNorm (u.d x)):=by
  unfold box schouten reducedSchouten minkNorm
  simp [flat,δ,sign,Fin.sum_univ_succ]
  ring
theorem actual_RicS(u:Scalar4)(x:Vec)(i j:Ix):actualRicci u x i j=RicS (schouten u x) i j:=by
  rw [true_conformal_Ricci]
  unfold RicS
  rw [schouten_trace]
  unfold schouten reducedSchouten
  ring
theorem actual_scalarS(u:Scalar4)(x:Vec):actualR u x=exp (-2*u.field x)*(6*box (schouten u x)):=by
  rw [true_scalar_curvature,schouten_trace]
  ring

def actualRiemSq(u:Scalar4)(x:Vec):ℝ:=
    ∑k:Ix,∑i:Ix,∑a:Ix,∑b:Ix,
      confInverse u x k k*confInverse u x i i*confInverse u x a a*confInverse u x b b*
      (actualRiemannDown u x k i a b)^2
def actualRicSq(u:Scalar4)(x:Vec):ℝ:=
    ∑i:Ix,∑j:Ix,confInverse u x i i*confInverse u x j j*(actualRicci u x i j)^2

lemma exp_power4(a:ℝ):exp (-2*a)^4*exp (2*a)^2=exp (-4*a):=by
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  push_cast
  ring
theorem actualRiemSq_read(u:Scalar4)(x:Vec):
    actualRiemSq u x=exp (-4*u.field x)*wedgeNorm (schouten u x):=by
  unfold actualRiemSq wedgeNorm
  simp_rw [actual_conformal_Riemann]
  rw [mul_sum]
  apply sum_congr rfl;intro k _
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  rw [mul_sum]
  apply sum_congr rfl;intro a _
  rw [mul_sum]
  apply sum_congr rfl;intro b _
  simp only [confInverse,flat,δ,ite_true,one_mul]
  change _=exp (-4*u.field x)*(sign k*sign i*sign a*sign b*(SchoutenWedge (u.d x) (u.h x) k i a b)^2)
  calc
    _=(exp (-2*u.field x)^4*exp (2*u.field x)^2)*
      (sign k*sign i*sign a*sign b*(SchoutenWedge (u.d x) (u.h x) k i a b)^2):=by ring
    _=_:=by rw [exp_power4]

theorem actualRicSq_read(u:Scalar4)(x:Vec):
    actualRicSq u x=exp (-4*u.field x)*flatRicNorm (RicS (schouten u x)):=by
  unfold actualRicSq flatRicNorm
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  rw [mul_sum];apply sum_congr rfl;intro j _
  simp only [actual_RicS,confInverse,flat,δ,ite_true,one_mul]
  calc
    _=(exp (-2*u.field x)*exp (-2*u.field x))*(sign i*sign j*(RicS (schouten u x) i j)^2):=by ring
    _=_:=by rw [←Real.exp_add,show -2*u.field x+ -2*u.field x= -4*u.field x by ring]

theorem actual_conformal_flat_identity(u:Scalar4)(x:Vec):
    actualRiemSq u x=2*actualRicSq u x-(actualR u x)^2/3:=by
  rw [actualRiemSq_read,actualRicSq_read,actual_scalarS,true_wedge_norm_identity _ (schouten_sym u x)]
  have e:exp (-2*u.field x)^2=exp (-4*u.field x):=by
    rw [pow_two,←Real.exp_add,show -2*u.field x+ -2*u.field x= -4*u.field x by ring]
  rw [show (exp (-2*u.field x)*(6*box (schouten u x)))^2=
    exp (-4*u.field x)*(6*box (schouten u x))^2 by rw [mul_pow,e]]
  ring

theorem full_actual_Euler_density(u:Scalar4)(x:Vec):
    Real.sqrt (-(confMat u x).det)*(actualRiemSq u x-4*actualRicSq u x+(actualR u x)^2)=
      eulerFlatDensity u x:=
  Euler_density_from_conformal_flat u x _ (actual_conformal_flat_identity u x)

#print axioms true_wedge_norm_identity
#print axioms actual_conformal_flat_identity
#print axioms full_actual_Euler_density
end AdS5CFT4.Moduli.CoulombDilaton
