import AdS5CFT4.Perturbative.HolomorphicTraceCenter
/-! # Measured finite-color SU(N) covariance and the free center oscillator

All contractions use the trace-free projector on the independent
ambient Gaussian coordinates. The separate U(1) trace oscillator
has no contraction to any polynomial of the SU(N) coordinates.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.HolomorphicTraceless
open MvPolynomial Finset
open HolomorphicFterm
open AdS5CFT4.Protected.Gaussian (inner inner_coeff inner_self_zero_iff)
open BargmannTransport
variable {F ι : Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_SU_covariance (x y : HolomorphicFterm.Coord F ι) :
    inner (P (X x)) (P (X y))=projCoef F ι y x := by
  rw [self_adjoint,proj_idempotent,←mul_one (X x : Poly F ι),actual_adjoint]
  rw [P,HolomorphicUnitary.T_X,HolomorphicUnitary.pderiv_image]
  simp [inner_coeff,AdS5CFT4.Protected.Gaussian.multiplicity]

def centerD (a : F) (p : Poly F ι) : Poly F ι :=
  ∑ i : ι,pderiv (a,i,i) p

theorem centerD_mul (a : F) (p q : Poly F ι) :
    centerD a (p*q)=centerD a p*q+p*centerD a q := by
  simp only [centerD,pderiv_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]

theorem center_adjoint (a : F) (p q : Poly F ι) :
    inner (tr a*p) q=inner p (centerD a q) := by
  simp only [tr,centerD,Finset.sum_mul,inner_sum_left,actual_adjoint,inner_sum_right]

theorem centerD_projected (a : F) (p : Poly F ι) : centerD a (P p)=0 := by
  let r := centerD a (P p)
  have E : inner r r=0 := by
    change inner r (centerD a (P p))=0
    rw [←center_adjoint,←self_adjoint,map_mul,proj_trace,zero_mul]
    simp [inner_coeff]
  exact (inner_self_zero_iff r).mp E

theorem centerD_gen (a : F) (e : Gen F ι) : centerD a (gen e)=0 := by
  rw [←proj_gen e,centerD_projected]

private theorem center_adjoint_reverse (a : F) (p q : Poly F ι) :
    inner p (tr a*q)=inner (centerD a p) q := by
  rw [←inner_conj (tr a*q) p,center_adjoint,inner_conj]

theorem low_trace_factor (a : F) (e : Gen F ι) (p : Poly F ι) :
    low e (tr a*p)=tr a*low e p := by
  have E (r : Poly F ι) : inner r (low e (tr a*p))=inner r (tr a*low e p) := by
    rw [←actual_adjoint_pair,center_adjoint_reverse,centerD_mul,centerD_gen,
      zero_mul,zero_add,actual_adjoint_pair,center_adjoint_reverse]
  let d := low e (tr a*p)-tr a*low e p
  have h : inner d d=0 := by
    change inner d (low e (tr a*p)-tr a*low e p)=0
    rw [BargmannTransport.inner_sub_right,E,sub_self]
  exact sub_eq_zero.mp ((inner_self_zero_iff d).mp h)

theorem actual_center_decoupling (a : F) (p : Poly F ι) :
    H (tr a*p)=tr a*H p := by
  simp only [H,low_trace_factor,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

#print axioms actual_SU_covariance
#print axioms centerD_projected
#print axioms actual_center_decoupling
end AdS5CFT4.Perturbative.HolomorphicTraceless
