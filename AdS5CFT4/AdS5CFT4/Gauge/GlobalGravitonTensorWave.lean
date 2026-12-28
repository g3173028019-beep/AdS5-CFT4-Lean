import AdS5CFT4.Gauge.GlobalGravitonTensorConnection
/-! Actual rough wave in the angular-angular block of a genuine TT
metric perturbation. The angular jets are raw directional jets of
the unit-quaternion frame; the eps connection differentiates them
into the intrinsic angular rough Laplacian. The ambient 5d second
covariant derivative subtracts the connection on all THREE first
derivative slots. This computes the warp terms rather than using
the scalar equation as a premise. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalGraviton
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global (angular)
open AdS4CFT3.OneLoop.Frame (eps)
open Finset
open scoped BigOperators

structure Jets where
  H:ℝ
  Hv:ℝ
  Hr:ℝ
  Hvv:ℝ
  Hvr:ℝ
  Hrr:ℝ
  T:Tensor
  D:D1
  DD:D2

def intrinsicPartial (J:Jets)(a b i j:Fin 3):ℝ:=
    J.DD a b i j-∑k:Fin 3,eps b i k*J.D a k j-∑k:Fin 3,eps b j k*J.D a i k
def intrinsicSecond (J:Jets)(a b i j:Fin 3):ℝ:=
    intrinsicPartial J a b i j-
      ∑k:Fin 3,eps a b k*intrinsicD J.T J.D k i j-
      ∑k:Fin 3,eps a i k*intrinsicD J.T J.D b k j-
      ∑k:Fin 3,eps a j k*intrinsicD J.T J.D b i k
def intrinsicRough (J:Jets)(i j:Fin 3):ℝ:=∑a:Fin 3,intrinsicSecond J a a i j

def first (u:ℝ)(J:Jets):Ix→Ix→Ix→ℝ:=expectedD u J.H J.Hv J.Hr J.T J.D
/-- Partial derivative of the actual first covariant derivative with
tensor slots both angular. The first base derivative is r² H_a T,
whose derivative yields the product-rule terms below. Mixed base
second jets commute (the base chart is coordinate). -/
def partialFirst (u:ℝ)(J:Jets)(i j:Fin 3):Ix→Ix→ℝ
  | .v,.v=>u^2*J.Hvv*J.T i j
  | .v,.r=>u^2*J.Hvr*J.T i j
  | .r,.v=>(2*u*J.Hv+u^2*J.Hvr)*J.T i j
  | .r,.r=>(2*u*J.Hr+u^2*J.Hrr)*J.T i j
  | .x a,.x b=>u^2*J.H*intrinsicPartial J a b i j
  | .v,.x b=>u^2*J.Hv*intrinsicD J.T J.D b i j
  | .r,.x b=>(2*u*J.H+u^2*J.Hr)*intrinsicD J.T J.D b i j
  | .x a,.v=>u^2*J.Hv*J.D a i j
  | .x a,.r=>u^2*J.Hr*J.D a i j
def covSecond (u f df:ℝ)(J:Jets)(a b:Ix)(i j:Fin 3):ℝ:=
    partialFirst u J i j a b-
      sum5 (fun k=>C u f df k a b*first u J k (.x i) (.x j))-
      sum5 (fun k=>C u f df k a (.x i)*first u J b k (.x j))-
      sum5 (fun k=>C u f df k a (.x j)*first u J b (.x i) k)
def roughAngular (u f df:ℝ)(J:Jets)(i j:Fin 3):ℝ:=
    sum5 (fun a=>sum5 (fun b=>inverse 1 u f a b*covSecond u f df J a b i j))

theorem vr_second {u:ℝ}(hu:0<u)(f df:ℝ)(J:Jets)(i j:Fin 3):
    covSecond u f df J .v .r i j=u^2*(J.Hvr+df/2*J.Hr)*J.T i j ∧
    covSecond u f df J .r .v i j=u^2*(J.Hvr+df/2*J.Hr)*J.T i j ∧
    covSecond u f df J .r .r i j=u^2*J.Hrr*J.T i j:=by
  unfold covSecond first
  simp [partialFirst,C,symbols,angular,sum5,expectedD,ite_mul,mul_ite,hu.ne']
  exact ⟨by ring,by field_simp [hu.ne'];ring,by field_simp [hu.ne'];ring⟩

/-- The angular Hessian contains both tangential covariant derivatives
and mixed-slot connection work. The latter is exactly −2fH after
trace, not an angular mass guessed from the scalar result. -/
theorem angular_second_same {u:ℝ}(hu:0<u)(f df:ℝ)(J:Jets)(a i j:Fin 3):
    covSecond u f df J (.x a) (.x a) i j=
      u^2*J.H*intrinsicSecond J a a i j+
      u^3*(J.Hv+f*J.Hr)*J.T i j-
      (if a=i then f*u^2*J.H*J.T a j else 0)-
      (if a=j then f*u^2*J.H*J.T i a else 0):=by
  unfold covSecond first C
  simp [partialFirst,symbols,angular,sum5,expectedD,intrinsicSecond,ite_mul,mul_ite,hu.ne']
  simp only [mul_sub,Finset.mul_sum]
  all_goals split_ifs <;>simp_all <;>ring
  all_goals simp only [mul_assoc]

theorem actual_rough_angular {u:ℝ}(hu:0<u)(f df:ℝ)(J:Jets)(i j:Fin 3):
    roughAngular u f df J i j=
      (u^2*(2*J.Hvr+f*J.Hrr+df*J.Hr)+3*u*(J.Hv+f*J.Hr)-2*f*J.H)*J.T i j+
        J.H*intrinsicRough J i j:=by
  unfold roughAngular sum5
  simp [inverse,ite_mul,mul_ite,vr_second hu f df J i j]
  simp_rw [angular_second_same hu]
  unfold intrinsicRough
  simp only [mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum]
  simp only [ite_mul,mul_ite,mul_zero,zero_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  field_simp [hu.ne'] <;>ring
#print axioms vr_second
#print axioms angular_second_same
#print axioms actual_rough_angular
end AdS5CFT4.Gauge.GlobalGraviton
