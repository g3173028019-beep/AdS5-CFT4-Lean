import AdS5CFT4.Gauge.GlobalGravitonTensorWave
/-! Base and mixed rough-wave blocks of the same actual angular TT
perturbation. They are not set to zero by a gauge guess: the mixed
block is proportional to intrinsic angular divergence and the
base rr block to intrinsic trace. Angular Hessian and tidal
perturbation are separate leaves. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalGraviton
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global (angular)
open AdS4CFT3.OneLoop.Frame (eps)
open Finset
open scoped BigOperators

def offPartial (u:ℝ)(J:Jets):Ix→Ix→Ix→Ix→ℝ
  | .v,.x k,.r,.x i=> -u*J.Hv*J.T k i
  | .r,.x k,.r,.x i=> -(J.H+u*J.Hr)*J.T k i
  | .x a,.x k,.r,.x i=> -u*J.H*J.D a k i
  | .v,.x k,.x i,.r=> -u*J.Hv*J.T i k
  | .r,.x k,.x i,.r=> -(J.H+u*J.Hr)*J.T i k
  | .x a,.x k,.x i,.r=> -u*J.H*J.D a i k
  | _,_,_,_=>0
def offSecond(u f df:ℝ)(J:Jets)(a b i j:Ix):ℝ:=
    offPartial u J a b i j-
      sum5 (fun k=>C u f df k a b*first u J k i j)-
      sum5 (fun k=>C u f df k a i*first u J b k j)-
      sum5 (fun k=>C u f df k a j*first u J b i k)
def offRough(u f df:ℝ)(J:Jets)(i j:Ix):ℝ:=
    sum5 (fun a=>sum5 (fun b=>inverse 1 u f a b*offSecond u f df J a b i j))
private theorem eps_trace(a k:Fin 3):eps a a k=0:=by fin_cases a <;>fin_cases k <;>norm_num [eps]

theorem base_rough {u:ℝ}(hu:0<u)(f df:ℝ)(J:Jets):
    offRough u f df J .v .v=0∧offRough u f df J .v .r=0∧
    offRough u f df J .r .v=0∧offRough u f df J .r .r=
       2*J.H/u^2*(∑a:Fin 3,J.T a a):=by
  simp [offRough,offSecond,offPartial,first,C,symbols,angular,sum5,inverse,expectedD,
    ite_mul,mul_ite,Finset.mul_sum,eps_trace,hu.ne']
  apply sum_congr rfl
  intro a ha
  field_simp [hu.ne'] <;>ring

theorem mixed_rough {u:ℝ}(hu:0<u)(f df:ℝ)(J:Jets)(i:Fin 3):
    offRough u f df J .v (.x i)=0∧
    offRough u f df J .r (.x i)= -2*J.H/u*(∑a:Fin 3,intrinsicD J.T J.D a a i):=by
  have M(a:Fin 3):offSecond u f df J (.x a) (.x a) .r (.x i)=
      -2*u*J.H*intrinsicD J.T J.D a a i:=by
    unfold offSecond first C
    simp [offPartial,symbols,angular,sum5,expectedD,eps_trace,intrinsicD,ite_mul,mul_ite]
    simp_rw [mul_sub,Finset.mul_sum]
    field_simp [hu.ne'] <;>ring
    all_goals rw [Finset.sum_mul]
    all_goals simp only [mul_assoc]
  unfold offRough sum5
  simp only [inverse,one_pow,zero_mul,zero_add,one_mul,mul_zero,add_zero,ite_mul]
  simp only [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp_rw [M]
  simp [offSecond,offPartial,first,C,symbols,angular,sum5,expectedD,ite_mul,mul_ite,Finset.mul_sum,eps_trace,hu.ne']
  rw [←Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro a ha
  field_simp [hu.ne'] <;>ring

theorem true_off_block_vanish {u:ℝ}(hu:0<u)(f df:ℝ)(J:Jets)
    (tr:∑a:Fin 3,J.T a a=0)(div:∀i,∑a:Fin 3,intrinsicD J.T J.D a a i=0)(i:Fin 3):
    offRough u f df J .v .v=0∧offRough u f df J .v .r=0∧
    offRough u f df J .r .v=0∧offRough u f df J .r .r=0∧
    offRough u f df J .v (.x i)=0∧offRough u f df J .r (.x i)=0:=by
  have A:=base_rough hu f df J
  have B:=mixed_rough hu f df J i
  rw [tr,mul_zero] at A
  rw [div i,mul_zero] at B
  exact ⟨A.1,A.2.1,A.2.2.1,A.2.2.2,B.1,B.2⟩
#print axioms base_rough
#print axioms mixed_rough
#print axioms true_off_block_vanish
end AdS5CFT4.Gauge.GlobalGraviton
