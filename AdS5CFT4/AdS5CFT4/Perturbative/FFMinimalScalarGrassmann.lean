import AdS5CFT4.Perturbative.FFMinimalCutKinematics

/-! Selected actual φ24 φ34 minimal scalar cut, read directly
from the previously validated single-flavor MHV Berezin
operations in the true exterior algebra. The sign of the
external basis is fixed by the forward tree component. All
four surviving exterior words (two scalar and two fermionic)
are measured, including the swap sign. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MinimalFF
open AdS5CFT4.Perturbative.HarmonicCut.MHV
open AdS5CFT4.SUSY Complex
open scoped ComplexConjugate

def e(i a:Fin 4):A:=fι (η i a)

def ffMixedCut(θ:ℝ):A:=
  -(read 1 (kernel θ 1*e 0 1)*read 2 (kernel θ 2*e 1 2)*
      read 3 (kernel θ 3*(e 0 3*e 1 3)))

def directWord:A:=e 3 1*e 3 3*e 2 2*e 2 3
def swapWord:A:=e 3 2*e 3 3*e 2 1*e 2 3
def fermLeft:A:=e 2 1*e 2 2*e 2 3*e 3 3
def fermRight:A:=e 3 1*e 3 2*e 2 3*e 3 3

theorem external_swap(i j a b:Fin 4):e i a*e j b= -(e j b*e i a):=
  antiswap (η i a) (η j b)

theorem actual_direct_order:
    e 3 1*e 2 2*e 2 3*e 3 3=directWord:=by
  calc
    _=e 3 1*e 2 2*(e 2 3*e 3 3):=by noncomm_ring
    _=e 3 1*e 2 2*(-(e 3 3*e 2 3)):=by rw [external_swap 2 3 3 3]
    _= -(e 3 1*(e 2 2*e 3 3)*e 2 3):=by noncomm_ring
    _= -(e 3 1*(-(e 3 3*e 2 2))*e 2 3):=by rw [external_swap 2 3 2 3]
    _=_:=by unfold directWord;noncomm_ring

theorem actual_swap_order:
    e 2 1*e 3 2*e 2 3*e 3 3= -swapWord:=by
  calc
    _=(e 2 1*e 3 2)*(e 2 3*e 3 3):=by noncomm_ring
    _=(-(e 3 2*e 2 1))*(-(e 3 3*e 2 3)):=by
      rw [external_swap 2 3 1 2,external_swap 2 3 3 3]
    _=e 3 2*(e 2 1*e 3 3)*e 2 3:=by noncomm_ring
    _=e 3 2*(-(e 3 3*e 2 1))*e 2 3:=by rw [external_swap 2 3 1 3]
    _=_:=by unfold swapWord;noncomm_ring

theorem real_scalar_fermion_cut(θ:ℝ):
    ffMixedCut θ=(Real.cos θ:ℂ)^2 • directWord+
      (Real.sin θ:ℂ)^2 • swapWord-
        ((Real.sin θ:ℂ)*Real.cos θ) • fermLeft+
        ((Real.sin θ:ℂ)*Real.cos θ) • fermRight:=by
  have E:ffMixedCut θ= -((-(Real.sin θ:ℂ) • e 2 1+(Real.cos θ:ℂ) • e 3 1)*
      (-(Real.cos θ:ℂ) • e 2 2-(Real.sin θ:ℂ) • e 3 2)*
      (e 2 3*e 3 3)):=by
    unfold ffMixedCut e
    rw [cut_first,cut_second,two_occupied]
    simp [out1,out2,fι]
  calc
    _=(Real.cos θ:ℂ)^2 • (e 3 1*e 2 2*e 2 3*e 3 3)-
      (Real.sin θ:ℂ)^2 • (e 2 1*e 3 2*e 2 3*e 3 3)-
        ((Real.sin θ:ℂ)*Real.cos θ) • fermLeft+
        ((Real.sin θ:ℂ)*Real.cos θ) • fermRight:=by
      rw [E]
      simp only [sub_eq_add_neg,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,
        neg_mul,mul_neg,neg_smul,smul_neg,neg_add,neg_neg,fermLeft,fermRight,←mul_assoc]
      module
    _=_:=by
      rw [actual_direct_order,actual_swap_order]
      module

#print axioms actual_direct_order
#print axioms actual_swap_order
#print axioms real_scalar_fermion_cut
end AdS5CFT4.Perturbative.MinimalFF
