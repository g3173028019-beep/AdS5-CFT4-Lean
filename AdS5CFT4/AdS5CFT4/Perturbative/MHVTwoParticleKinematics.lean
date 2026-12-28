import AdS5CFT4.Perturbative.MHVTwoParticleDet
import Mathlib.Tactic.LinearCombination
/-! # Actual cut spinor contractions and uncut propagators.
On each side the two external momenta sum to ± the two cut momenta.
No conservation relation between brackets is merely assumed; it
comes from these actual rank-one bispinor matrix identities. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MHVCut
open Matrix

def mom (u v : W) : Matrix (Fin 2) (Fin 2) ℂ := fun i j=>u i*v j

theorem angle_swap (u v : W) : angle u v= -angle v u := by unfold angle;ring
@[simp] theorem angle_self (u : W) : angle u u=0 := by unfold angle;ring

def contraction (u : W) (P : Matrix (Fin 2) (Fin 2) ℂ) (v : W) : ℂ :=
  u 0*(P 1 0*v 1-P 1 1*v 0)-u 1*(P 0 0*v 1-P 0 1*v 0)

@[simp] theorem contraction_mom (u x y v : W) :
    contraction u (mom x y) v=angle u x*angle y v := by
  simp [contraction,mom,angle];ring
@[simp] theorem contraction_add (u : W) (P Q : Matrix (Fin 2) (Fin 2) ℂ) (v : W) :
    contraction u (P+Q) v=contraction u P v+contraction u Q v := by
  simp [contraction,Matrix.add_apply];ring
@[simp] theorem contraction_neg (u : W) (P : Matrix (Fin 2) (Fin 2) ℂ) (v : W) :
    contraction u (-P) v= -contraction u P v := by
  simp [contraction,Matrix.neg_apply];ring

theorem det_pair (u v x y : W) :
    (mom u v+mom x y).det=angle u x*angle v y := by
  simp [Matrix.det_fin_two,mom,angle,Matrix.add_apply];ring
theorem det_difference (u v x y : W) :
    (mom u v-mom x y).det= -angle u x*angle v y := by
  simp [Matrix.det_fin_two,mom,angle,Matrix.sub_apply];ring

structure Kin where
  u : Fin 6 → W
  v : Fin 6 → W
  leftMom : mom (u 0) (v 0)+mom (u 1) (v 1)=mom (u 4) (v 4)+mom (u 5) (v 5)
  rightMom : mom (u 2) (v 2)+mom (u 3) (v 3)= -(mom (u 4) (v 4)+mom (u 5) (v 5))

def ag (K : Kin) (i j : Fin 6) := angle (K.u i) (K.u j)
def sq (K : Kin) (i j : Fin 6) := angle (K.v i) (K.v j)
def p (K : Kin) (i : Fin 6) := mom (K.u i) (K.v i)

theorem leftRelation (K : Kin) : ag K 4 5*sq K 4 0=ag K 1 5*sq K 1 0 := by
  have H:=congrArg (fun P=>contraction (K.u 5) P (K.v 0)) K.leftMom
  simp only [contraction_add,contraction_mom,angle_self,zero_mul,mul_zero,add_zero,zero_add,
    angle_swap (K.u 5) (K.u 1),angle_swap (K.u 5) (K.u 4)] at H
  unfold ag sq
  linear_combination H

theorem rightRelation (K : Kin) : ag K 4 5*sq K 3 4= -(ag K 5 2*sq K 2 3) := by
  have H:=congrArg (fun P=>contraction (K.u 5) P (K.v 3)) K.rightMom
  simp only [contraction_add,contraction_mom,contraction_neg,angle_self,
    zero_mul,mul_zero,add_zero,zero_add,angle_swap (K.u 5) (K.u 4),
    angle_swap (K.v 4) (K.v 3)] at H
  unfold ag sq
  linear_combination H

theorem totalMom (K : Kin) :
    p K 0+p K 1+(p K 2+p K 3)=0 := by
  unfold p
  rw [K.leftMom,K.rightMom]
  simp

theorem externalRelation (K : Kin) : ag K 3 0*sq K 0 1= -(ag K 2 3*sq K 1 2) := by
  have H:=congrArg (fun P=>contraction (K.u 3) P (K.v 1)) (totalMom K)
  have Z:contraction (K.u 3) 0 (K.v 1)=0 := by simp [contraction]
  simp only [p,contraction_add,contraction_mom,angle_self,zero_mul,mul_zero,add_zero,zero_add,
    angle_swap (K.u 3) (K.u 2),angle_swap (K.v 2) (K.v 1),Z] at H
  unfold ag sq
  linear_combination H

def s (K : Kin) : ℂ := (p K 0+p K 1).det
def t (K : Kin) : ℂ := (p K 1+p K 2).det
def d1 (K : Kin) : ℂ := (p K 4-p K 0).det
def d2 (K : Kin) : ℂ := (p K 3+p K 4).det

theorem actual_s (K : Kin) : s K=ag K 2 3*sq K 2 3 := by
  have H:p K 2+p K 3= -(p K 0+p K 1) := by
    unfold p
    rw [K.leftMom,K.rightMom]
  have E:=congrArg Matrix.det H
  unfold p at E
  rw [det_pair,Matrix.det_neg] at E
  norm_num at E
  unfold s ag sq p
  exact E.symm
theorem actual_t (K : Kin) : t K=ag K 1 2*sq K 1 2 := by unfold t p ag sq;rw [det_pair]
theorem actual_d1 (K : Kin) : d1 K= -ag K 4 0*sq K 4 0 := by
  unfold d1 p ag sq;rw [det_difference]
theorem actual_d2 (K : Kin) : d2 K=ag K 3 4*sq K 3 4 := by unfold d2 p ag sq;rw [det_pair]

end AdS5CFT4.Perturbative.MHVCut
#print axioms AdS5CFT4.Perturbative.MHVCut.leftRelation
#print axioms AdS5CFT4.Perturbative.MHVCut.externalRelation
