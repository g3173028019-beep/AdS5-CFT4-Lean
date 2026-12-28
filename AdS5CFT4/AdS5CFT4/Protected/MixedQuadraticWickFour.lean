import AdS5CFT4.Protected.StressTensorWickGraphs
noncomputable section
namespace AdS5CFT4.Protected.MixedQuadraticWick
open Finset AdS5CFT4.Protected.StressWick
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def edge (g:ℕ→ℂ)(i j k l:ι):ℕ→ℂ
 | 1 => if i=j then g 1 else 0
 | 2 => if i=k then g 2 else 0
 | 3 => if i=l then g 3 else 0
 | 6 => if j=k then g 6 else 0
 | 7 => if j=l then g 7 else 0
 | 11 => if k=l then g 11 else 0
 | _ => 0

def trace (a:ι→ℂ):ℂ:=∑i,a i
def pair (a b:ι→ℂ):ℂ:=∑i,a i*b i
def raw (a b:ι→ℂ)(g:ℕ→ℂ):ℂ:=∑i:ι,∑j:ι,∑k:ι,∑l:ι,a i*b j*pairingSum (edge g i j k l)

theorem actual_fixed (g:ℕ→ℂ)(i j k l:ι):pairingSum (edge g i j k l)=
 (if i=j∧k=l then 4*(g 1*g 11)^2 else 0)+
 (if i=k∧j=l then 4*(g 2*g 7)^2 else 0)+
 (if i=l∧j=k then 4*(g 3*g 6)^2 else 0)+
 (if i=j∧i=k∧i=l then 16*((g 1*g 11)*(g 2*g 7)+(g 1*g 11)*(g 3*g 6)+(g 2*g 7)*(g 3*g 6)) else 0):=by
 rw [pairing_formula];simp only [edge]
 by_cases h1:i=j
 · subst j
   by_cases h2:i=k
   · subst k;by_cases h3:i=l <;>simp [h3]<;>ring
   · by_cases h3:i=l
     · subst l;simp [h2,Ne.symm h2]
     · by_cases h4:k=l <;>simp [h2,h3,h4]
 · by_cases h2:i=k
   · subst k
     by_cases h3:i=l
     · subst l;simp [h1,Ne.symm h1]
     · by_cases h4:j=l <;>simp [h1,Ne.symm h1,h3,h4]
   · by_cases h3:i=l
     · subst l;by_cases h4:j=k <;>simp [h1,h2,Ne.symm h1,Ne.symm h2,h4]
     · by_cases h4:j=k <;>by_cases h5:j=l <;>by_cases h6:k=l <;>simp [h1,h2,h3,h4,h5,h6]

lemma pair12 (a b:ι→ℂ)(X:ℂ):
 (∑i:ι,∑j:ι,∑k:ι,∑l:ι,a i*b j*(if i=j∧k=l then X else 0))=(Fintype.card ι:ℂ)*pair a b*X:=by
 have J(i j k:ι):(∑l:ι,a i*b j*(if i=j∧k=l then X else 0))=if i=j then a i*b j*X else 0:=by
  by_cases E:i=j <;>simp [E,mul_ite,eq_comm]
 simp_rw [J]
 calc
  _=∑i:ι,(Fintype.card ι:ℂ)*a i*b i*X:=by
    apply sum_congr rfl
    intro i _
    simp [sum_const,nsmul_eq_mul,mul_ite,eq_comm,mul_assoc]
  _=_:=by unfold pair;rw [mul_sum,sum_mul];apply sum_congr rfl;intro i _;ring
lemma pair13 (a b:ι→ℂ)(X:ℂ):
 (∑i:ι,∑j:ι,∑k:ι,∑l:ι,a i*b j*(if i=k∧j=l then X else 0))=trace a*trace b*X:=by
 have J(i j k:ι):(∑l:ι,a i*b j*(if i=k∧j=l then X else 0))=if i=k then a i*b j*X else 0:=by by_cases E:i=k <;>simp [E,mul_ite,eq_comm]
 simp_rw [J]
 calc _=∑i:ι,∑j:ι,a i*b j*X:=by simp [eq_comm]
  _=_:=by unfold trace;simp_rw [←sum_mul,←mul_sum];rw [←sum_mul] <;> ring
lemma pair14 (a b:ι→ℂ)(X:ℂ):
 (∑i:ι,∑j:ι,∑k:ι,∑l:ι,a i*b j*(if i=l∧j=k then X else 0))=trace a*trace b*X:=by
 have J(i j k:ι):(∑l:ι,a i*b j*(if i=l∧j=k then X else 0))=if j=k then a i*b j*X else 0:=by by_cases E:j=k <;>simp [E,mul_ite,eq_comm]
 simp_rw [J]
 calc _=∑i:ι,∑j:ι,a i*b j*X:=by simp [eq_comm]
  _=_:=by unfold trace;simp_rw [←sum_mul,←mul_sum];rw [←sum_mul] <;> ring
lemma cycle (a b:ι→ℂ)(X:ℂ):
 (∑i:ι,∑j:ι,∑k:ι,∑l:ι,a i*b j*(if i=j∧i=k∧i=l then X else 0))=pair a b*X:=by
 have J(i j k:ι):(∑l:ι,a i*b j*(if i=j∧i=k∧i=l then X else 0))=if i=j∧i=k then a i*b j*X else 0:=by
  by_cases H:i=j∧i=k
  · obtain ⟨rfl,rfl⟩:=H
    simp [mul_ite,eq_comm]
  · have N(l:ι):¬(i=j∧i=k∧i=l):=by tauto
    simp [H,N]
 simp_rw [J]
 have E(i j:ι):(∑k:ι,if i=j∧i=k then a i*b j*X else 0)=if i=j then a i*b j*X else 0:=by by_cases H:i=j <;>simp [H,eq_comm]
 simp_rw [E]
 simp [eq_comm,pair,sum_mul]

theorem actual_weighted_four (a b:ι→ℂ)(g:ℕ→ℂ):
 raw a b g=4*(Fintype.card ι:ℂ)*pair a b*(g 1*g 11)^2+
 4*trace a*trace b*((g 2*g 7)^2+(g 3*g 6)^2)+
 16*pair a b*((g 1*g 11)*(g 2*g 7)+(g 1*g 11)*(g 3*g 6)+(g 2*g 7)*(g 3*g 6)):=by
 unfold raw
 simp_rw [actual_fixed,mul_add,sum_add_distrib]
 rw [pair12,pair13,pair14,cycle]
 ring

#print axioms actual_fixed
#print axioms actual_weighted_four
end AdS5CFT4.Protected.MixedQuadraticWick
