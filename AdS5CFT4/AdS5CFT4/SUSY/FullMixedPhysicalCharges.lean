import AdS5CFT4.SUSY.FullMixedHarmonicCharge
import AdS5CFT4.SUSY.SingletonPhysicalGenerators
/-! Read the literal harmonic species charges against the
independently measured singleton dimension and SU4 Cartan
eigenvalues. Therefore the finite-color charge theorem has
the true physical weights for any chosen physical occupation
packet; no invented degree labels. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open AdS5CFT4.Perturbative.HarmonicCut
open BigOperators
def occWord(t:Singleton.Occupation):List Species:=
 List.replicate (t.1 (.inl 0)) (.a 0)++
 List.replicate (t.1 (.inl 1)) (.a 1)++
 List.replicate (t.1 (.inr 0)) (.b 0)++
 List.replicate (t.1 (.inr 1)) (.b 1)++
 (t.2.val.toList.map Species.c)
def dimensionWeight:Species→ℂ
 | .a _=>1/2
 | .b _=>1/2
 | .c _=>0
def Rweight(a:Fin 4):Species→ℂ
 | .a _=>0
 | .b _=>0
 | .c b=>(if b=a then 1 else 0)-1/4
theorem measured_dimension(t:Singleton.Occupation):
 1+((occWord t).map dimensionWeight).sum=Singleton.dim t.1:=by
 unfold occWord Singleton.dim Singleton.na Singleton.nb
 simp [dimensionWeight,List.map_append,List.sum_append,List.map_map,Function.comp_def,
  List.map_replicate,List.sum_replicate,Fin.sum_univ_two,Nat.cast_add,nsmul_eq_mul]
 ring
theorem measured_R(a:Fin 4)(t:Singleton.Occupation):
 ((occWord t).map (Rweight a)).sum=Singleton.rEig a t.2:=by
 unfold occWord Singleton.rEig
 simp only [List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,Rweight,smul_zero,
  zero_add,List.map_map,Function.comp_def]
 have H:((t.2.val.toList.map (fun b:Fin 4=>(if b=a then (1:ℂ) else 0)-1/4)).sum)=
  ∑b∈t.2,((if b=a then (1:ℂ) else 0)-1/4):=Multiset.sum_map_toList _ _
 rw [H,Finset.sum_sub_distrib]
 simp [Finset.sum_ite_eq',Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,mul_assoc]
theorem physical_D_source{K L N:ℕ}(modes:Label K L→Singleton.Occupation)
 (phase:List Leg→List Leg→ℂ)(w:Mix K L N)(e:ℂ)
 (E:chargeOp (fun a=>Singleton.dim (modes a).1) w=e • w):
 chargeOp (fun a=>Singleton.dim (modes a).1) (H (taggedDensity (fun a=>occWord (modes a)) phase) w)=
    e • H (taggedDensity (fun a=>occWord (modes a)) phase) w:=by
 have F:physicalCharge dimensionWeight 1 (fun a=>occWord (modes a))=(fun a=>Singleton.dim (modes a).1):=by
  funext a;exact measured_dimension (modes a)
 rw [←F] at E ⊢
 exact actual_angular_charge_preserved _ _ _ phase w e E
theorem physical_R_source{K L N:ℕ}(modes:Label K L→Singleton.Occupation)(a:Fin 4)
 (phase:List Leg→List Leg→ℂ)(w:Mix K L N)(e:ℂ)
 (E:chargeOp (fun c=>Singleton.rEig a (modes c).2) w=e • w):
 chargeOp (fun c=>Singleton.rEig a (modes c).2) (H (taggedDensity (fun c=>occWord (modes c)) phase) w)=
    e • H (taggedDensity (fun c=>occWord (modes c)) phase) w:=by
 have F:physicalCharge (Rweight a) 0 (fun c=>occWord (modes c))=(fun c=>Singleton.rEig a (modes c).2):=by
  funext c;simpa [physicalCharge] using measured_R a (modes c)
 rw [←F] at E ⊢
 exact actual_angular_charge_preserved _ _ _ phase w e E
#print axioms measured_dimension
#print axioms measured_R
#print axioms physical_D_source
#print axioms physical_R_source
end AdS5CFT4.SUSY.FullMixed
