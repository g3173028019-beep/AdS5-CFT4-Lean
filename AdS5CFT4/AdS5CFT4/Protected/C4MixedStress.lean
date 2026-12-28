import AdS5CFT4.Protected.C4MixedProduct
import AdS5CFT4.Moduli.D3RRStress
/-! Independent pure RR C4 mode: the true background five-form
linear Einstein source vanishes. Its (3,2) and (2,3) perturbation
cannot contract four ordered indices against either pure background
volume. The exact fixed-metric original RR density is computed
before dropping all first-order terms; quadratic backreaction is
not asserted to vanish. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.C4
open ThreeForm Finset
open AdS5CFT4.Moduli.IIB.RR
open scoped BigOperators
def splitA(K:Finset IX):Slot:=univ.filter (fun i=>embA i∈K)
def splitS(K:Finset IX):Slot:=univ.filter (fun i=>embS i∈K)
def perturbFrame(L:ℝ)(A W:Field)(x:ProductChart):Sub 5→ℂ:=fun J=>
 fieldStrength A W x (splitA J.1) (splitS J.1)/
 (((aScale L x.1)^(splitA J.1).card:ℝ):ℂ)/(((sScale L x.2)^(splitS J.1).card:ℝ):ℂ)
def interiorC(i:IX)(F:Sub 5→ℂ):Sub 4→ℂ:=fun J=>
 if h:i∈J.1 then 0 else (insSign i J:ℂ)*F ⟨insert i J.1,by simp [J.2,h]⟩
set_option maxRecDepth 5000 in
lemma unshared_slots:∀i j:IX,
 ¬((splitA (insert i (omitted j).1)).card=3∧(splitS (insert i (omitted j).1)).card=2)∧
 ¬((splitA (insert i (omitted j).1)).card=2∧(splitS (insert i (omitted j).1)).card=3):=by decide
theorem mixed_interior_zero(L:ℝ)(A W:Field)(x:ProductChart)(i j:IX):
 interiorC i (perturbFrame L A W x) (omitted j)=0:=by
 unfold interiorC
 by_cases P:i∈(omitted j).1
 · simp [P]
 · rw [dif_neg P]
   have H:=unshared_slots i j
   unfold perturbFrame fieldStrength productField
   simp [H.1,H.2]
def linearOriginal(f:ℝ)(G:Sub 5→ℂ)(a b:IX):ℂ:=
 (24:ℂ)/96*(∑J:Sub 4,(raising J:ℂ)*
  ((interior a (F5 f) J:ℂ)*interiorC b G J+interiorC a G J*(interior b (F5 f) J:ℂ)))
theorem original_linear_zero(L f:ℝ)(A W:Field)(x:ProductChart)(a b:IX):
 linearOriginal f (perturbFrame L A W x) a b=0:=by
 unfold linearOriginal
 have E(J:Sub 4):(interior a (F5 f) J:ℂ)*interiorC b (perturbFrame L A W x) J+
    interiorC a (perturbFrame L A W x) J*(interior b (F5 f) J:ℂ)=0:=by
   have A':(interior a (F5 f) J:ℂ)*interiorC b (perturbFrame L A W x) J=0:=by
     by_cases H:J=omitted a
     · rw [H,mixed_interior_zero,mul_zero]
     · rw [interior_block,if_neg H];norm_num
   have B':interiorC a (perturbFrame L A W x) J*(interior b (F5 f) J:ℂ)=0:=by
     by_cases H:J=omitted b
     · rw [H,mixed_interior_zero,zero_mul]
     · rw [interior_block,if_neg H];norm_num
   rw [A',B',zero_add]
 simp [E]
def stressFull(f:ℝ)(G:Sub 5→ℂ)(t:ℂ)(a b:IX):ℂ:=
 (24:ℂ)/96*(∑J:Sub 4,(raising J:ℂ)*
   ((interior a (F5 f) J:ℂ)+t*interiorC a G J)*
   ((interior b (F5 f) J:ℂ)+t*interiorC b G J))
def stressQuadratic(G:Sub 5→ℂ)(a b:IX):ℂ:=
 (24:ℂ)/96*(∑J:Sub 4,(raising J:ℂ)*interiorC a G J*interiorC b G J)
theorem exact_stress_split(f:ℝ)(G:Sub 5→ℂ)(t:ℂ)(a b:IX):
 stressFull f G t a b=(RRstress f a b:ℂ)+t*linearOriginal f G a b+t^2*stressQuadratic G a b:=by
 unfold stressFull linearOriginal stressQuadratic RRstress inducedInner
 have H:Fintype.card (Equiv.Perm (Fin 4))=24:=by rw [Fintype.card_perm];decide
 rw [H];push_cast
 have E(J:Sub 4):(raising J:ℂ)*((interior a (F5 f) J:ℂ)+t*interiorC a G J)*
   ((interior b (F5 f) J:ℂ)+t*interiorC b G J)=
   (raising J:ℂ)*(interior a (F5 f) J:ℂ)*(interior b (F5 f) J:ℂ)+
   t*((raising J:ℂ)*((interior a (F5 f) J:ℂ)*interiorC b G J+interiorC a G J*(interior b (F5 f) J:ℂ)))+
   t^2*((raising J:ℂ)*interiorC a G J*interiorC b G J):=by ring
 simp_rw [E,sum_add_distrib,←mul_sum]
 ring
theorem actual_no_linear_backreaction(L f:ℝ)(A W:Field)(x:ProductChart)(t:ℂ)(a b:IX):
 stressFull f (perturbFrame L A W x) t a b=(RRstress f a b:ℂ)+t^2*stressQuadratic (perturbFrame L A W x) a b:=by
 rw [exact_stress_split,original_linear_zero,mul_zero,add_zero]
end AdS5CFT4.Protected.KK.C4
#print axioms AdS5CFT4.Protected.KK.C4.original_linear_zero
#print axioms AdS5CFT4.Protected.KK.C4.actual_no_linear_backreaction
