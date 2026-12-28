import AdS5CFT4.Moduli.D3RRStress
import AdS5CFT4.Protected.KKSpinTwoMode
/-! The actual RR stress in the perturbed reciprocal coframe.
A pulled-back form component multiplies by the product of the
coframe scales; the inverse metric contraction cancels every raised
scale, leaving the two unraised covariant scales. No mass ansatz. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.Shear
open AdS5CFT4.Moduli.IIB.RR Real Finset
def scaleProduct {k:ℕ}(s:IX→ℝ)(J:Sub k):ℝ:=∏i∈J.1,s i
def pull {k:ℕ}(s:IX→ℝ)(F:Form k):Form k:=fun J=>scaleProduct s J*F J
def coordinateRaise {k:ℕ}(s:IX→ℝ)(J:Sub k):ℝ:=∏i∈J.1,(eta i:ℝ)/(s i)^2
def coordinateRR(s:IX→ℝ)(f:ℝ)(a b:IX):ℝ:=
 (24:ℝ)/96*(∑J:Sub 4,coordinateRaise s J*AdS5CFT4.Moduli.IIB.RR.interior a (pull s (F5 f)) J*
   AdS5CFT4.Moduli.IIB.RR.interior b (pull s (F5 f)) J)
lemma actual_interior(s:IX→ℝ)(a:IX)(F:Form 5)(J:Sub 4):
 AdS5CFT4.Moduli.IIB.RR.interior a (pull s F) J=s a*scaleProduct s J*AdS5CFT4.Moduli.IIB.RR.interior a F J:=by
 by_cases h:a∈J.1
 · simp [AdS5CFT4.Moduli.IIB.RR.interior,h]
 · let K:Sub 5:=⟨insert a J.1,by simp [J.2,h]⟩
   have H(G:Form 5):AdS5CFT4.Moduli.IIB.RR.interior a G J=(insSign a J:ℝ)*G K:=by
    simp [AdS5CFT4.Moduli.IIB.RR.interior,h,K]
   rw [H,H]
   change (insSign a J:ℝ)*(scaleProduct s K*F K)=_
   have P:scaleProduct s K=s a*scaleProduct s J:=by
    change (∏i∈insert a J.1,s i)=_
    rw [prod_insert h] <;>rfl
   rw [P];ring
lemma raise_scale {k:ℕ}(s:IX→ℝ)(hs:∀i,s i≠0)(J:Sub k):
 coordinateRaise s J*(scaleProduct s J)^2=(raising J:ℝ):=by
 unfold coordinateRaise scaleProduct raising
 push_cast
 rw [prod_div_distrib,←prod_pow]
 have h:(∏i∈J.1,s i^2)≠0:=prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ (hs i)
 field_simp [h]
theorem physical_rr(s:IX→ℝ)(hs:∀i,s i≠0)(f:ℝ)(a b:IX):
 coordinateRR s f a b=s a*s b*RRstress f a b:=by
 have h(J:Sub 4):coordinateRaise s J*AdS5CFT4.Moduli.IIB.RR.interior a (pull s (F5 f)) J*AdS5CFT4.Moduli.IIB.RR.interior b (pull s (F5 f)) J=
  (s a*s b)*((raising J:ℝ)*AdS5CFT4.Moduli.IIB.RR.interior a (F5 f) J*AdS5CFT4.Moduli.IIB.RR.interior b (F5 f) J):=by
  rw [actual_interior,actual_interior]
  calc _=s a*s b*(coordinateRaise s J*(scaleProduct s J)^2)*(AdS5CFT4.Moduli.IIB.RR.interior a (F5 f) J)*(AdS5CFT4.Moduli.IIB.RR.interior b (F5 f) J):=by ring
       _=_:=by rw [raise_scale s hs];ring
 unfold coordinateRR RRstress inducedInner
 simp_rw [h,←mul_sum]
 have hc:Fintype.card (Equiv.Perm (Fin 4))=24:=by rw [Fintype.card_perm];decide
 rw [hc];norm_num;ring
def shearScale(H:ℝ)(i:IX):ℝ:=if i=1 then exp (H/2) else if i=2 then exp (-H/2) else 1
lemma shear_nonzero(H:ℝ)(i:IX):shearScale H i≠0:=by unfold shearScale;split_ifs<;>positivity
theorem unchanged_form(H f:ℝ):pull (shearScale H) (F5 f)=F5 f:=by
 funext J
 have ha:aSet=({0,1,2,3,4}:Finset IX):=by decide
 have hs:sSet=({5,6,7,8,9}:Finset IX):=by decide
 have A:scaleProduct (shearScale H) A5=1:=by
  change (∏i∈aSet,shearScale H i)=1;rw [ha];simp [shearScale,←exp_add] <;>ring
 have S:scaleProduct (shearScale H) S5=1:=by change (∏i∈sSet,shearScale H i)=1;rw [hs];simp [shearScale]
 by_cases h:J=A5
 · subst J;simp [pull,A]
 · by_cases j:J=S5
   · subst J;simp [pull,S]
   · simp [pull,F5,volumeGen,h,j]
theorem reciprocal_stress(H f:ℝ):
 coordinateRR (shearScale H) f 1 1/(shearScale H 1)^2=
 coordinateRR (shearScale H) f 2 2/(shearScale H 2)^2:=by
 rw [physical_rr _ (shear_nonzero H),physical_rr _ (shear_nonzero H)]
 -- use the factorial-normalized actual stress in the original frame
 have h:RRstress f 1 1=RRstress f 2 2:=by
  rw [ordered_contraction,ordered_contraction];norm_num [orientWeight,eta,aSet]
 change shearScale H 1*shearScale H 1*RRstress f 1 1/(shearScale H 1)^2=
  shearScale H 2*shearScale H 2*RRstress f 2 2/(shearScale H 2)^2
 rw [h];field_simp [shear_nonzero H 1,shear_nonzero H 2] <;>ring
end AdS5CFT4.Protected.KK.Shear
#print axioms AdS5CFT4.Protected.KK.Shear.reciprocal_stress
#print axioms AdS5CFT4.Protected.KK.Shear.unchanged_form
