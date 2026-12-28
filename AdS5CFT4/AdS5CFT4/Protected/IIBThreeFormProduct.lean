import AdS5CFT4.Protected.IIBThreeFormExterior
/-! The true product 3-form built from an AdS 2-form B and one
sphere scalar Y. Definitions below are coordinate components, with
the original metric volume and real component derivatives retained.
At a smooth point d(B Y)=d_A B Y+B d_S Y. Its 10d Hodge has exactly
two bidegrees: (*_A d_A B)(*_S Y) and -(*_A B)(*_S d_S Y). -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset
open AdS5CFT4.Moduli.IIB
open scoped BigOperators
def aScale(L:ℝ)(x:Chart):ℝ:=L/x 4
def sScale(L:ℝ)(y:Chart):ℝ:=2*L/(1+∑i:Idx,y i^2)
def yField(Y:Chart→ℂ):Field:=fun y _=>Y y
def starFieldA(L:ℝ)(p:ℕ)(B:Field):Field:=fun x=>starA (aScale L x) p (B x)
def starFieldS(L:ℝ)(q:ℕ)(C:Field):Field:=fun y=>starS (sScale L y) q (C y)
def splitG(B:Field)(Y:Chart→ℂ):Field10:=fun x I J=>
 productField 3 0 (d5 B) (yField Y) x I J+productField 2 1 B (d5 (yField Y)) x I J
theorem potential_read(B:Field)(Y:Chart→ℂ)(x:ProductChart)(I J:Slot)
 (hB:smoothAt B x.1)(hY:DifferentiableAt ℝ Y x.2):
 d10 (productField 2 0 B (yField Y)) x I J=splitG B Y x I J:=by
 have h:smoothAt (yField Y) x.2:=fun _=>hY
 by_cases A:I.card=3 ∧ J.card=0
 · rw [derivative_A 2 0 B _ x I J A.1 A.2 hB h]
   have N:I.card≠2:=by omega
   simp [splitG,productField,A.1,A.2,N]
 by_cases S:I.card=2 ∧ J.card=1
 · rw [derivative_S 2 0 B _ x I J S.1 S.2 hB h]
   have N:I.card≠3:=by omega
   simp [splitG,productField,S.1,S.2,N]
 rw [derivative_other 2 0 B _ _ _ _ (by exact ⟨A,S⟩)]
 simp only [splitG,productField,A,S,ite_false,add_zero]
def starG(L:ℝ)(B:Field)(Y:Chart→ℂ):Field10:=fun x I J=>
 if I.card=2 ∧ J.card=5 then
 rawStar (aScale L x.1) (sScale L x.2) 3 0 (d5 B x.1) (yField Y x.2) I J
 else if I.card=3 ∧ J.card=4 then
 rawStar (aScale L x.1) (sScale L x.2) 2 1 (B x.1) (d5 (yField Y) x.2) I J
 else 0
def starSplit(L:ℝ)(B:Field)(Y:Chart→ℂ):Field10:=fun x I J=>
 productField 2 5 (starFieldA L 3 (d5 B)) (starFieldS L 0 (yField Y)) x I J-
 productField 3 4 (starFieldA L 2 B) (starFieldS L 1 (d5 (yField Y))) x I J
lemma positive_a{L:ℝ}{x:Chart}(hL:0<L)(hx:0<x 4):0<aScale L x:=div_pos hL hx
lemma positive_s{L:ℝ}(hL:0<L)(y:Chart):0<sScale L y:=by unfold sScale;positivity
theorem star_read{L:ℝ}(B:Field)(Y:Chart→ℂ)(x:ProductChart)(I J:Slot):
 starG L B Y x I J=starSplit L B Y x I J:=by
 -- The equality of the algebraic metric factors holds even at a
 -- formal degenerate chart value; physics is only on L,z>0.
 have H(p q:ℕ):aScale L x.1^5*sScale L x.2^5/(((aScale L x.1)^2)^p*((sScale L x.2)^2)^q)=
   hScale (aScale L x.1) p*hScale (sScale L x.2) q:=by
    unfold hScale;ring
 by_cases A:I.card=2 ∧ J.card=5
 · have N:I.card≠3:=by omega
   unfold starG starSplit productField
   rw [if_pos A,if_pos A,if_neg (show ¬(I.card=3 ∧ J.card=4) by omega),sub_zero]
   unfold starFieldA starFieldS rawStar starA starS
   rw [H,sign_30 Iᶜ Jᶜ (by simp [card_compl,A.1]) (by simp [card_compl,A.2])]
   push_cast;ring
 by_cases S:I.card=3 ∧ J.card=4
 · unfold starG starSplit productField
   rw [if_neg A,if_pos S,if_neg A,if_pos S,zero_sub]
   unfold starFieldA starFieldS rawStar starA starS
   rw [H,sign_21 Iᶜ Jᶜ (by simp [card_compl,S.1]) (by simp [card_compl,S.2])]
   push_cast;ring
 simp [starG,starSplit,productField,A,S]
def smoothAt10(W:Field10)(x:ProductChart):Prop:=∀I J:Slot,DifferentiableAt ℝ (fun y=>W y I J) x
lemma smooth_product(p q:ℕ)(A C:Field)(x:ProductChart)(hA:smoothAt A x.1)(hC:smoothAt C x.2):
 smoothAt10 (productField p q A C) x:=by
 intro I J
 by_cases h:I.card=p ∧ J.card=q
 · simp only [productField,h,if_true]
   exact ((hA I).comp x differentiableAt_fst).mul ((hC J).comp x differentiableAt_snd)
 · simp [productField,h]
lemma d10_sub(W V:Field10)(x:ProductChart)(I J:Slot)(hW:smoothAt10 W x)(hV:smoothAt10 V x):
 d10 (fun y I J=>W y I J-V y I J) x I J=d10 W x I J-d10 V x I J:=by
 unfold d10 partialA partialS
 have A(i:Idx):
   fderiv ℝ (fun y=>W y (I.erase i) J-V y (I.erase i) J) x (basis i,0)=
   fderiv ℝ (fun y=>W y (I.erase i) J) x (basis i,0)-fderiv ℝ (fun y=>V y (I.erase i) J) x (basis i,0):=by
    rw [fderiv_fun_sub (hW _ _) (hV _ _)] <;>rfl
 have B(j:Idx):
   fderiv ℝ (fun y=>W y I (J.erase j)-V y I (J.erase j)) x (0,basis j)=
   fderiv ℝ (fun y=>W y I (J.erase j)) x (0,basis j)-fderiv ℝ (fun y=>V y I (J.erase j)) x (0,basis j):=by
    rw [fderiv_fun_sub (hW _ _) (hV _ _)] <;>rfl
 simp_rw [A,B,mul_sub,Finset.sum_sub_distrib]
 ring
/-- Exact (3,5) and (4,4) components after differentiating the curved
Hodge, including both signs. The smoothness hypotheses are ordinary
local regularity of these coordinate coefficients. -/
theorem differentiated_star(L:ℝ)(B:Field)(Y:Chart→ℂ)(x:ProductChart)
 (hAB:smoothAt (starFieldA L 3 (d5 B)) x.1)
 (hAY:smoothAt (starFieldS L 0 (yField Y)) x.2)
 (hBB:smoothAt (starFieldA L 2 B) x.1)
 (hBY:smoothAt (starFieldS L 1 (d5 (yField Y))) x.2)
 (I J:Slot):
 (I.card=3→J.card=5→
 d10 (starG L B Y) x I J=
 d5 (starFieldA L 3 (d5 B)) x.1 I*starFieldS L 0 (yField Y) x.2 J+
 starFieldA L 2 B x.1 I*d5 (starFieldS L 1 (d5 (yField Y))) x.2 J) ∧
 (I.card=4→J.card=4→
 d10 (starG L B Y) x I J= -(d5 (starFieldA L 2 B) x.1 I*starFieldS L 1 (d5 (yField Y)) x.2 J)):=by
 have E:starG L B Y=starSplit L B Y:=by funext y K M;exact star_read B Y y K M
 rw [E];unfold starSplit
 rw [d10_sub _ _ _ _ _ (smooth_product 2 5 _ _ _ hAB hAY) (smooth_product 3 4 _ _ _ hBB hBY)]
 constructor
 · intro hi hj
   rw [derivative_A 2 5 _ _ _ _ _ hi hj hAB hAY,derivative_S 3 4 _ _ _ _ _ hi hj hBB hBY]
   norm_num <;>ring
 · intro hi hj
   rw [derivative_other 2 5 _ _ _ _ _ (by constructor <;> omega),derivative_A 3 4 _ _ _ _ _ hi hj hBB hBY]
   ring
/-- Wedge with the actual canonical RR magnetic five-volume and
external d_A B. The A-volume wedge and the (2,1) G term overlap
in their respective five-dimensional factor and vanish. -/
def rrWedgeSign(I J:Finset RR.IX):ℤ:=if Disjoint I J then RR.shuffle I J else 0
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem rr_overlap : ∀I J:Slot,(I.card=3 ∧ J.card=0)∨(I.card=2 ∧ J.card=1)→ rrWedgeSign RR.aSet (join I J)=0:=by decide
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem rr_overlap_S : ∀I J:Slot,I.card=2→J.card=1→ rrWedgeSign RR.sSet (join I J)=0:=by decide
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem rr_nonzero : ∀I:Slot,I.card=3→ rrWedgeSign RR.sSet (join I ∅)= -1:=by decide
def rrMagneticWedge(L:ℝ)(B:Field)(Y:Chart→ℂ)(x:ProductChart)(I:Slot):ℂ:=
 (4/L:ℝ)*((sScale L x.2)^5:ℝ)*(rrWedgeSign RR.sSet (join I ∅):ℂ)*d5 B x.1 I*Y x.2
theorem rr_magnetic_read(L:ℝ)(B:Field)(Y:Chart→ℂ)(x:ProductChart)(I:Slot)(hi:I.card=3):
 rrMagneticWedge L B Y x I= -(4/L:ℝ)*((sScale L x.2)^5:ℝ)*d5 B x.1 I*Y x.2:=by
 unfold rrMagneticWedge;rw [rr_nonzero I hi];push_cast;ring
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.potential_read
#print axioms AdS5CFT4.Protected.KK.ThreeForm.differentiated_star
#print axioms AdS5CFT4.Protected.KK.ThreeForm.rr_magnetic_read
