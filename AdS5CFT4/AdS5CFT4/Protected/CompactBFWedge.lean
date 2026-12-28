import AdS5CFT4.Protected.CompactBFAction

/-! Genuine local exterior Leibniz rule for the compact BF boundary
primitive b∧c. The antisymmetric wedge coefficients are finite oriented
subset shuffles in the actual five-dimensional chart. This uses real
space derivatives, not a replacement of them by formal variables. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.CompactBF
open Finset
open scoped BigOperators

def wedge4(b c:RealField):RealField:=fun x J=>∑I:Slot,
 if I.card=2∧I⊆J∧(J\I).card=2 then (sort5 I (J\I):ℝ)*b x I*c x (J\I) else 0
def erased(k:Idx)(I:Slot):Slot:=Iᶜ.erase k
def fourCoeff(k:Idx)(I:Slot):ℤ:=if I.card=2∧k∈Iᶜ then sort5 I (erased k I) else 0
def topCoeff(k:Idx)(I:Slot):ℤ:=if I.card=2∧k∈Iᶜ then sort5 I Iᶜ*(-1:ℤ)^before Iᶜ k else 0
set_option maxRecDepth 7000 in
lemma erased_eq:∀k:Idx,∀I:Slot,((univ:Slot).erase k)\I=erased k I:=by decide +kernel
set_option maxRecDepth 7000 in
lemma valid_four:∀k:Idx,∀I:Slot,(I.card=2∧I⊆(univ:Slot).erase k∧(((univ:Slot).erase k)\I).card=2)↔I.card=2∧k∈Iᶜ:=by decide +kernel
set_option maxRecDepth 7000 in
lemma actual_top_sign:∀k:Idx,∀I:Slot,(-1:ℤ)^before (univ:Slot) k*fourCoeff k I=topCoeff k I:=by decide +kernel
lemma wedge4_top_read(b c:RealField)(x:Chart)(k:Idx):wedge4 b c x ((univ:Slot).erase k)=
 ∑I:Slot,(fourCoeff k I:ℝ)*b x I*c x (erased k I):=by
 unfold wedge4;apply sum_congr rfl;intro I hi
 unfold fourCoeff
 by_cases H:I.card=2∧k∈Iᶜ
 · rw [if_pos ((valid_four k I).mpr H),if_pos H,erased_eq]
 · rw [if_neg (fun G=>H ((valid_four k I).mp G)),if_neg H];simp

def swapErase(k:Idx)(I:Slot):Slot:=if k∈I then I else erased k I
set_option maxRecDepth 7000 in
lemma swap_twice:∀k:Idx,∀I:Slot,swapErase k (swapErase k I)=I:=by decide +kernel
def swapEquiv(k:Idx):Slot≃Slot where
 toFun:=swapErase k
 invFun:=swapErase k
 left_inv:=swap_twice k
 right_inv:=swap_twice k
set_option maxRecDepth 7000 in
lemma swap_top_sign:∀k:Idx,∀I:Slot,topCoeff k (swapErase k I)=topCoeff k I:=by decide +kernel
set_option maxRecDepth 7000 in
lemma swap_when_nonzero:∀k:Idx,∀I:Slot,topCoeff k I≠0→swapErase k I=erased k I∧erased k (swapErase k I)=I:=by decide +kernel

def partR(b:RealField)(x:Chart)(I:Slot)(k:Idx):ℝ:=fderiv ℝ (fun y=>b y I) x (basis k)
lemma wedge4_actual_partial(b c:RealField)(x:Chart)(k:Idx)
 (hb:∀I,DifferentiableAt ℝ (fun y=>b y I) x)(hc:∀I,DifferentiableAt ℝ (fun y=>c y I) x):
 partR (wedge4 b c) x ((univ:Slot).erase k) k=
 ∑I:Slot,(fourCoeff k I:ℝ)*(partR b x I k*c x (erased k I)+b x I*partR c x (erased k I) k):=by
 unfold partR
 simp_rw [wedge4_top_read]
 have S (I:Slot):DifferentiableAt ℝ (fun y:Chart=>(fourCoeff k I:ℝ)*b y I*c y (erased k I)) x:=((hb I).const_mul _).mul (hc _)
 rw [fderiv_fun_sum (A:=fun I:Slot=>fun y:Chart=>(fourCoeff k I:ℝ)*b y I*c y (erased k I)) (u:=univ) (fun I _=>S I)]
 let ev:(Chart→L[ℝ]ℝ)→+ℝ:={toFun:=fun f=>f (basis k),map_zero':=rfl,map_add':=fun _ _=>rfl}
 change ev (∑I:Slot,fderiv ℝ (fun y=>(fourCoeff k I:ℝ)*b y I*c y (erased k I)) x)=_
 rw [map_sum]
 apply sum_congr rfl;intro I hi
 change fderiv ℝ (fun y=>(fourCoeff k I:ℝ)*b y I*c y (erased k I)) x (basis k)=_
 rw [fderiv_fun_mul ((hb I).const_mul _) (hc _),fderiv_const_mul (hb I)]
 simp;ring

def rightSum(b c:RealField)(x:Chart):ℝ:=∑k:Idx,∑I:Slot,(topCoeff k I:ℝ)*b x I*partR c x (erased k I) k
lemma actual_right_wedge(b c:RealField)(x:Chart):rightSum b c x=realWedge (b x) (dR c x):=by
 unfold rightSum realWedge;rw [sum_comm]
 apply sum_congr rfl;intro I hi
 by_cases H:I.card=2
 · rw [if_pos H];unfold dR;rw [mul_sum]
   have E(k:Idx):(topCoeff k I:ℝ)*b x I*partR c x (erased k I) k=
     if k∈Iᶜ then (sort5 I Iᶜ:ℝ)*b x I*((-1:ℝ)^before Iᶜ k*partR c x (erased k I) k) else 0:=by
       unfold topCoeff
       -- The card condition and membership are evaluated separately.
       by_cases K:k∈Iᶜ <;>simp [H,K] <;>ring
   simp_rw [E,←sum_filter]
   rw [show (univ.filter fun k:Idx=>k∈Iᶜ)=Iᶜ by ext k;simp]
   rfl
 · simp [topCoeff,H]

lemma exchange_top_wedge(b c:RealField)(x:Chart)(k:Idx):
 (∑I:Slot,(topCoeff k I:ℝ)*partR b x I k*c x (erased k I))=
 ∑I:Slot,(topCoeff k I:ℝ)*c x I*partR b x (erased k I) k:=by
 rw [←Equiv.sum_comp (swapEquiv k) (fun I:Slot=>(topCoeff k I:ℝ)*partR b x I k*c x (erased k I))]
 apply sum_congr rfl;intro I hi
 change (topCoeff k (swapErase k I):ℝ)*partR b x (swapErase k I) k*c x (erased k (swapErase k I))=_
 rw [swap_top_sign]
 by_cases H:topCoeff k I=0
 · simp [H]
 · obtain ⟨A,B⟩:=swap_when_nonzero k I H
   rw [B,A];ring

theorem actual_top_Leibniz(b c:RealField)(x:Chart)
 (hb:∀I,DifferentiableAt ℝ (fun y=>b y I) x)(hc:∀I,DifferentiableAt ℝ (fun y=>c y I) x):
 dR (wedge4 b c) x univ=realWedge (c x) (dR b x)+realWedge (b x) (dR c x):=by
 change (∑k:Idx,(-1:ℝ)^before (univ:Slot) k*partR (wedge4 b c) x (univ.erase k) k)=_
 simp_rw [wedge4_actual_partial b c x _ hb hc,mul_sum]
 have E(k:Idx)(I:Slot):(-1:ℝ)^before (univ:Slot) k*((fourCoeff k I:ℝ)*(partR b x I k*c x (erased k I)+b x I*partR c x (erased k I) k))=
   (topCoeff k I:ℝ)*partR b x I k*c x (erased k I)+(topCoeff k I:ℝ)*b x I*partR c x (erased k I) k:=by
   have R:((-1:ℝ)^before (univ:Slot) k)*(fourCoeff k I:ℝ)=(topCoeff k I:ℝ):=by exact_mod_cast actual_top_sign k I
   rw [←mul_assoc,R];ring
 simp_rw [E,sum_add_distrib,exchange_top_wedge]
 change rightSum c b x+rightSum b c x=_
 rw [actual_right_wedge,actual_right_wedge]
#print axioms actual_top_Leibniz
end AdS5CFT4.Protected.KK.ThreeForm.CompactBF
