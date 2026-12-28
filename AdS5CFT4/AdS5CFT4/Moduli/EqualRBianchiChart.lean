import AdS5CFT4.Moduli.EqualRFluxHodge
import AdS5CFT4.Moduli.EqualRHopfGeometry
/-! Actual coordinate coefficients on the open squared-polar chart
P=μ₁², Q=μ₂², μ₃²=1−P−Q (positive triangle). Coordinates are
(v,r,x¹,x²,x³,P,Q,φ₁,φ₂,φ₃). Here
η=P dφ₁+Q dφ₂+(1−P−Q)dφ₃,
J=(dP∧(dφ₁−dφ₃)+dQ∧(dφ₂−dφ₃))/2.
The table below is the explicit ordered exterior-coefficient form of
(4/L)(J_L²∧θ/2−vol₅)+(1/√3)(*_5F∧J_L−F∧J_L∧θ)
for the actual purely electric planar RN solution. Closure is
checked against EVERY coordinate six-index slot, retaining the
nontrivial magnetic θ contribution. This is not merely the
earlier Cartan single Maxwell source projection. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR
open IIB.RR Finset Real
open scoped BigOperators
abbrev Chart:=IX→ℝ

def Dcoef(L a r:ℝ):ℝ:=Charge.fluxE a r*L^3/(2*sqrt 3)
def Ccoef(L a:ℝ):ℝ:=a/(L*sqrt 3)
def chartSlot(k:Fin 15):Sub 5:= ![
  A5,S5,⟨{0,5,6,7,8},by decide⟩,⟨{0,5,6,7,9},by decide⟩,⟨{0,5,6,8,9},by decide⟩,
  ⟨{2,3,4,5,7},by decide⟩,⟨{2,3,4,5,9},by decide⟩,⟨{2,3,4,6,8},by decide⟩,⟨{2,3,4,6,9},by decide⟩,
  ⟨{0,1,5,7,8},by decide⟩,⟨{0,1,5,7,9},by decide⟩,⟨{0,1,5,8,9},by decide⟩,
  ⟨{0,1,6,7,8},by decide⟩,⟨{0,1,6,7,9},by decide⟩,⟨{0,1,6,8,9},by decide⟩] k

def chartCoeff(L H a:ℝ)(x:Chart)(k:Fin 15):ℝ:=
  let A:=L^3*Charge.phi H a (x 1)/sqrt 3
  let B:=Ccoef L a
  let D:=Dcoef L a (x 1)
  ![-4/L*(x 1/L)^3,-L^4,-A,A,-A,B,-B,B,-B,
    D*x 6,D*(1-x 6),D*x 6,-D*x 5,D*x 5,D*(1-x 5)] k
def coordinateFive(L H a:ℝ)(x:Chart):Form 5:=fun I=>∑k:Fin 15,chartCoeff L H a x k*volumeGen (chartSlot k) I

/-- Only these components can have a partial derivative outside their
own exterior support. Their displayed values are independently
verified with actual real derivatives below. -/
def derivativeIndex(k:Fin 15):IX:=![0,0,1,1,1,0,0,0,0,6,6,6,5,5,5] k
def derivativeCoeff(L a:ℝ)(r:ℝ)(k:Fin 15):ℝ:=
  let D:=Dcoef L a r
  ![0,0,-2*D,2*D,-2*D,0,0,0,0,D,-D,D,-D,D,-D] k
def partialTable(L a:ℝ)(r:ℝ)(k:Fin 15)(i:IX):ℝ:=
  if i=derivativeIndex k then derivativeCoeff L a r k else 0

section
variable {L H a:ℝ}{x:Chart}
theorem actual_outside_partial(rp:0<x 1)(k:Fin 15)(i:IX)(hi:i∉(chartSlot k).val):
    HasDerivAt (fun t=>chartCoeff L H a (Function.update x i t) k)
      (partialTable L a (x 1) k i) (x i):=by
  have phiD:=Charge.electric_gauge H a rp
  have A:HasDerivAt (fun t:ℝ=>L^3*Charge.phi H a t/sqrt 3) (2*Dcoef L a (x 1)) (x 1):=by
    apply ((phiD.const_mul (L^3)).div_const (sqrt 3)).congr_deriv
    unfold Dcoef;ring
  have B(c y:ℝ):HasDerivAt (fun t:ℝ=>c*t) c y:=by simpa using (hasDerivAt_id y).const_mul c
  have subD (c y:ℝ):HasDerivAt (fun t:ℝ=>c*(1-t)) (-c) y:=by
    simpa using ((hasDerivAt_id y).const_sub 1).const_mul c
  fin_cases k
  · change HasDerivAt (fun t:ℝ=>-4/L*((Function.update x i t) 1/L)^3) (if i=0 then 0 else 0) (x i)
    have h1:i≠1:=by intro e;subst i;exact hi (by decide)
    simp only [Function.update_of_ne h1.symm]
    simp [hasDerivAt_const]
  · change HasDerivAt (fun t:ℝ=>-L^4) (if i=0 then 0 else 0) (x i)
    simp [hasDerivAt_const]
  · change HasDerivAt (fun t:ℝ=>-(L^3*Charge.phi H a ((Function.update x i t) 1)/sqrt 3)) (if i=1 then -2*Dcoef L a (x 1) else 0) (x i)
    by_cases h:i=1
    · subst i
      simpa [Function.update_self] using (A.fun_neg)
    · simp only [if_neg h,Function.update_of_ne (Ne.symm h)]
      exact hasDerivAt_const _ _
  · change HasDerivAt (fun t:ℝ=>L^3*Charge.phi H a ((Function.update x i t) 1)/sqrt 3) (if i=1 then 2*Dcoef L a (x 1) else 0) (x i)
    by_cases h:i=1
    · subst i
      simpa [Function.update_self] using (A)
    · simp only [if_neg h,Function.update_of_ne (Ne.symm h)]
      exact hasDerivAt_const _ _
  · change HasDerivAt (fun t:ℝ=>-(L^3*Charge.phi H a ((Function.update x i t) 1)/sqrt 3)) (if i=1 then -2*Dcoef L a (x 1) else 0) (x i)
    by_cases h:i=1
    · subst i
      simpa [Function.update_self] using (A.fun_neg)
    · simp only [if_neg h,Function.update_of_ne (Ne.symm h)]
      exact hasDerivAt_const _ _
  · change HasDerivAt (fun t:ℝ=>Ccoef L a) (if i=0 then 0 else 0) (x i)
    simp [hasDerivAt_const]
  · change HasDerivAt (fun t:ℝ=>-Ccoef L a) (if i=0 then 0 else 0) (x i)
    simp [hasDerivAt_const]
  · change HasDerivAt (fun t:ℝ=>Ccoef L a) (if i=0 then 0 else 0) (x i)
    simp [hasDerivAt_const]
  · change HasDerivAt (fun t:ℝ=>-Ccoef L a) (if i=0 then 0 else 0) (x i)
    simp [hasDerivAt_const]
  · change HasDerivAt (fun t:ℝ=>Dcoef L a ((Function.update x i t) 1)*((Function.update x i t) 6)) (if i=6 then Dcoef L a (x 1) else 0) (x i)
    have h1:i≠1:=by intro e;subst i;exact hi (by decide)
    simp only [Function.update_of_ne h1.symm]
    by_cases h:i=6
    · subst i
      simpa [Function.update_self] using (B _ _)
    · simp only [if_neg h,Function.update_of_ne (Ne.symm h)]
      exact hasDerivAt_const _ _
  · change HasDerivAt (fun t:ℝ=>Dcoef L a ((Function.update x i t) 1)*(1-((Function.update x i t) 6))) (if i=6 then -Dcoef L a (x 1) else 0) (x i)
    have h1:i≠1:=by intro e;subst i;exact hi (by decide)
    simp only [Function.update_of_ne h1.symm]
    by_cases h:i=6
    · subst i
      simpa [Function.update_self] using (subD _ _)
    · simp only [if_neg h,Function.update_of_ne (Ne.symm h)]
      exact hasDerivAt_const _ _
  · change HasDerivAt (fun t:ℝ=>Dcoef L a ((Function.update x i t) 1)*((Function.update x i t) 6)) (if i=6 then Dcoef L a (x 1) else 0) (x i)
    have h1:i≠1:=by intro e;subst i;exact hi (by decide)
    simp only [Function.update_of_ne h1.symm]
    by_cases h:i=6
    · subst i
      simpa [Function.update_self] using (B _ _)
    · simp only [if_neg h,Function.update_of_ne (Ne.symm h)]
      exact hasDerivAt_const _ _
  · change HasDerivAt (fun t:ℝ=>-Dcoef L a ((Function.update x i t) 1)*((Function.update x i t) 5)) (if i=5 then -Dcoef L a (x 1) else 0) (x i)
    have h1:i≠1:=by intro e;subst i;exact hi (by decide)
    simp only [Function.update_of_ne h1.symm]
    by_cases h:i=5
    · subst i
      simpa [Function.update_self] using (B (-Dcoef L a (x 1)) _)
    · simp only [if_neg h,Function.update_of_ne (Ne.symm h)]
      exact hasDerivAt_const _ _
  · change HasDerivAt (fun t:ℝ=>Dcoef L a ((Function.update x i t) 1)*((Function.update x i t) 5)) (if i=5 then Dcoef L a (x 1) else 0) (x i)
    have h1:i≠1:=by intro e;subst i;exact hi (by decide)
    simp only [Function.update_of_ne h1.symm]
    by_cases h:i=5
    · subst i
      simpa [Function.update_self] using (B _ _)
    · simp only [if_neg h,Function.update_of_ne (Ne.symm h)]
      exact hasDerivAt_const _ _
  · change HasDerivAt (fun t:ℝ=>Dcoef L a ((Function.update x i t) 1)*(1-((Function.update x i t) 5))) (if i=5 then -Dcoef L a (x 1) else 0) (x i)
    have h1:i≠1:=by intro e;subst i;exact hi (by decide)
    simp only [Function.update_of_ne h1.symm]
    by_cases h:i=5
    · subst i
      simpa [Function.update_self] using (subD _ _)
    · simp only [if_neg h,Function.update_of_ne (Ne.symm h)]
      exact hasDerivAt_const _ _
end

def erase6(S:Sub 6)(i:IX):Sub 5:=
  if h:i∈S.val then ⟨S.val.erase i,by rw [card_erase_of_mem h,S.property]⟩ else A5
def insertionSign(i:IX)(I:Sub 5):ℤ:=shuffle {i} I.val
def dCoordinateFive(L H a:ℝ)(x:Chart)(S:Sub 6):ℝ:=
  ∑i:IX,if i∈S.val then (insertionSign i (erase6 S i):ℝ)*
    deriv (fun t=>coordinateFive L H a (Function.update x i t) (erase6 S i)) (x i) else 0

theorem true_derivative_sum {L H a:ℝ}{x:Chart}(rp:0<x 1)(S:Sub 6)(i:IX)(hi:i∈S.val):
    HasDerivAt (fun t=>coordinateFive L H a (Function.update x i t) (erase6 S i))
      (∑k:Fin 15,partialTable L a (x 1) k i*volumeGen (chartSlot k) (erase6 S i)) (x i):=by
  unfold coordinateFive
  apply HasDerivAt.fun_sum
  intro k _
  by_cases h:erase6 S i=chartSlot k
  · have n:i∉(chartSlot k).val:=by
      rw [←h,erase6,dif_pos hi]
      exact notMem_erase _ _
    simp only [volumeGen,h,↓reduceIte,mul_one]
    exact actual_outside_partial rp k i n
  · simp [volumeGen,h,hasDerivAt_const]

def wedgeInsertion(i:IX)(I:Sub 5)(S:Sub 6):ℝ:=
  if i∈S.val then (insertionSign i (erase6 S i):ℝ)*volumeGen I (erase6 S i) else 0
theorem actual_dFive_table {L H a:ℝ}{x:Chart}(rp:0<x 1)(S:Sub 6):
    dCoordinateFive L H a x S=
      ∑k:Fin 15,derivativeCoeff L a (x 1) k*wedgeInsertion (derivativeIndex k) (chartSlot k) S:=by
  unfold dCoordinateFive
  calc
    _=∑i:IX,∑k:Fin 15,partialTable L a (x 1) k i*wedgeInsertion i (chartSlot k) S:=by
      apply sum_congr rfl;intro i _
      by_cases hi:i∈S.val
      · rw [if_pos hi,(true_derivative_sum rp S i hi).deriv,mul_sum]
        apply sum_congr rfl;intro k _;rw [wedgeInsertion,if_pos hi];ring
      · simp [hi,wedgeInsertion]
    _=_:=by
      rw [sum_comm];apply sum_congr rfl;intro k _
      simp [partialTable,ite_mul]

theorem wedgeInsertion_read(i:IX)(I:Sub 5)(hi:i∉I.val)(S:Sub 6):
    wedgeInsertion i I S=(insertionSign i I:ℝ)*
      volumeGen (⟨insert i I.val,by simp [I.property,hi]⟩:Sub 6) S:=by
  let K:Sub 6:=⟨insert i I.val,by simp [I.property,hi]⟩
  by_cases hS:i∈S.val
  · have E:erase6 S i=I ↔ S=K:=by
      constructor
      · intro e
        apply Subtype.ext
        change S.val=insert i I.val
        rw [←e]
        rw [erase6,dif_pos hS];exact (insert_erase hS).symm
      · intro e;subst S;apply Subtype.ext
        unfold erase6
        rw [dif_pos (show i∈K.val from mem_insert_self _ _)]
        exact erase_insert hi
    unfold wedgeInsertion
    rw [if_pos hS]
    change _=(insertionSign i I:ℝ)*volumeGen K S
    by_cases h:erase6 S i=I
    · rw [show volumeGen I (erase6 S i)=1 by simp [volumeGen,h],h,show volumeGen K S=1 by simp [volumeGen,E.mp h]]
    · simp [volumeGen,h,mt E.mpr h]
  · have h:S≠K:=by intro e;apply hS;rw [e];exact mem_insert_self _ _
    simp [wedgeInsertion,hS,volumeGen,h,K]

def S78:Sub 6:=⟨{0,1,5,6,7,8},by decide⟩
def S79:Sub 6:=⟨{0,1,5,6,7,9},by decide⟩
def S89:Sub 6:=⟨{0,1,5,6,8,9},by decide⟩
lemma slot_read(k:Fin 15)(T:Sub 6)(sgn:ℤ)
    (h:derivativeIndex k∉(chartSlot k).val)
    (e:insert (derivativeIndex k) (chartSlot k).val=T.val)
    (o:insertionSign (derivativeIndex k) (chartSlot k)=sgn)(S:Sub 6):
    wedgeInsertion (derivativeIndex k) (chartSlot k) S=(sgn:ℝ)*volumeGen T S:=by
  rw [wedgeInsertion_read _ _ h,o]
  have ht:(⟨insert (derivativeIndex k) (chartSlot k).val,by simp [(chartSlot k).property,h]⟩:Sub 6)=T:=Subtype.ext e
  rw [ht]

theorem full_coordinate_Bianchi {L H a:ℝ}{x:Chart}(rp:0<x 1)(S:Sub 6):
    dCoordinateFive L H a x S=0:=by
  rw [actual_dFive_table rp]
  have h2:=slot_read 2 S78 (-1) (by decide) (by decide) (by decide) S
  have h3:=slot_read 3 S79 (-1) (by decide) (by decide) (by decide) S
  have h4:=slot_read 4 S89 (-1) (by decide) (by decide) (by decide) S
  have h9:=slot_read 9 S78 (-1) (by decide) (by decide) (by decide) S
  have h10:=slot_read 10 S79 (-1) (by decide) (by decide) (by decide) S
  have h11:=slot_read 11 S89 (-1) (by decide) (by decide) (by decide) S
  have h12:=slot_read 12 S78 1 (by decide) (by decide) (by decide) S
  have h13:=slot_read 13 S79 1 (by decide) (by decide) (by decide) S
  have h14:=slot_read 14 S89 1 (by decide) (by decide) (by decide) S
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,derivativeCoeff,Matrix.cons_val_zero,Matrix.cons_val_succ,
    zero_mul,add_zero,zero_add]
  change -2*Dcoef L a (x 1)*wedgeInsertion (derivativeIndex 2) (chartSlot 2) S+
    (2*Dcoef L a (x 1)*wedgeInsertion (derivativeIndex 3) (chartSlot 3) S+
    (-2*Dcoef L a (x 1)*wedgeInsertion (derivativeIndex 4) (chartSlot 4) S+
    (Dcoef L a (x 1)*wedgeInsertion (derivativeIndex 9) (chartSlot 9) S+
    (-Dcoef L a (x 1)*wedgeInsertion (derivativeIndex 10) (chartSlot 10) S+
    (Dcoef L a (x 1)*wedgeInsertion (derivativeIndex 11) (chartSlot 11) S+
    (-Dcoef L a (x 1)*wedgeInsertion (derivativeIndex 12) (chartSlot 12) S+
    (Dcoef L a (x 1)*wedgeInsertion (derivativeIndex 13) (chartSlot 13) S+
    -Dcoef L a (x 1)*wedgeInsertion (derivativeIndex 14) (chartSlot 14) S)))))))=0
  rw [h2,h3,h4,h9,h10,h11,h12,h13,h14]
  norm_num
  ring

#print axioms actual_outside_partial
#print axioms actual_dFive_table
#print axioms full_coordinate_Bianchi
end AdS5CFT4.Moduli.EqualR
