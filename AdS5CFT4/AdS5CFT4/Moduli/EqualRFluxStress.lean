import AdS5CFT4.Moduli.EqualRFluxHodge
/-! Full ten-dimensional F5 stress in the pure-electric equal-charge
orthonormal frame. Contract actual increasing-subset four-form
interiors with the Lorentzian inverse sign and the genuine 4!/96
normalization. The six supports intersect pairwise in at most
three indices, so off-diagonal stress terms cannot be dropped by
assumption: they vanish by the actual support contraction. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR
open IIB.RR Finset Real
open scoped BigOperators

def eraseSlot(I:Sub 5)(i:IX):Sub 4:=
  if h:i∈I.val then ⟨I.val.erase i,by rw [Finset.card_erase_of_mem h,I.property]⟩ else omitted i
def slotAmp(I:Sub 5)(i:IX):ℝ:=if i∈I.val then (insSign i (eraseSlot I i):ℝ) else 0
lemma erase_read(I:Sub 5)(i:IX)(h:i∈I.val):(eraseSlot I i).val=I.val.erase i:=by simp [eraseSlot,h]

theorem interior_generator(I:Sub 5)(i:IX)(J:Sub 4):
    IIB.RR.interior i (volumeGen I) J=slotAmp I i*volumeGen (eraseSlot I i) J:=by
  by_cases hi:i∈I.val
  · by_cases hj:i∈J.val
    · have ne:J≠eraseSlot I i:=by
        intro e
        rw [e,erase_read I i hi] at hj
        exact (Finset.notMem_erase i I.val) hj
      simp [IIB.RR.interior,hj,slotAmp,hi,volumeGen,ne]
    · let K:Sub 5:=⟨insert i J.val,by simp [J.property,hj]⟩
      have iff:K=I ↔ J=eraseSlot I i:=by
        constructor
        · intro h
          apply Subtype.ext
          rw [erase_read I i hi,←h]
          exact (Finset.erase_insert hj).symm
        · intro h
          apply Subtype.ext
          change insert i J.val=I.val
          rw [h,erase_read I i hi,Finset.insert_erase hi]
      unfold IIB.RR.interior
      rw [dif_neg hj]
      change (insSign i J:ℝ)*volumeGen I K=_
      by_cases h:K=I
      · rw [h,iff.mp h]
        simp [volumeGen,slotAmp,hi]
      · simp [volumeGen,h,slotAmp,hi,mt iff.mpr h]
  · by_cases hj:i∈J.val
    · simp [IIB.RR.interior,hj,slotAmp,hi]
    · let K:Sub 5:=⟨insert i J.val,by simp [J.property,hj]⟩
      have ne:K≠I:=by
        intro h
        apply hi
        rw [←h]
        exact mem_insert_self _ _
      unfold IIB.RR.interior
      rw [dif_neg hj]
      change (insSign i J:ℝ)*volumeGen I K=_
      simp [volumeGen,ne,slotAmp,hi]

lemma supports_small :∀a b:Fin 6,a≠b→((fiveSlot a).val∩(fiveSlot b).val).card≤3:=by decide
lemma matching_erase {a b:Fin 6}{i j:IX}(hi:i∈(fiveSlot a).val)(hj:j∈(fiveSlot b).val)
    (E:eraseSlot (fiveSlot a) i=eraseSlot (fiveSlot b) j):i=j ∧ a=b:=by
  have sub:(eraseSlot (fiveSlot a) i).val⊆(fiveSlot a).val∩(fiveSlot b).val:=by
    intro k hk
    have h1: k∈(fiveSlot a).val:=by rw [erase_read _ _ hi] at hk;exact mem_of_mem_erase hk
    have h2: k∈(fiveSlot b).val:=by rw [E,erase_read _ _ hj] at hk;exact mem_of_mem_erase hk
    exact mem_inter.2 ⟨h1,h2⟩
  have c:=card_le_card sub
  rw [(eraseSlot (fiveSlot a) i).property] at c
  have e:a=b:=by by_contra h;have z:=supports_small a b h;omega
  subst b
  refine ⟨?_,rfl⟩
  by_contra h
  have a1:i∈(eraseSlot (fiveSlot a) j).val:=by rw [erase_read _ _ hj];exact mem_erase.2 ⟨h,hi⟩
  rw [←E,erase_read _ _ hi] at a1
  exact (notMem_erase i (fiveSlot a).val) a1

lemma sign_squared:∀(a:Fin 6)(i:IX),(insSign i (eraseSlot (fiveSlot a) i))^2=1:=by decide
def diagWeight(a:Fin 6)(i:IX):ℤ:=if i∈(fiveSlot a).val then raising (eraseSlot (fiveSlot a) i) else 0

theorem actual_pair_inner(a b:Fin 6)(i j:IX):
    inducedInner (IIB.RR.interior i (volumeGen (fiveSlot a))) (IIB.RR.interior j (volumeGen (fiveSlot b)))=
      if i=j ∧ a=b then (diagWeight a i:ℝ) else 0:=by
  unfold inducedInner
  simp_rw [interior_generator]
  by_cases hi:i∈(fiveSlot a).val
  · by_cases hj:j∈(fiveSlot b).val
    · by_cases E:eraseSlot (fiveSlot a) i=eraseSlot (fiveSlot b) j
      · obtain ⟨ij,ab⟩:=matching_erase hi hj E
        subst j;subst b
        simp [volumeGen,slotAmp,hi,diagWeight,mul_ite,ite_mul]
        have h:=congrArg (fun z:ℤ=>(z:ℝ)) (sign_squared a i)
        push_cast at h
        linear_combination (raising (eraseSlot (fiveSlot a) i):ℝ)*h
      · have ne:¬(i=j ∧ a=b):=by rintro ⟨ij,ab⟩;subst j;subst b;exact E rfl
        rw [if_neg ne]
        apply sum_eq_zero
        intro k _
        by_cases h:k=eraseSlot (fiveSlot a) i
        · subst k;simp [volumeGen,E]
        · simp [volumeGen,h]
    · by_cases E:i=j ∧ a=b
      · obtain ⟨ij,ab⟩:=E
        subst j;subst b
        exact (hj hi).elim
      · simp [slotAmp,hj,E]
  · by_cases E:i=j ∧ a=b
    · obtain ⟨ij,ab⟩:=E
      subst j;subst b
      simp [slotAmp,diagWeight,hi]
    · simp [slotAmp,hi,E]

theorem interior_sparse(f e:ℝ)(i:IX)(J:Sub 4):
    IIB.RR.interior i (liftedFive f e) J=
      ∑a:Fin 6,fiveCoeff f e a*IIB.RR.interior i (volumeGen (fiveSlot a)) J:=by
  by_cases h:i∈J.val
  · simp [IIB.RR.interior,h]
  · let K:Sub 5:=⟨insert i J.val,by simp [J.property,h]⟩
    have E:IIB.RR.interior i (liftedFive f e) J=(insSign i J:ℝ)*liftedFive f e K:=by
      unfold IIB.RR.interior;rw [dif_neg h]
    have F(a:Fin 6):IIB.RR.interior i (volumeGen (fiveSlot a)) J=
      (insSign i J:ℝ)*volumeGen (fiveSlot a) K:=by
      unfold IIB.RR.interior;rw [dif_neg h]
    rw [E,actual_sparse_five,mul_sum]
    simp_rw [F]
    apply sum_congr rfl
    intro a _
    ring

theorem contraction_sparse(f e:ℝ)(i j:IX):
    inducedInner (IIB.RR.interior i (liftedFive f e)) (IIB.RR.interior j (liftedFive f e))=
      ∑a:Fin 6,∑b:Fin 6,fiveCoeff f e a*fiveCoeff f e b*
        inducedInner (IIB.RR.interior i (volumeGen (fiveSlot a))) (IIB.RR.interior j (volumeGen (fiveSlot b))) :=by
  unfold inducedInner
  simp_rw [interior_sparse]
  calc
    _=∑J:Sub 4,∑a:Fin 6,∑b:Fin 6,(raising J:ℝ)*
      (fiveCoeff f e a*IIB.RR.interior i (volumeGen (fiveSlot a)) J)*
      (fiveCoeff f e b*IIB.RR.interior j (volumeGen (fiveSlot b)) J):=by
        simp_rw [mul_sum,sum_mul]
        apply sum_congr rfl
        intro J _
        rw [sum_comm]
    _=∑a:Fin 6,∑b:Fin 6,∑J:Sub 4,(raising J:ℝ)*
      (fiveCoeff f e a*IIB.RR.interior i (volumeGen (fiveSlot a)) J)*
      (fiveCoeff f e b*IIB.RR.interior j (volumeGen (fiveSlot b)) J):=by
        rw [sum_comm];apply sum_congr rfl;intro a _;rw [sum_comm]
    _=_:=by
      apply sum_congr rfl;intro a _
      apply sum_congr rfl;intro b _
      rw [mul_sum]
      apply sum_congr rfl;intro J _
      ring

lemma bg_weight:∀i:IX,diagWeight 0 i+diagWeight 1 i=
    if i=0 then 1 else if i.val<5 then -1 else 1:=by decide
lemma electric_weight:∀i:IX,diagWeight 2 i+diagWeight 3 i+diagWeight 4 i+diagWeight 5 i=
    if i=1∨i=9 then -2 else if i.val<5 then 2 else 0:=by decide

def bgSign(i:IX):ℝ:=if i=0 then 1 else if i.val<5 then -1 else 1
def eSign(i:IX):ℝ:=if i=1∨i=9 then -2 else if i.val<5 then 2 else 0

def liftedStress(f e:ℝ)(i j:IX):ℝ:=
  ((Fintype.card (Equiv.Perm (Fin 4)):ℕ):ℝ)*inducedInner (IIB.RR.interior i (liftedFive f e)) (IIB.RR.interior j (liftedFive f e))/96
theorem full_sparse_stress(f e:ℝ)(i j:IX):
    liftedStress f e i j=if i=j then (f^2*bgSign i+e^2*eSign i)/4 else 0:=by
  unfold liftedStress
  rw [contraction_sparse]
  have card:Fintype.card (Equiv.Perm (Fin 4))=24:=by rw [Fintype.card_perm];decide
  rw [card]
  simp_rw [actual_pair_inner]
  by_cases ij:i=j
  · subst j
    simp only [true_and,if_pos rfl,mul_ite,mul_zero]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    unfold bgSign eSign
    simp [fiveCoeff,Fin.sum_univ_succ]
    have h:=congrArg (fun z:ℤ=>(z:ℝ)) (bg_weight i)
    have k:=congrArg (fun z:ℤ=>(z:ℝ)) (electric_weight i)
    push_cast at h k
    linear_combination (norm:=ring_nf) f^2/4*h+e^2/4*k
    all_goals split_ifs <;>ring
  · simp [ij]

def canonicalStress(L E:ℝ)(i j:IX):ℝ:=liftedStress (4/L) (E/sqrt 3) i j
theorem all_canonical_10d_stress(L E:ℝ)(i j:IX):
    canonicalStress L E i j=if i=j then 4/L^2*bgSign i+E^2/12*eSign i else 0:=by
  unfold canonicalStress
  rw [full_sparse_stress]
  split_ifs
  · rw [div_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ)≤3)]
    ring
  · rfl
#print axioms matching_erase
#print axioms full_sparse_stress
#print axioms all_canonical_10d_stress
end AdS5CFT4.Moduli.EqualR
