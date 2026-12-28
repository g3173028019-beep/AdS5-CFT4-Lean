import AdS5CFT4.SUSY.ZaremboSpin
/-! The exact common kernel of selected Poincare supersymmetry
variations on the actual positive-complex-Weyl oscillator spinor.
A fifth unpaired mode imposes chirality and supplies the other two
scalar labels; it is not a fifth boundary direction. -/
noncomputable section
open AdS4CFT3.HopfClifford
namespace AdS5CFT4.SUSY.Zarembo
def bit(s:State):Bool:=decide (s.card%2=1)
lemma parity_occ:∀ (s:State)(b:Bool),parity s*occ b=if b=bit s then 1 else -1:=by decide
lemma chir_entry(v:V)(s:State)(b:Bool):
 chir v (s,b)=(if b=bit s then (1:ℂ) else -1)*v (s,b):=by
 rw [chir_read,←Int.cast_mul,parity_occ]
 split_ifs <;> norm_num
theorem chir_support(v:V):chir v=v↔∀ s b,b≠bit s→v (s,b)=0:=by
 constructor
 · intro h s b hb
   have E:=congr_fun h (s,b)
   rw [chir_entry,if_neg hb] at E
   linear_combination -E/2
 · intro h
   funext ⟨s,b⟩
   rw [chir_entry]
   by_cases hb:b=bit s
   · simp [hb]
   · simp [hb,h s b hb]
theorem P_support(j:Slot)(v:V):P j v=v↔∀s b,j∈s→v (s,b)=0:=by
 constructor
 · intro h s b hj
   have E:=congr_fun h (s,b)
   rw [P_read] at E
   simp [occupancy,hj] at E
   linear_combination -E/2
 · intro h
   funext ⟨s,b⟩
   rw [P_read]
   by_cases hj:j∈s <;>simp [occupancy,hj,h]
def selected(J:State):Submodule ℂ V where
 carrier:={v | chir v=v ∧ ∀ j∈J,gate j v=0}
 zero_mem':=by simp
 add_mem':=by
  intro u v hu hv
  change chir u=u ∧ ∀ j∈J,gate j u=0 at hu
  change chir v=v ∧ ∀ j∈J,gate j v=0 at hv
  change chir (u+v)=u+v ∧ ∀ j∈J,gate j (u+v)=0
  refine ⟨by simp [hu.1,hv.1],?_⟩
  intro j hj
  rw [map_add,hu.2 j hj,hv.2 j hj,add_zero]
 smul_mem':=by
  intro c v hv
  change chir v=v ∧ ∀j∈J,gate j v=0 at hv
  change chir (c • v)=c • v ∧ ∀j∈J,gate j (c • v)=0
  refine ⟨by simp [hv.1],?_⟩
  intro j hj
  rw [map_smul,hv.2 j hj,smul_zero]

abbrev Allowed(J:State):= {s:State // Disjoint s J}
theorem common_support(J:State)(v:V):v∈selected J↔
 (∀s b,b≠bit s→v (s,b)=0) ∧
 (∀s b,¬Disjoint s J→v (s,b)=0):=by
 change (chir v=v ∧ ∀j∈J,gate j v=0)↔_
 simp only [chir_support,gate_iff,P_support]
 constructor
 · rintro ⟨A,B⟩
   refine ⟨A,?_⟩
   intro s b hd
   rw [Finset.disjoint_left] at hd
   push_neg at hd
   obtain ⟨j,hs,hj⟩:=hd
   exact B j hj s b hs
 · rintro ⟨A,B⟩
   refine ⟨A,?_⟩
   intro j hj s b hs
   exact B s b (fun H=>Finset.disjoint_left.mp H hs hj)

def extend(J:State)(a:Allowed J→ℂ):V:=fun p=>
 if h:Disjoint p.1 J then if p.2=bit p.1 then a ⟨p.1,h⟩ else 0 else 0
lemma extend_mem(J:State)(a:Allowed J→ℂ):extend J a∈selected J:=by
 rw [common_support]
 constructor
 · intro s b hb
   simp [extend,hb]
 · intro s b h
   simp [extend,h]
def coords(J:State):selected J ≃ₗ[ℂ] (Allowed J→ℂ) where
 toFun v s:=v.val (s.val,bit s.val)
 invFun a:=⟨extend J a,extend_mem J a⟩
 left_inv v:=by
  apply Subtype.ext
  funext ⟨s,b⟩
  have H:=(common_support J v.val).mp v.property
  change extend J (fun t=>v.val (t.val,bit t.val)) (s,b)=v.val (s,b)
  by_cases hs:Disjoint s J
  · by_cases hb:b=bit s
    · subst b;simp [extend,hs]
    · simp [extend,hs,hb,H.1 s b hb]
  · simp [extend,hs,H.2 s b hs]
 right_inv a:=by
  funext s
  simp [extend,s.property]
 map_add' u v:=rfl
 map_smul' c v:=rfl
lemma allowed_card:∀J:State,Fintype.card (Allowed J)=2^(4-J.card):=by decide

theorem actual_dimension(J:State):Module.finrank ℂ (selected J)=2^(4-J.card):=by
 rw [(coords J).finrank_eq,Module.finrank_fintype_fun_eq_card,allowed_card]
theorem full_chiral_dimension:Module.finrank ℂ (selected ∅)=16:=by
 rw [actual_dimension];norm_num
theorem one_direction(J:State)(h:J.card=1):Module.finrank ℂ (selected J)=8:=by
 rw [actual_dimension,h];norm_num
theorem two_directions(J:State)(h:J.card=2):Module.finrank ℂ (selected J)=4:=by
 rw [actual_dimension,h];norm_num
theorem three_directions(J:State)(h:J.card=3):Module.finrank ℂ (selected J)=2:=by
 rw [actual_dimension,h];norm_num
theorem four_directions(J:State)(h:J.card=4):Module.finrank ℂ (selected J)=1:=by
 rw [actual_dimension,h];norm_num
#print axioms actual_dimension
#print axioms common_support
end AdS5CFT4.SUSY.Zarembo
