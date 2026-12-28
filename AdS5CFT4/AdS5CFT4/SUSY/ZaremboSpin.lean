import AdS4CFT3.HopfClifford
/-! Zarembo hep-th/0205160v4 Eq.2.5–2.10 chooses a Spin(10)
oscillator basis for the Euclidean complexified SYM supercharges.
Reuse the independently checked FOUR-oscillator Clifford action from
4/3 as mathematics only; adjoin a fifth oscillator with the actual
graded prefix sign. The ten labels comprise four Euclidean spacetime
and six internal scalar labels, not ten physical spacetime axes. -/
noncomputable section
open AdS4CFT3.HopfClifford
namespace AdS5CFT4.SUSY.Zarembo
abbrev S10:=State×Bool
abbrev V:=S10→ℂ
abbrev EndV:=V→ₗ[ℂ]V
abbrev Axis10:=Axis⊕Bool
def parity(s:State):ℤ:=(-1)^s.card
def occ(b:Bool):ℤ:=if b then -1 else 1
def component(v:V)(b:Bool):Spinor:=fun s=>v (s,b)
def first(a:Axis):EndV where
 toFun v p:=gamma a (component v p.2) p.1
 map_add' u v:=by funext p;change _=_;simp [component,gamma,mul_add]
 map_smul' c v:=by funext p;simp [component,gamma,smul_eq_mul,mul_left_comm,mul_comm]
def last(b:Bool):EndV where
 toFun v p:=(parity p.1:ℂ)*(if b then Complex.I*(occ p.2:ℂ) else 1)*v (p.1,!p.2)
 map_add' u v:=by funext p;simp [mul_add]
 map_smul' c v:=by
  funext p
  change (parity p.1:ℂ)*(if b then Complex.I*(occ p.2:ℂ) else 1)*(c*v (p.1,!p.2))=
    c*((parity p.1:ℂ)*(if b then Complex.I*(occ p.2:ℂ) else 1)*v (p.1,!p.2))
  ring
def G(a:Axis10):EndV:=a.elim first last
lemma parity_sq(s:State):parity s*parity s=1:=by
 unfold parity
 rw [←pow_add,←two_mul,pow_mul]
 norm_num
lemma parity_flip:∀ (j:Slot)(s:State),parity (toggle j s)= -parity s:=by decide

lemma component_first(a:Axis)(v:V)(b:Bool):component (first a v) b=gamma a (component v b):=rfl
lemma first_sq(a:Axis)(v:V):first a (first a v)=v:=by
 funext p
 change gamma a (component (first a v) p.2) p.1=v p
 rw [component_first,gamma_square]
 rcases p with ⟨s,b⟩;rfl
lemma first_anti(a b:Axis)(h:a≠b)(v:V):first a (first b v)= -first b (first a v):=by
 funext p
 change gamma a (component (first b v) p.2) p.1= -gamma b (component (first a v) p.2) p.1
 rw [component_first,component_first,gamma_anticommute a b h]
 rfl
lemma last_sq(b:Bool)(v:V):last b (last b v)=v:=by
 funext ⟨s,t⟩
 have E:((parity s:ℂ))*(parity s:ℂ)=1:=by exact_mod_cast parity_sq s
 cases b <;>cases t <;>
  simp only [last,LinearMap.coe_mk,AddHom.coe_mk,occ,Bool.not_false,Bool.not_true,if_true,if_false,
    Int.cast_neg,Int.cast_one] <;>
  ring_nf <;>simp [←Complex.I_sq,Complex.I_sq,E,pow_two] <;>
  try linear_combination v (s,false)*E
lemma last_anti(b c:Bool)(h:b≠c)(v:V):last b (last c v)= -last c (last b v):=by
 funext ⟨s,t⟩
 cases b <;>cases c <;>cases t <;>
  simp [last,occ] at h ⊢ <;>ring
lemma cross_anti(a:Axis)(b:Bool)(v:V):first a (last b v)= -last b (first a v):=by
 funext ⟨s,t⟩
 change gamma a (component (last b v) t) s= -((parity s:ℂ)*(if b then Complex.I*(occ t:ℂ) else 1)*
   gamma a (component v (!t)) s)
 simp only [gamma,LinearMap.coe_mk,AddHom.coe_mk,component,last]
 rw [parity_flip]
 push_cast
 ring

/-- Genuine ten Euclidean Clifford generators. -/
theorem G_sq(a:Axis10)(v:V):G a (G a v)=v:=by
 cases a with
 | inl a=>exact first_sq a v
 | inr b=>exact last_sq b v
theorem G_anti(a b:Axis10)(h:a≠b)(v:V):G a (G b v)= -G b (G a v):=by
 cases a with
 | inl a=>
  cases b with
  | inl b=>exact first_anti a b (by intro e;apply h;rw [e]) v
  | inr b=>exact cross_anti a b v
 | inr a=>
  cases b with
  | inl b=>
   have e:=cross_anti b a v
   change last a (first b v)= -first b (last a v)
   rw [e,neg_neg]
  | inr b=>exact last_anti a b (by intro e;apply h;rw [e]) v

def X(j:Slot):EndV:=G (.inl (j,false))
def Y(j:Slot):EndV:=G (.inl (j,true))
def P(j:Slot):EndV:=(Complex.I:ℂ) • (X j).comp (Y j)
def P5:EndV:=Complex.I • (last false).comp (last true)
/-- The actual plane involution iΓxΓy is the occupancy sign. -/
theorem P_read(j:Slot)(v:V)(s:State)(b:Bool):
 P j v (s,b)=(occupancy j s:ℂ)*v (s,b):=by
 have T:=bivector_action j (component v b) s
 have A:=gamma_anticommute (j,false) (j,true) (by simp) (component v b)
 change Complex.I* gamma (j,false) (gamma (j,true) (component v b)) s=_
 rw [A,Pi.neg_apply]
 change Complex.I * -(bivector j (component v b) s)=_
 rw [T]
 simp only [component,mul_neg,←mul_assoc,Complex.I_mul_I,neg_mul,neg_neg,one_mul]
theorem P5_read(v:V)(s:State)(b:Bool):P5 v (s,b)=(occ b:ℂ)*v (s,b):=by
 have E:((parity s:ℂ))*(parity s:ℂ)=1:=by exact_mod_cast parity_sq s
 change Complex.I*((parity s:ℂ)*1*((parity s:ℂ)*(Complex.I*(occ (!b):ℂ))*v (s,!(!b))))=
   (occ b:ℂ)*v (s,b)
 cases b <;> simp only [Bool.not_false,Bool.not_true,occ,if_true,if_false,Int.cast_neg,Int.cast_one] <;>
  ring_nf <;> simp [pow_two,E,Complex.I_mul_I]
def chir:EndV:= (P 0).comp ((P 1).comp ((P 2).comp ((P 3).comp P5)))
lemma parity_product:∀ s:State,occupancy 0 s*occupancy 1 s*occupancy 2 s*occupancy 3 s=parity s:=by decide
theorem chir_read(v:V)(s:State)(b:Bool):chir v (s,b)=(parity s:ℂ)*(occ b:ℂ)*v (s,b):=by
 change P 0 (P 1 (P 2 (P 3 (P5 v)))) (s,b)=_
 rw [P_read,P_read,P_read,P_read,P5_read]
 have E:=parity_product s
 push_cast at E
 have F:((occupancy 0 s:ℂ)*(occupancy 1 s:ℂ)*(occupancy 2 s:ℂ)*(occupancy 3 s:ℂ))=(parity s:ℂ):=by
  exact_mod_cast parity_product s
 rw [←F]
 ring

def gate(j:Slot):EndV:=Complex.I • X j+Y j
theorem gate_iff(j:Slot)(v:V):gate j v=0↔P j v=v:=by
 have sq:∀w:V,X j (X j w)=w:=fun w=>G_sq _ w
 constructor
 · intro h
   have H:=congrArg (fun w:V=>X j w) h
   change X j (Complex.I • X j v+Y j v)=X j 0 at H
   rw [map_add,map_zero,map_smul,sq] at H
   have E:=congrArg (fun w:V=>Complex.I • w) H
   change Complex.I • (Complex.I • v+X j (Y j v))=Complex.I • (0:V) at E
   rw [smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,smul_zero] at E
   exact eq_of_sub_eq_zero (by simpa [P,sub_eq_add_neg,add_comm] using E)
 · intro h
   change Complex.I • X j (Y j v)=v at h
   have E:=congrArg (fun w:V=>X j w) h
   rw [map_smul,sq] at E
   have H:=congrArg (fun w:V=>Complex.I • w) E
   rw [smul_smul,Complex.I_mul_I,neg_one_smul] at H
   change Complex.I • X j v+Y j v=0
   rw [←H,neg_add_cancel]

#print axioms G_sq
#print axioms G_anti
#print axioms chir_read
#print axioms gate_iff
end AdS5CFT4.SUSY.Zarembo
