import AdS5CFT4.SUSY.D5WilsonCoefficient
/-! Solve the source KSE algebraic coefficient constraints
(2.10)-(2.11) explicitly. The Weyl bit is fixed by the three
harmonic-sign bits, and source Pauli recurrences leave two
complex amplitudes per harmonic degeneracy label. Imposing
the common F1/D5 Q projection leaves exactly one, not an
assumed rank from multiplying numbers of projections.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.D5Wilson

abbrev support(m n l g:Bool):Prop:=g= !(Bool.xor (Bool.xor m n) l)
def amp(a b:ℂ)(m n l t g:Bool):ℂ:=
 if support m n l g then
   (if l then yPhase g else 1)*(if m && t then -1 else 1)*(if m=t then a else b)
 else 0
def seed(a b:ℂ):V:=fun r=>amp a b (r 0) (r 1) (r 2) (r 3) (r 4)
lemma seed_eval(a b:ℂ)(m n l t g:Bool):seed a b (bit5 m n l t g)=amp a b m n l t g:=by
 simp [seed,bit5]
def plusRef:Bits:=bit5 false false false false true
def minusRef:Bits:=bit5 false false false true true
lemma read_plus(a b:ℂ):seed a b plusRef=a:=by simp [plusRef,seed_eval,amp,support]
lemma read_minus(a b:ℂ):seed a b minusRef=b:=by simp [minusRef,seed_eval,amp,support]

theorem seed_admissible(a d:ℂ):admissible (seed a d):=by
 refine ⟨?_,?_,?_,?_⟩
 all_goals
  ext b
  rw [←bit5_eta b]
  simp only [S1_eval,S2_eval,S3_eval,W_eval,seed_eval]
  generalize b 0=m;generalize b 1=n;generalize b 2=l;generalize b 3=t;generalize b 4=g
  cases m<;>cases n<;>cases l<;>cases t<;>cases g<;>
   simp [amp,support,sign,yPhase,Complex.I_mul_I] <;>ring_nf <;>simp [pow_two,Complex.I_mul_I]
lemma seed_Q(a d:ℂ):Q (seed a d)=seed a (-d):=by
 ext b
 rw [←bit5_eta b,Q_eval]
 simp only [seed_eval]
 generalize b 0=m;generalize b 1=n;generalize b 2=l;generalize b 3=t;generalize b 4=g
 cases m<;>cases n<;>cases l<;>cases t<;>cases g<;>simp [amp,support,sign,yPhase,Complex.I_mul_I]

lemma off_support(v:V)(H:admissible v)(m n l t g:Bool)(h:¬support m n l g):
 v (bit5 m n l t g)=0:=by
 have E:=congrFun H.2.2.2 (bit5 m n l t g)
 rw [W_eval] at E
 cases m<;>cases n<;>cases l<;>cases t<;>cases g<;>simp [support] at h<;>
 simp [sign] at E <;>linear_combination -E/2
lemma redS1(v:V)(H:admissible v)(n t g:Bool):
 v (bit5 true n false t g)=(if t then (-1:ℂ) else 1)*v (bit5 false n false (!t) (!g)):=by
 have E:=congrFun H.1 (bit5 true n false t g)
 rw [S1_eval] at E
 have F:yPhase true*sign false*yPhase t=(if t then (-1:ℂ) else 1):=by
  cases t<;>norm_num [yPhase,sign,Complex.I_mul_I]
 rw [F] at E
 exact E.symm
lemma redS2(v:V)(H:admissible v)(m t g:Bool):
 v (bit5 m true false t g)=v (bit5 m false false t (!g)):=by
 have E:=congrFun H.2.1 (bit5 m true false t g)
 rw [S2_eval] at E
 simpa [sign] using E.symm
lemma redS3(v:V)(H:admissible v)(m n t g:Bool):
 v (bit5 m n true t g)=yPhase g*v (bit5 m n false t (!g)):=by
 have E:=congrFun H.2.2.1 (bit5 m n true t g)
 rw [S3_eval] at E
 exact E.symm

theorem actual_seed_complete(v:V)(H:admissible v):
 v=seed (v plusRef) (v minusRef):=by
 ext b
 rw [←bit5_eta b,seed_eval]
 generalize b 0=m;generalize b 1=n;generalize b 2=l;generalize b 3=t;generalize b 4=g
 cases m<;>cases n<;>cases l<;>cases t<;>cases g<;>
 simp [amp,support,sign,yPhase,Complex.I_mul_I,off_support v H,redS1 v H,redS2 v H,redS3 v H,
  plusRef,minusRef] <;>try ring_nf<;>simp [pow_two,Complex.I_mul_I]
theorem allowed_seed_iff(v:V):admissible v↔∃a b:ℂ,v=seed a b:=by
 constructor
 · intro H;exact ⟨v plusRef,v minusRef,actual_seed_complete v H⟩
 · rintro ⟨a,b,rfl⟩;exact seed_admissible a b
theorem preserved_seed_iff(v:V):admissible v∧Q v=v↔∃a:ℂ,v=seed a 0:=by
 constructor
 · rintro ⟨H,hQ⟩
   rcases (allowed_seed_iff v).mp H with ⟨a,b,rfl⟩
   rw [seed_Q] at hQ
   have E:=congrFun hQ minusRef
   rw [read_minus,read_minus] at E
   have Z:b=0:=by linear_combination -E/2
   exact ⟨a,by rw [Z]⟩
 · rintro ⟨a,rfl⟩
   exact ⟨seed_admissible a 0,by rw [seed_Q,neg_zero]⟩

def allowedSpace:Submodule ℂ V where
 carrier:={v|admissible v}
 zero_mem':=by simp [admissible]
 add_mem':=by
  intro a b ha hb
  have ha':admissible a:=ha
  have hb':admissible b:=hb
  change admissible (a+b)
  simp [admissible,map_add,ha'.1,hb'.1,ha'.2.1,hb'.2.1,ha'.2.2.1,hb'.2.2.1,ha'.2.2.2,hb'.2.2.2]
 smul_mem':=by
  intro r a ha
  have h:admissible a:=ha
  change admissible (r • a)
  simp [admissible,map_smul,h.1,h.2.1,h.2.2.1,h.2.2.2]
def preserveSpace:Submodule ℂ V where
 carrier:={v|admissible v∧Q v=v}
 zero_mem':=by simp [admissible]
 add_mem':=by
  intro a b ha hb
  have ha':admissible a∧Q a=a:=ha
  have hb':admissible b∧Q b=b:=hb
  change admissible (a+b)∧Q (a+b)=a+b
  exact ⟨allowedSpace.add_mem ha'.1 hb'.1,by rw [map_add,ha'.2,hb'.2]⟩
 smul_mem':=by
  intro r a ha
  have h:admissible a∧Q a=a:=ha
  change admissible (r • a)∧Q (r • a)=r • a
  exact ⟨allowedSpace.smul_mem r h.1,by rw [map_smul,h.2]⟩
def allowedEquiv:(ℂ × ℂ) ≃ₗ[ℂ] allowedSpace where
 toFun p:=⟨seed p.1 p.2,by change admissible (seed p.1 p.2);exact seed_admissible _ _⟩
 invFun v:=(v.val plusRef,v.val minusRef)
 left_inv:=by
  intro p;apply Prod.ext
  · exact read_plus p.1 p.2
  · exact read_minus p.1 p.2
 right_inv:=by
  intro v;apply Subtype.ext
  exact (actual_seed_complete v.val v.property).symm
 map_add':=by
  intro a b;apply Subtype.ext;ext r
  change seed (a.1+b.1) (a.2+b.2) r=seed a.1 a.2 r+seed b.1 b.2 r
  rw [←bit5_eta r,seed_eval,seed_eval,seed_eval]
  unfold amp;split_ifs<;>ring
 map_smul':=by
  intro a b;apply Subtype.ext;ext r
  change seed (a*b.1) (a*b.2) r=a*seed b.1 b.2 r
  rw [←bit5_eta r,seed_eval,seed_eval]
  unfold amp;split_ifs<;>ring
theorem two_complex_per_mode:Module.finrank ℂ allowedSpace=2:=by
 rw [←LinearEquiv.finrank_eq allowedEquiv,Module.finrank_prod,Module.finrank_self]

def preserveEquiv:ℂ ≃ₗ[ℂ] preserveSpace where
 toFun a:=⟨seed a 0,by change admissible (seed a 0)∧Q (seed a 0)=seed a 0; exact (preserved_seed_iff _).mpr ⟨a,rfl⟩⟩
 invFun v:=v.val plusRef
 left_inv:=by intro a;exact read_plus a 0
 right_inv:=by
  intro v;apply Subtype.ext
  rcases (preserved_seed_iff v.val).mp v.property with ⟨a,E⟩
  change seed (v.val plusRef) 0=v.val
  rw [E,read_plus]
 map_add':=by
  intro a b;apply Subtype.ext
  ext r
  change seed (a+b) 0 r=seed a 0 r+seed b 0 r
  rw [←bit5_eta r,seed_eval,seed_eval,seed_eval]
  unfold amp;split_ifs<;>ring
 map_smul':=by
  intro a b;apply Subtype.ext
  ext r
  change seed (a*b) 0 r=a*seed b 0 r
  rw [←bit5_eta r,seed_eval,seed_eval]
  unfold amp;split_ifs<;>ring
theorem one_complex_per_mode:Module.finrank ℂ preserveSpace=1:=by
 rw [←LinearEquiv.finrank_eq preserveEquiv,Module.finrank_self]

#print axioms seed_admissible
#print axioms actual_seed_complete
#print axioms preserved_seed_iff
#print axioms two_complex_per_mode
#print axioms one_complex_per_mode
end AdS5CFT4.SUSY.D5Wilson
