import AdS5CFT4.Localization.LineGlobalIdeal
/-! # Converse classification of maximal mutually local finite central spectra
A maximal compatible set is automatically an additive subgroup.
The integer electric and magnetic lifts have positive generators
k,d dividing N. Write N=k*l=d*m. Orthogonality gives l|d;
maximality forces the pure electric generator (m,0), hence k|m
and d|l. Therefore d=l, with one residue p lifting the generator,
and the resulting (k,0),(p,l) spectrum is the whole set.
The only physics assumed is unscreened electric/magnetic center
charges and their Dirac pairing. The proof works at composite N
without treating ZMod N as a field.
-/
open ZMod
noncomputable section
namespace AdS5CFT4.Localization.LineGlobalClassification
open LineGlobalIdeal
def pairing {N:ℕ}(x y:Charge N):ZMod N:=x.1*y.2-x.2*y.1
def generated(N k l:ℕ)(p a b:ℤ):Charge N:=v N ((k:ℤ)*a+p*b) ((l:ℤ)*b)
def family(N k l:ℕ)(p:ℤ):Set (Charge N):={w | ∃a b:ℤ,w=generated N k l p a b}
def isLocal {N:ℕ}(s:Set (Charge N)):Prop:=∀v∈s,∀w∈s,pairing v w=0
def maximalLocal {N:ℕ}(s:Set (Charge N)):Prop:=
  isLocal s ∧ ∀v:Charge N,(∀w∈s,pairing w v=0)→v∈s
theorem subsetMax {N:ℕ}(s:Set (Charge N)):maximalLocal s↔isLocal s∧∀t:Set (Charge N),isLocal t→s⊆t→s=t:=by
  constructor
  · rintro ⟨L,M⟩;refine ⟨L,?_⟩
    intro t T S;apply Set.Subset.antisymm S
    intro v V;apply M v;intro w W;exact T w (S W) v V
  · rintro ⟨L,M⟩;refine ⟨L,?_⟩
    intro v H
    have I:isLocal (insert v s):=by
      intro x X y Y
      rcases Set.mem_insert_iff.mp X with rfl|Xs
      · rcases Set.mem_insert_iff.mp Y with rfl|Ys
        · unfold pairing;ring
        · have A:=H y Ys;unfold pairing at *;linear_combination -A
      · rcases Set.mem_insert_iff.mp Y with rfl|Ys
        · exact H x Xs
        · exact L x Xs y Ys
    have E:=M (insert v s) I (Set.subset_insert _ _)
    rw [E];simp
def groupOf {N:ℕ}(s:Set (Charge N))(H:maximalLocal s):AddSubgroup (Charge N) where
  carrier:=s
  zero_mem':=H.2 0 (fun w W ↦by simp [pairing])
  add_mem':=by
    intro a b A B;apply H.2;intro w W
    have P:=H.1 w W a A
    have Q:=H.1 w W b B
    unfold pairing at *
    simp only [Prod.fst_add,Prod.snd_add]
    linear_combination P+Q
  neg_mem':=by
    intro a A;apply H.2;intro w W
    have P:=H.1 w W a A
    unfold pairing at *
    simp only [Prod.fst_neg,Prod.snd_neg]
    linear_combination -P
theorem natDvd {N x:ℕ}(H:(x:ZMod N)=0):N∣x:=by
  have E:(((x:ℤ):ZMod N))=0:=by exact_mod_cast H
  exact Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp E)
theorem pair_family {N k l:ℕ}(D:N=k*l)(K:0 < k)(L:0 < l)(p:ℤ)(w:Charge N):
    w∈family N k l p↔pairing (e N k) w=0 ∧ pairing (v N p l) w=0:=by
  subst N
  have E:LineGlobalComposite.gen k l p 1 0=e (k*l) k:=by ext <;>simp [LineGlobalComposite.gen,e]
  have F:LineGlobalComposite.gen k l p 0 1=v (k*l) p l:=by ext <;>simp [LineGlobalComposite.gen,v]
  have G:=LineGlobalComposite.annihilator K L p w
  rw [E,F] at G
  exact G
theorem generated_in {N:ℕ}(S:AddSubgroup (Charge N))(k l:ℕ)(p a b:ℤ)
    (E:e N k∈S)(M:v N p l∈S):generated N k l p a b∈S:=by
  have H:=S.add_mem (S.zsmul_mem E a) (S.zsmul_mem M b)
  have K:generated N k l p a b=a•e N k+b•v N p l:=by
    ext <;>simp [generated,e,v,zsmul_eq_mul] <;>ring
  rw [K];exact H
theorem classify_subgroup {N:ℕ}(H:0 < N)(S:AddSubgroup (Charge N))
    (Q:∀x:Charge N,x∈S↔∀y∈S,pairing y x=0):
    ∃k l:ℕ,∃p:ℤ,0 < k ∧ 0 < l ∧ N=k*l ∧ (S:Set (Charge N))=family N k l p:=by
  obtain ⟨k,K,KN,E⟩:=electric_divisor H S
  obtain ⟨l,NL⟩:=KN
  have L:0 < l:=by by_contra! Z;have := Nat.eq_zero_of_le_zero Z;rw [this,mul_zero] at NL;omega
  obtain ⟨d,D,DN,M⟩:=magnetic_divisor H S
  obtain ⟨m,NM⟩:=DN
  have J:0 < m:=by by_contra! Z;have := Nat.eq_zero_of_le_zero Z;rw [this,mul_zero] at NM;omega
  have EK:e N k∈S:=(E k).2 (dvd_refl _)
  obtain ⟨p,PD⟩:=(M d).2 (dvd_refl _)
  have Dk:((k*d:ℕ):ZMod N)=0:=by
    have A:pairing (e N k) (v N p d)=0:=(Q _).1 PD _ EK
    simpa [pairing,e,v,Nat.cast_mul] using A
  have LD:l∣d:=by
    have A:=natDvd Dk
    rw [NL] at A
    exact (mul_dvd_mul_iff_left K.ne').mp A
  have EM:e N m∈S:=by
    apply (Q _).2;intro w W
    let x:ℤ:=ZMod.cast w.1
    let y:ℤ:=ZMod.cast w.2
    have X:(x:ZMod N)=w.1:=ZMod.intCast_zmod_cast _
    have Y:(y:ZMod N)=w.2:=ZMod.intCast_zmod_cast _
    have W':v N x y=w:=Prod.ext X Y
    have D':(d:ℤ)∣y:=(M y).1 ⟨x,by rw [W'];exact W⟩
    obtain ⟨b,YB⟩:=D'
    have U:((d:ZMod N)*(m:ZMod N))=0:=by rw [←Nat.cast_mul,←NM,ZMod.natCast_self]
    rw [←W',pairing,v,e,YB]
    push_cast
    linear_combination -((b:ℤ):ZMod N)*U
  have KM:k∣m:=Int.natCast_dvd_natCast.mp ((E m).1 EM)
  obtain ⟨a,MA⟩:=KM
  have KL:k*(d*a)=k*l:=by calc
    _=d*(k*a):=by ring
    _=d*m:=by rw [MA]
    _=N:=NM.symm
    _=k*l:=NL
  have DL:d∣l:=⟨a,(mul_left_cancel₀ K.ne' KL).symm⟩
  have DE:d=l:=Nat.dvd_antisymm DL LD
  have PL:v N p l∈S:=by simpa [DE] using PD
  refine ⟨k,l,p,K,L,NL,?_⟩
  ext w;constructor
  · intro W
    have A:pairing (e N k) w=0:=(Q w).1 W _ EK
    have B:pairing (v N p l) w=0:=(Q w).1 W _ PL
    exact (pair_family NL K L p w).2 ⟨A,B⟩
  · rintro ⟨a,b,rfl⟩
    exact generated_in S k l p a b EK PL
theorem classify {N:ℕ}(H:0 < N)(s:Set (Charge N))(Q:maximalLocal s):
    ∃k l:ℕ,∃p:ℤ,0 < k ∧ 0 < l ∧ N=k*l ∧ s=family N k l p:=by
  have A:∀x:Charge N,x∈groupOf s Q↔∀y∈groupOf s Q,pairing y x=0:=by
    intro x;constructor
    · intro X y Y;exact Q.1 y Y x X
    · exact Q.2 x
  exact classify_subgroup H (groupOf s Q) A
#print axioms subsetMax
#print axioms classify
end AdS5CFT4.Localization.LineGlobalClassification
