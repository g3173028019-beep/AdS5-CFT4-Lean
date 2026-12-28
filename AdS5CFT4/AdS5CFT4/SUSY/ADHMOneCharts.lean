import AdS5CFT4.SUSY.ADHMOneMoment
/-! The actual stable complex quotient charts of k=1 ADHM:
on I_k≠0 normalize I_k=1. Remaining N−1 coordinates z,
w are independent; J_k is fixed by the literal complex
moment relation. Centre B1,B2 separate. This constructs
chart representatives and their exact gauge orbit relation,
not an assumed T*CP identification by counting.
-/
noncomputable section
open Finset
namespace AdS5CFT4.SUSY.ADHMOne
variable {N:ℕ}
lemma data_ext{d e:Data N}(h1:d.B1=e.B1)(h2:d.B2=e.B2)(hi:d.I=e.I)(hj:d.J=e.J):d=e:=by
 cases d;cases e;simp_all
def normalized(k:Fin N)(d:Data N):Data N:=scale (d.I k)⁻¹ d
lemma normalized_entry(k:Fin N)(d:Data N)(h:d.I k≠0):(normalized k d).I k=1:=by
 simp [normalized,scale,h]
lemma normalized_complex(k:Fin N)(d:Data N)(h:d.I k≠0)(c:cLevel d):cLevel (normalized k d):=by
 unfold cLevel normalized
 rw [pairing_scale _ (inv_ne_zero h)]
 exact c
lemma normalized_fixed(k:Fin N)(d:Data N)(h:d.I k=1):normalized k d=d:=by
 rw [normalized,h,inv_one,actual_scale_one]
theorem normalize_orbit(k:Fin N)(d:Data N)(h:d.I k≠0)(g:ℂ)(hg:g≠0):
 normalized k (scale g d)=normalized k d:=by
 unfold normalized
 rw [actual_scale_comp]
 congr 1
 change (g*d.I k)⁻¹*g=(d.I k)⁻¹
 field_simp [hg,h]
theorem normalize_complete(k:Fin N)(d e:Data N)(hd:d.I k≠0)(he:e.I k≠0):
 normalized k d=normalized k e↔∃g:ℂ,g≠0∧e=scale g d:=by
 constructor
 · intro H
   refine ⟨e.I k/(d.I k),div_ne_zero he hd,?_⟩
   have E:=congrArg (scale (e.I k)) H
   rw [normalized,normalized,actual_scale_comp,actual_scale_comp,
      mul_inv_cancel₀ he,actual_scale_one] at E
   simpa only [div_eq_mul_inv] using E.symm
 · rintro ⟨g,hg,rfl⟩
   exact (normalize_orbit k d hd g hg).symm
def eraseSlot(k:Fin N)(v:Fin N→ℂ):Fin N→ℂ:=fun j=>if j=k then 0 else v j
lemma omit_at(k:Fin N)(v:Fin N→ℂ):eraseSlot k v k=0:=by simp [eraseSlot]
lemma pairing_omit(k:Fin N)(I J:Fin N→ℂ):
 pairing (eraseSlot k I) (eraseSlot k J)=pairing I J-I k*J k:=by
 unfold pairing
 have H:∑j∈univ.erase k,eraseSlot k I j*eraseSlot k J j=∑j∈univ.erase k,I j*J j:=by
  apply Finset.sum_congr rfl
  intro j hj
  simp [eraseSlot,(Finset.mem_erase.mp hj).1]
 have E:=Finset.sum_erase_add Finset.univ (fun j=>eraseSlot k I j*eraseSlot k J j) (Finset.mem_univ k)
 have F:=Finset.sum_erase_add Finset.univ (fun j=>I j*J j) (Finset.mem_univ k)
 rw [←E,←F,H,omit_at,omit_at,zero_mul,add_zero]
 ring
structure Chart(k:Fin N) where
 B1:ℂ
 B2:ℂ
 z:Fin N→ℂ
 w:Fin N→ℂ
 zk:z k=0
 wk:w k=0
def embed{k:Fin N}(c:Chart k):Data N:=
 ⟨c.B1,c.B2,(fun i=>if i=k then 1 else c.z i),(fun i=>if i=k then -pairing c.z c.w else c.w i)⟩
lemma embed_i{k:Fin N}(c:Chart k):(embed c).I k=1:=by simp [embed]
lemma embed_j{k:Fin N}(c:Chart k):(embed c).J k= -pairing c.z c.w:=by simp [embed]
lemma embed_omit{k:Fin N}(c:Chart k):
 eraseSlot k (embed c).I=c.z ∧ eraseSlot k (embed c).J=c.w:=by
 constructor <;>funext j <;>by_cases h:j=k <;>simp [eraseSlot,embed,h,c.zk,c.wk]
theorem embed_complex{k:Fin N}(c:Chart k):cLevel (embed c):=by
 unfold cLevel
 have E:=pairing_omit k (embed c).I (embed c).J
 rw [(embed_omit c).1,(embed_omit c).2,embed_i,embed_j] at E
 linear_combination -E
abbrev Slice(k:Fin N):= {d:Data N//d.I k=1 ∧ cLevel d}
def decode(k:Fin N)(d:Slice k):Chart k:=
 ⟨d.val.B1,d.val.B2,eraseSlot k d.val.I,eraseSlot k d.val.J,omit_at _ _,omit_at _ _⟩
theorem chart_J_read(k:Fin N)(d:Slice k):
 d.val.J k= -pairing (eraseSlot k d.val.I) (eraseSlot k d.val.J):=by
 have E:=pairing_omit k d.val.I d.val.J
 have C:pairing d.val.I d.val.J=0:=d.property.2
 rw [C,d.property.1,one_mul,zero_sub] at E
 exact neg_eq_iff_eq_neg.mp E.symm
theorem decode_embed(k:Fin N)(d:Slice k):embed (decode k d)=d.val:=by
 apply data_ext
 · rfl
 · rfl
 · funext j;by_cases h:j=k <;>simp [embed,decode,eraseSlot,h,d.property.1]
 · funext j;by_cases h:j=k <;>simp [embed,decode,eraseSlot,h,chart_J_read k d]
lemma chart_ext{k:Fin N}{a b:Chart k}(h1:a.B1=b.B1)(h2:a.B2=b.B2)(hz:a.z=b.z)(hw:a.w=b.w):a=b:=by
 cases a;cases b;simp_all
def chartEquiv(k:Fin N):Slice k≃Chart k where
 toFun:=decode k
 invFun c:=⟨embed c,embed_i c,embed_complex c⟩
 left_inv d:=Subtype.ext (decode_embed k d)
 right_inv c:=chart_ext rfl rfl (embed_omit c).1 (embed_omit c).2
#print axioms normalize_complete
#print axioms embed_complex
#print axioms chartEquiv
end AdS5CFT4.SUSY.ADHMOne
