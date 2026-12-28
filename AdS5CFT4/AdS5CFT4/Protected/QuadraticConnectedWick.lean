import Mathlib
noncomputable section
namespace AdS5CFT4.Protected.QuadraticConnectedWick
open Finset
open scoped Classical
variable {V : Type*}
def Full (s : Equiv.Perm V) : Prop := ∀ v w, ∃ k : ℕ, (s^k) v = w
/-- Actual partner of each of the two separately labelled scalar slots. -/
def partner (s : Equiv.Perm V) (b : V → Bool) (x : V × Bool) : V × Bool :=
 if x.2 = b x.1 then (s x.1, !(b (s x.1))) else (s⁻¹ x.1,b (s⁻¹ x.1))
@[simp] theorem outgoing (s : Equiv.Perm V) (b : V → Bool) (v : V) :
 partner s b (v,b v) = (s v, !(b (s v))) := by simp [partner]
@[simp] theorem incoming (s : Equiv.Perm V) (b : V → Bool) (v : V) :
 partner s b (v,!(b v)) = (s⁻¹ v,b (s⁻¹ v)) := by simp [partner, Bool.not_ne_self]
lemma other_bit (a b : Bool) (h : a ≠ b) : a = !b := by cases a <;> cases b <;> simp_all

theorem actual_matching (s : Equiv.Perm V) (b : V → Bool) :
 Function.Involutive (partner s b) := by
 rintro ⟨v,i⟩
 by_cases E : i=b v
 · subst i; simp
 · rw [other_bit i (b v) E];simp
lemma full_moved [Nontrivial V] (s : Equiv.Perm V) (H : Full s) (v : V) : s v ≠ v := by
 intro J
 have K : ∀ k : ℕ, (s^k) v=v := by
  intro k;induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,J]
 obtain ⟨w,hw⟩:=exists_ne v
 obtain ⟨k,hk⟩:=H v w
 exact hw (hk.symm.trans (K k))
theorem actual_no_self [Nontrivial V] (s : Equiv.Perm V) (H : Full s) (b : V → Bool) (x : V×Bool) :
 (partner s b x).1 ≠ x.1 := by
 rcases x with ⟨v,i⟩
 by_cases E:i=b v
 · subst i;simpa using full_moved s H v
 · rw [other_bit i (b v) E,incoming]
   intro J
   have K:=congrArg s J
   exact full_moved s H v (by simpa using K.symm)
lemma aligned_next {s t : Equiv.Perm V} {a b : V → Bool}
 (H : partner s a=partner t b) {v : V} (J : a v=b v) : s v=t v ∧ a (s v)=b (s v) := by
 have E:(s v,!(a (s v)))=(t v,!(b (t v))) := by
  have K:=congrFun H (v,a v)
  rw [outgoing,J,outgoing] at K
  exact K
 have F:s v=t v:=congrArg Prod.fst E
 have G: Bool.not (a (s v)) = Bool.not (b (t v)):=congrArg Prod.snd E
 rw [←F] at G
 refine ⟨F,?_⟩
 have K:=congrArg Bool.not G
 simpa using K

theorem actual_rooted_unique {s t : Equiv.Perm V} {a b : V→Bool} (v : V)
 (HS:Full s) (H:partner s a=partner t b) (J:a v=b v) : s=t ∧ a=b := by
 have T : ∀ k : ℕ,a ((s^k) v)=b ((s^k) v) := by
  intro k;induction k with
  | zero => simpa using J
  | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply];exact (aligned_next H ih).2
 have B : ∀ w,a w=b w := by
  intro w;obtain ⟨k,hk⟩:=HS v w
  simpa only [hk] using T k
 exact ⟨Equiv.ext fun w => (aligned_next H (B w)).1,funext B⟩

abbrev Cycle (n:ℕ) := {s:Equiv.Perm (Fin (n+2)) // Full s}
abbrev Encoding (n:ℕ) := Cycle n × (Fin (n+1)→Bool)
def encoded {n:ℕ} (e:Encoding n) := partner e.1.1 (Fin.cons false e.2)
theorem actual_distinct_encodings (n:ℕ) : Function.Injective (@encoded n) := by
 rintro ⟨s,a⟩ ⟨t,b⟩ H
 obtain ⟨S,B⟩:=actual_rooted_unique (0:Fin (n+2)) s.2 H (by simp [encoded])
 apply Prod.ext
 · exact Subtype.ext S
 · funext i;have E:=congrFun B i.succ;simpa using E

section Color
variable [Fintype V] [DecidableEq V] {C:Type*}[Fintype C][DecidableEq C]
def Good (s:Equiv.Perm V) (u:V→C) : Prop := ∀ v,u v=u (s v)
def colorEquiv (s:Equiv.Perm V) (H:Full s) (r:V) : {u:V→C // Good s u} ≃ C where
 toFun u := u.1 r
 invFun c := ⟨fun _=>c,fun _=>rfl⟩
 left_inv u := by
  apply Subtype.ext;funext v
  obtain ⟨k,hk⟩:=H r v
  have T:∀ j:ℕ,u.1 r=u.1 ((s^j) r):=by
   intro j;induction j with
   | zero => simp
   | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply];exact ih.trans (u.2 _)
  simpa only [hk] using T k
 right_inv _:=rfl

def edge (g:V→V→ℂ) (u:V→C) (v w:V) := if u v=u w then g v w else 0
lemma fixed_color_product (s:Equiv.Perm V) (g:V→V→ℂ) (u:V→C) :
 (∏v,edge g u v (s v))=if Good s u then ∏v,g v (s v) else 0 := by
 by_cases H:Good s u
 · rw [if_pos H];apply prod_congr rfl;intro v _;simp [edge,H v]
 · rw [if_neg H]
   unfold Good at H;push_neg at H;obtain ⟨v,hv⟩:=H
   exact Finset.prod_eq_zero (mem_univ v) (by simp [edge,hv])
/-- Edges read from the actual half-leg partner: outgoing labels list each pair once. -/
def measured (s:Equiv.Perm V)(b:V→Bool)(g:V→V→ℂ) : ℂ :=
 ∑u:V→C,∏v,edge g u v (partner s b (v,b v)).1

theorem actual_color (s:Equiv.Perm V)(H:Full s)(r:V)(b:V→Bool)(g:V→V→ℂ) :
 measured (C:=C) s b g=(Fintype.card C:ℂ)*∏v,g v (s v) := by
 unfold measured
 simp_rw [outgoing,fixed_color_product]
 have HC := Fintype.card_congr (colorEquiv (C:=C) s H r)
 have K:(univ.filter (Good (C:=C) s)).card=Fintype.card C:=by simpa [Fintype.card_subtype] using HC
 rw [←sum_filter,sum_const,K]
 simp [nsmul_eq_mul]

end Color
section Sum
variable {C:Type*}[Fintype C][DecidableEq C]
def connected (n:ℕ)(g:Fin (n+2)→Fin (n+2)→ℂ):ℂ :=
 ∑s:Cycle n,∑ b:Fin (n+1)→Bool,measured (C:=C) s.1 (Fin.cons false b) g

theorem actual_connected (n:ℕ)(g:Fin (n+2)→Fin (n+2)→ℂ):
 connected (C:=C) n g=2^(n+1)*(Fintype.card C:ℂ)*(∑s:Cycle n,∏v,g v (s.1 v)):=by
 unfold connected
 have E(s:Cycle n)(b:Fin (n+1)→Bool):measured (C:=C) s.1 (Fin.cons false b) g=(Fintype.card C:ℂ)*∏v,g v (s.1 v):=actual_color s.1 s.2 0 _ _
 simp only [E,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
 rw [mul_sum]
 apply sum_congr rfl;intro s _;ring
end Sum
/-- Exact unit external two-point normalization: m=n+2, color d=N²−1. -/
theorem unit_prefactor (d:ℝ)(hd:0<d)(n:ℕ):
 d*2^(n+1)/(Real.sqrt (2*d))^(n+2)=(2/Real.sqrt (2*d))^n := by
 have H:0<Real.sqrt (2*d):=Real.sqrt_pos.2 (by positivity)
 rw [pow_succ (2:ℝ) n,pow_add (Real.sqrt (2*d)) n 2,div_pow]
 have S:(Real.sqrt (2*d))^2=2*d:=Real.sq_sqrt (by positivity)
 rw [S]
 field_simp [hd.ne',H.ne'] <;> ring
#print axioms actual_matching
#print axioms actual_no_self
#print axioms actual_distinct_encodings
#print axioms actual_color
#print axioms actual_connected
#print axioms unit_prefactor
end AdS5CFT4.Protected.QuadraticConnectedWick
