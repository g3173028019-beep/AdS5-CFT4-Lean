import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic
/-! # All specified SU(N)/Z_k discrete-theta line subgroups are Lagrangian
For N=k*l>0 their integer generators are (k,0),(p,l), with p
defined modulo k; the central electric and magnetic screening
prescription is the physical input (Aharony--Seiberg--Tachikawa).
We prove an exact annihilator characterization for every composite N:
the line spectrum equals its own Dirac orthogonal complement.
No prime-field vector-space argument is used. -/
open ZMod
namespace AdS5CFT4.Localization.LineGlobalComposite
abbrev Charge(k l:ℕ):=ZMod (k*l)×ZMod (k*l)
def gen(k l:ℕ)(p a b:ℤ):Charge k l:=(((k:ℤ)*a+p*b:ℤ),((l:ℤ)*b:ℤ))
def L(k l:ℕ)(p:ℤ):Set (Charge k l):={v | ∃a b:ℤ,v=gen k l p a b}
def pair {k l:ℕ}(v w:Charge k l):ZMod (k*l):=v.1*w.2-v.2*w.1
theorem mutually_local(k l:ℕ)(p a b c d:ℤ):pair (gen k l p a b) (gen k l p c d)=0:=by
  unfold pair gen
  have E:((k:ZMod (k*l))*(l:ZMod (k*l)))=0:=by rw [←Nat.cast_mul,ZMod.natCast_self]
  push_cast
  linear_combination ((a:ZMod (k*l))*(d:ZMod (k*l))-(b:ZMod (k*l))*(c:ZMod (k*l)))*E
theorem additive(k l:ℕ)(p:ℤ){v w:Charge k l}(V:v∈L k l p)(W:w∈L k l p):v+w∈L k l p:=by
  rcases V with ⟨a,b,rfl⟩;rcases W with ⟨c,d,rfl⟩
  refine ⟨a+c,b+d,?_⟩;ext <;>simp [gen] <;>ring
theorem negation(k l:ℕ)(p:ℤ){v:Charge k l}(V:v∈L k l p):-v∈L k l p:=by
  rcases V with ⟨a,b,rfl⟩;refine ⟨-a,-b,?_⟩;ext <;>simp [gen] <;>ring
theorem contains_zero(k l:ℕ)(p:ℤ):(0:Charge k l)∈L k l p:=by exact ⟨0,0,by ext <;> simp [gen]⟩
theorem annihilator {k l:ℕ}(K:0 < k)(H:0 < l)(p:ℤ)(v:Charge k l):
    v∈L k l p↔pair (gen k l p 1 0) v=0 ∧ pair (gen k l p 0 1) v=0:=by
  constructor
  · rintro ⟨a,b,rfl⟩;exact ⟨mutually_local _ _ _ _ _ _ _,mutually_local _ _ _ _ _ _ _⟩
  · rintro ⟨A,B⟩
    let x:ℤ:=ZMod.cast v.1
    let y:ℤ:=ZMod.cast v.2
    have X:(x:ZMod (k*l))=v.1:=ZMod.intCast_zmod_cast _
    have Y:(y:ZMod (k*l))=v.2:=ZMod.intCast_zmod_cast _
    have P:k≠0:=K.ne'
    have Q:l≠0:=H.ne'
    have k0:(k:ℤ)≠0:=by exact_mod_cast P
    have l0:(l:ℤ)≠0:=by exact_mod_cast Q
    have D:(((k:ℤ)*y:ℤ):ZMod (k*l))=0:=by
      push_cast;rw [Y];simpa [pair,gen] using A
    have E:((k:ℤ)*(l:ℤ))∣(k:ℤ)*y:=by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp D
    have F:(l:ℤ)∣y:=(mul_dvd_mul_iff_left k0).mp E
    rcases F with ⟨b,F⟩
    have D2:((p*y-(l:ℤ)*x:ℤ):ZMod (k*l))=0:=by
      push_cast;rw [X,Y];simpa [pair,gen] using B
    have G:((l:ℤ)*(k:ℤ))∣(l:ℤ)*(p*b-x):=by
      have I:((k*l:ℕ):ℤ)∣p*y-(l:ℤ)*x:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp D2
      rw [F,show p*((l:ℤ)*b)-(l:ℤ)*x=(l:ℤ)*(p*b-x) by ring,Nat.cast_mul,mul_comm (k:ℤ)] at I
      exact I
    rcases (mul_dvd_mul_iff_left l0).mp G with ⟨a,J⟩
    refine ⟨-a,b,?_⟩
    apply Prod.ext
    · change v.1=(((k:ℤ)*(-a)+p*b:ℤ):ZMod (k*l))
      rw [←X,show x=(k:ℤ)*(-a)+p*b by linarith only [J]]
    · change v.2=(((l:ℤ)*b:ℤ):ZMod (k*l))
      rw [←Y,F]
theorem lagrangian {k l:ℕ}(K:0 < k)(H:0 < l)(p:ℤ)(v:Charge k l):
    v∈L k l p↔∀w∈L k l p,pair w v=0:=by
  constructor
  · rintro ⟨a,b,rfl⟩ w ⟨c,d,rfl⟩;exact mutually_local _ _ _ _ _ _ _
  · intro E;apply (annihilator K H p v).2
    exact ⟨E _ ⟨1,0,rfl⟩,E _ ⟨0,1,rfl⟩⟩
theorem theta_period(k l:ℕ)(p:ℤ):L k l (p+k)=L k l p:=by
  ext v;constructor
  · rintro ⟨a,b,rfl⟩
    refine ⟨a+b,b,?_⟩;ext <;>simp [gen] <;>ring
  · rintro ⟨a,b,rfl⟩
    refine ⟨a-b,b,?_⟩;ext <;>simp [gen] <;>ring
def T {k l:ℕ}(v:Charge k l):Charge k l:=(v.1+v.2,v.2)
theorem theta_T(k l:ℕ)(p:ℤ):T '' (L k l p)=L k l (p+l):=by
  ext v;constructor
  · rintro ⟨w,⟨a,b,rfl⟩,rfl⟩
    refine ⟨a,b,?_⟩;ext <;>simp [T,gen] <;>ring
  · rintro ⟨a,b,rfl⟩
    refine ⟨gen k l p a b,⟨a,b,rfl⟩,?_⟩;ext <;>simp [T,gen] <;>ring
#print axioms lagrangian
#print axioms theta_period
#print axioms theta_T
end AdS5CFT4.Localization.LineGlobalComposite
