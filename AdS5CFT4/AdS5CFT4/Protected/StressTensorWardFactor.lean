import Mathlib

/-! # Four-dimensional p=2 superconformal Ward reconstruction
On a regular spacetime (z,w) fiber the polarization bidegree is at most
(2,2). Agreement with the protected restriction on the four twisted loci
is equivalent, not just sufficient, to a *single* polarization-independent
function multiplying the Ward prefactor. The actual Ward restrictions of
an interacting QFT are separate physical input. All variables may be complex. -/
noncomputable section
namespace AdS5CFT4.Protected.Ward2222
variable {K:Type*} [Field K]

def pref (z w a b:K) := (1-z*a)*(1-w*a)*(1-z*b)*(1-w*b)
def invariantPref (U V s t:K) :=
  let Z:=1+U-V
  let A:=1+s-t
  1-Z*A+(Z^2-2*U)*s+U*A^2-U*Z*A*s+U^2*s^2

theorem pref_invariants (z w a b:K) : pref z w a b=
    invariantPref (z*w) ((1-z)*(1-w)) (a*b) ((1-a)*(1-b)) := by
  unfold pref invariantPref;ring

structure Quad (K:Type*) where
  c0:K
  c1:K
  c2:K

def q (p:Quad K) (a:K) := p.c0+p.c1*a+p.c2*a^2
structure Bi (K:Type*) where
  p0:Quad K
  p1:Quad K
  p2:Quad K

def value (B:Bi K) (a b:K) := q ⟨q B.p0 b,q B.p1 b,q B.p2 b⟩ a

lemma quad_two_roots {p:Quad K} {u v:K} (hne:u≠v) (hu:q p u=0) (hv:q p v=0) (x:K) :
    q p x=p.c2*(x-u)*(x-v) := by
  unfold q at *
  have h:(u-v)*(p.c1+p.c2*(u+v))=0:=by linear_combination hu-hv
  have hb: p.c1+p.c2*(u+v)=0 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  linear_combination hu+(x-u)*hb

lemma normalized_quad {p:Quad K} {z w:K} (hz:z≠0) (hw:w≠0) (hne:z≠w)
    (hu:q p z⁻¹=0) (hv:q p w⁻¹=0) (a:K) :
    q p a=q p 0*((1-z*a)*(1-w*a)) := by
  have ne:z⁻¹≠w⁻¹:=fun h=>hne (inv_injective h)
  rw [quad_two_roots ne hu hv a,quad_two_roots ne hu hv 0]
  field_simp [hz,hw] <;> ring

def restrictions (D:K→K→K) (z w:K) :=
   (∀ b,D z⁻¹ b=0 ∧ D w⁻¹ b=0) ∧ (∀ a,D a z⁻¹=0 ∧ D a w⁻¹=0)

theorem unique_ward {z w:K} (hz:z≠0) (hw:w≠0) (hne:z≠w) (B:Bi K) :
    restrictions (value B) z w ↔ ∃! h:K,∀ a b,value B a b=pref z w a b*h := by
  constructor
  · rintro ⟨A,C⟩
    have eq0 (b:K):value B 0 b=q B.p0 b := by simp [value,q]
    have c0:=C 0
    rw [eq0,eq0] at c0
    have row (a b:K):value B a b=value B 0 b*((1-z*a)*(1-w*a)) :=
      normalized_quad hz hw hne (A b).1 (A b).2 a
    refine ⟨value B 0 0,?_,?_⟩
    · intro a b;rw [row a b,eq0,normalized_quad hz hw hne c0.1 c0.2 b,eq0,pref];ring
    · intro h H;simpa [pref] using (H 0 0).symm
  · rintro ⟨h,A,_⟩
    constructor <;> intro x <;> constructor <;> rw [A] <;> simp [pref,hz,hw]

/-- A Ward-admissible dynamical addition has identically zero correlated
twist even if its interaction-dependent spacetime function is not known. -/
theorem twist_zero (H:K→K→K) {z:K} (hz:z≠0) (w b:K) :
    pref z w z⁻¹ b*H z w=0 := by simp [pref,hz]
end AdS5CFT4.Protected.Ward2222
#print axioms AdS5CFT4.Protected.Ward2222.unique_ward
