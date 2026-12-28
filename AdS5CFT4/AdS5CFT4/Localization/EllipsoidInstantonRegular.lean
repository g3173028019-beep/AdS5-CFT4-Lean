import AdS5CFT4.Localization.EllipsoidInstantonCorner
import AdS5CFT4.Localization.EllipsoidFiniteUpsilon
import Mathlib.NumberTheory.Real.Irrational
/-! # Regularity of the actual fixed point denominator at generic ellipsoid
Take distinct real Cartan entries, and positive equivariant
parameters ε₁=b, ε₂=b⁻¹ with irrational b². Off-diagonal
denominators have nonzero imaginary part; diagonal factors
are nonzero by integral independence of ε₁,ε₂, since arm+1
and leg+1 are positive on a true box. This avoids interpreting
Lean's totalized 0/0 as a physical zero. Singular rational
values require meromorphic continuation separately.
-/
open Complex Finset
noncomputable section
namespace AdS5CFT4.Localization.EllipsoidInstantonRegular
open EllipsoidInstantonCorner

def NoRelation(e1 e2:ℝ):Prop:=∀ p q:ℤ,(p:ℝ)*e1+(q:ℝ)*e2=0→p=0 ∧ q=0

theorem irrational_independent {b:ℝ}(B:0<b)(I:Irrational (b^2)):NoRelation b (1/b):=by
  intro p q H
  have E:(p:ℝ)*b^2+(q:ℝ)=0:=by
    have T:=congrArg (fun x:ℝ ↦x*b) H
    field_simp [B.ne'] at T
    nlinarith only [T]
  have P:p=0:=by
    by_contra N
    apply ((irrational_iff_ne_rational _).1 I (-q) p N)
    push_cast
    have P0:(p:ℝ)≠0:=by exact_mod_cast N
    apply (eq_div_iff P0).2
    linarith only [E]
  have Q:q=0:=by
    rw [P,Int.cast_zero,zero_mul,zero_add] at E
    exact_mod_cast E
  exact ⟨P,Q⟩

theorem arm_nonneg {Y:Diagram}{p:Box}(P:p∈Y):0≤arm Y p:=by
  have H:p.2+1≤rowWidth Y p.1:=by
    unfold rowWidth
    exact le_sup (f:=fun q:Box ↦q.2+1) (mem_filter.mpr ⟨P,rfl⟩)
  unfold arm
  omega
theorem leg_nonneg {Y:Diagram}{p:Box}(P:p∈Y):0≤leg Y p:=by
  have H:p.1+1≤colHeight Y p.2:=by
    unfold colHeight
    exact le_sup (f:=fun q:Box ↦q.1+1) (mem_filter.mpr ⟨P,rfl⟩)
  unfold leg
  omega

theorem actual_regular {N:ℕ}(a:Fin N→ℝ)(Y:Fin N→Diagram){e1 e2:ℝ}
    (R:NoRelation e1 e2)(A:Function.Injective a)(i j:Fin N){p:Box}(P:p∈Y i):
    weight a Y e1 e2 i j p≠0 ∧ ((e1+e2:ℝ):ℂ)-weight a Y e1 e2 i j p≠0:=by
  by_cases H:i=j
  · subst j
    have L:=leg_nonneg P
    have K:=arm_nonneg P
    constructor
    · intro Z
      have T:=congrArg Complex.re Z
      simp [weight,Complex.mul_re,Complex.sub_re,Complex.add_re] at T
      have D:((-(leg (Y i) p):ℤ):ℝ)*e1+((arm (Y i) p+1:ℤ):ℝ)*e2=0:=by
        push_cast
        linarith only [T]
      exact (by omega : arm (Y i) p+1≠0) (R _ _ D).2
    · intro Z
      have T:=congrArg Complex.re Z
      simp [weight,Complex.mul_re,Complex.sub_re,Complex.add_re] at T
      have D:((leg (Y i) p+1:ℤ):ℝ)*e1+((-(arm (Y i) p):ℤ):ℝ)*e2=0:=by
        push_cast
        linarith only [T]
      exact (by omega : leg (Y i) p+1≠0) (R _ _ D).1
  · have Z:a i-a j≠0:=sub_ne_zero.mpr (A.ne H)
    constructor
    · intro T
      have E:=congrArg Complex.im T
      simp [weight,Complex.mul_im,Complex.sub_im,Complex.add_im] at E
      exact Z (by linarith only [E])
    · intro T
      have E:=congrArg Complex.im T
      simp [weight,Complex.mul_im,Complex.sub_im,Complex.add_im] at E
      exact Z (by linarith only [E])

theorem tuned_regular {N:ℕ}(a:Fin N→ℝ)(Y:Fin N→Diagram){b:ℝ}(B:0<b)(I:Irrational (b^2))
    (A:Function.Injective a)(i j:Fin N){p:Box}(P:p∈Y i):
    weight a Y b (1/b) i j p≠0 ∧ ((b+1/b:ℝ):ℂ)-weight a Y b (1/b) i j p≠0:=
  actual_regular a Y (irrational_independent B I) A i j P

theorem tuned_mass_vanish {N:ℕ}(a:Fin N→ℝ)(Y:Fin N→Diagram)(b:ℝ)
    (H:∃i,(Y i).Nonempty):
    fixedPoint a Y b (1/b) ((EllipsoidFiniteUpsilon.Q b:ℂ)/2+Complex.I*EllipsoidFiniteUpsilon.mass b)=0:=by
  rw [EllipsoidFiniteUpsilon.tuned]
  exact (vanish a Y b (1/b) H).1

#print axioms tuned_regular
#print axioms tuned_mass_vanish
end AdS5CFT4.Localization.EllipsoidInstantonRegular
