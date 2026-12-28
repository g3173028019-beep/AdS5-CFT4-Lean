import AdS5CFT4.Moduli.CoulombKineticPhysicalPath
/-! Optimal squared Euclidean assignment implies the physical
minimum affine vacuum trajectory cannot create an intermediate
color coincidence between a pair separated at either endpoint.
The true W mass along that trajectory obeys the explicit bound.
This is not claimed for generic trajectories or quantum states. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombKinetic
open Finset Matrix CoulombDistance
open scoped BigOperators Matrix

def pairDot {N:ℕ}(x y:Positions N)(σ:Equiv.Perm (Fin N))(a b:Fin N):ℝ:=
  ∑ I,displacement x a b I*displacement y (σ a) (σ b) I

theorem swapped_pair_gap {N:ℕ}(x y:Positions N)(σ:Equiv.Perm (Fin N))(a b:Fin N):
    pairCost x y a (σ b)-pairCost x y a (σ a)+
    (pairCost x y b (σ a)-pairCost x y b (σ b))=2*pairDot x y σ a b:=by
  unfold pairCost pairDot displacement
  rw [←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro I _;ring

theorem actual_swap_gap {N:ℕ}(x y:Positions N)(σ:Equiv.Perm (Fin N)){a b:Fin N}(ab:a≠b):
    permCost x y ((Equiv.swap a b).trans σ)-permCost x y σ=2*pairDot x y σ a b:=by
  let f(i:Fin N):ℝ:=pairCost x y i (((Equiv.swap a b).trans σ) i)-pairCost x y i (σ i)
  have J:∑ i:Fin N,f i=f a+f b:=by
    calc
      _=∑i∈({a,b}:Finset (Fin N)),f i:=by
        symm;apply sum_subset (subset_univ _)
        intro i _ hi
        have h₁:i≠a:=fun e=>hi (by simp [e])
        have h₂:i≠b:=fun e=>hi (by simp [e])
        simp [f,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      _=_:=by simp [ab]
  change (∑ i:Fin N,pairCost x y i (((Equiv.swap a b).trans σ) i))-
     (∑ i:Fin N,pairCost x y i (σ i))=_
  rw [←sum_sub_distrib]
  change (∑i:Fin N,f i)=_
  rw [J]
  simpa [f,Equiv.swap_apply_left,Equiv.swap_apply_right] using swapped_pair_gap x y σ a b

theorem optimal_dot_nonneg {N:ℕ}(x y:Positions N)(σ:Equiv.Perm (Fin N))
    (optimal:∀τ,permCost x y σ≤permCost x y τ)(a b:Fin N):0≤pairDot x y σ a b:=by
  by_cases h:a=b
  · subst b;simp [pairDot,displacement]
  · have H:=sub_nonneg.mpr (optimal ((Equiv.swap a b).trans σ))
    rw [actual_swap_gap x y σ h] at H
    linarith

theorem affine_separation {N:ℕ}{T:ℝ}(Tp:0<T)(x y:Positions N)(σ:Equiv.Perm (Fin N))
    (t:ℝ)(a b:Fin N)(I:Fin 6):
    displacement ((affineLift Tp x y σ).position t) a b I=
      (1-t/T)*displacement x a b I+(t/T)*displacement y (σ a) (σ b) I:=by
  unfold displacement affineLift
  ring

theorem affine_mass_exact {N:ℕ}{T:ℝ}(Tp:0<T)(x y:Positions N)(σ:Equiv.Perm (Fin N))
    (t:ℝ)(a b:Fin N):
    massSq (displacement ((affineLift Tp x y σ).position t) a b)=
    (1-t/T)^2*massSq (displacement x a b)+(t/T)^2*massSq (displacement y (σ a) (σ b))+
      2*(1-t/T)*(t/T)*pairDot x y σ a b:=by
  unfold massSq pairDot
  simp_rw [affine_separation Tp x y σ t]
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro I _;ring

theorem minimum_path_mass_lower {N:ℕ}{T:ℝ}(Tp:0<T)(x y:Positions N)(σ:Equiv.Perm (Fin N))
    (optimal:∀τ,permCost x y σ≤permCost x y τ){t:ℝ}(lo:0≤t)(hi:t≤T)(a b:Fin N):
    (1-t/T)^2*massSq (displacement x a b)+(t/T)^2*massSq (displacement y (σ a) (σ b))≤
      massSq (displacement ((affineLift Tp x y σ).position t) a b):=by
  rw [affine_mass_exact Tp]
  have P:0≤t/T:=div_nonneg lo Tp.le
  have Q:0≤1-t/T:=sub_nonneg.mpr ((div_le_one Tp).mpr hi)
  have E:0≤2*(1-t/T)*(t/T)*pairDot x y σ a b:=by
    exact mul_nonneg (by positivity) (optimal_dot_nonneg x y σ optimal a b)
  linarith

theorem no_new_collision {N:ℕ}{T:ℝ}(Tp:0<T)(x y:Positions N)(σ:Equiv.Perm (Fin N))
    (optimal:∀τ,permCost x y σ≤permCost x y τ){t:ℝ}(lo:0<t)(hi:t<T)(a b:Fin N)
    (sep:x a≠x b∨y (σ a)≠y (σ b)):
    (affineLift Tp x y σ).position t a≠(affineLift Tp x y σ).position t b:=by
  intro E
  have H:=minimum_path_mass_lower Tp x y σ optimal lo.le hi.le a b
  rw [mass_zero_same _ E] at H
  have P:0<t/T:=div_pos lo Tp
  have Q:0<1-t/T:=sub_pos.mpr ((div_lt_one Tp).mpr hi)
  rcases sep with sep|sep
  · have m:0<massSq (displacement x a b):=lt_of_le_of_ne (massSq_nonneg _) (mass_ne_sep x sep).symm
    have h₁:0<(1-t/T)^2*massSq (displacement x a b):=mul_pos (sq_pos_of_pos Q) m
    have h₂:0≤(t/T)^2*massSq (displacement y (σ a) (σ b)):=mul_nonneg (sq_nonneg _) (massSq_nonneg _)
    linarith
  · have m:0<massSq (displacement y (σ a) (σ b)):=lt_of_le_of_ne (massSq_nonneg _) (mass_ne_sep y sep).symm
    have h₁:0≤(1-t/T)^2*massSq (displacement x a b):=mul_nonneg (sq_nonneg _) (massSq_nonneg _)
    have h₂:0<(t/T)^2*massSq (displacement y (σ a) (σ b)):=mul_pos (sq_pos_of_pos P) m
    linarith

theorem collision_iff_endpoints {N:ℕ}{T:ℝ}(Tp:0<T)(x y:Positions N)(σ:Equiv.Perm (Fin N))
    (optimal:∀τ,permCost x y σ≤permCost x y τ){t:ℝ}(lo:0<t)(hi:t<T)(a b:Fin N):
    (affineLift Tp x y σ).position t a=(affineLift Tp x y σ).position t b ↔
    x a=x b∧y (σ a)=y (σ b):=by
  constructor
  · intro E
    constructor
    · by_contra h
      exact (no_new_collision Tp x y σ optimal lo hi a b (.inl h)) E
    · by_contra h
      exact (no_new_collision Tp x y σ optimal lo hi a b (.inr h)) E
  · rintro ⟨E,F⟩;funext I;simp [affineLift,E,F]

#print axioms optimal_dot_nonneg
#print axioms minimum_path_mass_lower
#print axioms collision_iff_endpoints
end AdS5CFT4.Moduli.CoulombKinetic
