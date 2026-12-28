import AdS5CFT4.Localization.EllipsoidInstantonSectors
/-! # Non-vacuous regular approaches to every positive squashing value
The generic fixed-point result is not merely a formal statement
on an empty set at b=1. Irrational b² is arbitrarily close to
any positive target b. Along every such regular tuned sequence
the actual sector sum is exactly 1, so its equivariant tuned
limit is 1 (in particular the round case). This does not settle
limits with an independently changing mass away from the tuned
curve, nor derive the underlying physical continuation prescription.
-/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.EllipsoidInstantonLimit
open EllipsoidInstantonSectors EllipsoidInstantonRegular EllipsoidInstantonCorner

theorem regular_approach {b:ℝ}(B:0<b):
    ∃s:ℕ→ℝ,Tendsto s atTop (𝓝 b) ∧∀n,0<s n ∧ Irrational ((s n)^2):=by
  have H(n:ℕ):∃r:ℝ,Irrational r ∧ b^2<r ∧ r<b^2+1/(n+1:ℕ):=
    exists_irrational_btwn (by
      have P:0<(1:ℝ)/(n+1:ℕ):=by positivity
      linarith)
  choose r R A C using H
  let s:ℕ→ℝ:=fun n ↦sqrt (r n)
  have T:Tendsto (fun n:ℕ ↦r n-b^2) atTop (𝓝 0):=by
    have D:Tendsto (fun n:ℕ ↦(n+1:ℕ)) atTop atTop:=by
      apply tendsto_atTop.2
      intro k
      filter_upwards [eventually_ge_atTop k] with n N
      omega
    apply squeeze_zero' _ _ (tendsto_one_div_atTop_nhds_zero_nat.comp D)
    · filter_upwards with n
      linarith only [A n]
    · filter_upwards with n
      change r n-b^2≤1/(n+1:ℕ)
      linarith only [C n]
  have U:Tendsto r atTop (𝓝 (b^2)):=by
    have D:=T.add_const (b^2)
    rw [zero_add] at D
    apply D.congr'
    filter_upwards with n
    ring
  have P:Tendsto s atTop (𝓝 b):=by
    have D:= (continuous_sqrt.continuousAt (x:=b^2)).tendsto.comp U
    rw [sqrt_sq B.le] at D
    exact D
  refine ⟨s,P,?_⟩
  intro n
  have Z:0<r n:=(sq_pos_of_pos B).trans (A n)
  constructor
  · exact sqrt_pos.2 Z
  · unfold s
    rw [sq_sqrt Z.le]
    exact R n

theorem instanton_limit {N:ℕ}(a:Fin N→ℝ)(q:ℂ)(s:ℕ→ℝ):
    Tendsto (fun n ↦instanton a (s n) (1/s n)
      ((EllipsoidFiniteUpsilon.Q (s n):ℂ)/2+Complex.I*EllipsoidFiniteUpsilon.mass (s n)) q)
      atTop (𝓝 1):=by simp_rw [tuned_instanton];exact tendsto_const_nhds

theorem actual_regular_limit {N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(q:ℂ){b:ℝ}(B:0<b):
    ∃s:ℕ→ℝ,Tendsto s atTop (𝓝 b) ∧
      (∀n,0<s n ∧ Irrational ((s n)^2) ∧
        ∀(Y:Fin N→Diagram)(i j:Fin N)(p:Box),p∈Y i→
          weight a Y (s n) (1/s n) i j p≠0 ∧
          (((s n)+1/s n:ℝ):ℂ)-weight a Y (s n) (1/s n) i j p≠0) ∧
      Tendsto (fun n ↦instanton a (s n) (1/s n)
        ((EllipsoidFiniteUpsilon.Q (s n):ℂ)/2+Complex.I*EllipsoidFiniteUpsilon.mass (s n)) q)
        atTop (𝓝 1):=by
  obtain ⟨s,S,H⟩:=regular_approach B
  refine ⟨s,S,?_,instanton_limit a q s⟩
  intro n
  refine ⟨(H n).1,(H n).2,?_⟩
  intro Y i j p P
  exact tuned_regular a Y (H n).1 (H n).2 A i j P

#print axioms actual_regular_limit
end AdS5CFT4.Localization.EllipsoidInstantonLimit
