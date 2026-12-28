import AdS5CFT4.Perturbative.CorrelatorNullTriplePhysical

/-! Actual normal-ordered pointwise external null limit of the original
three-loop correlator coefficient, not an interchange of the external
limit with divergent integrations. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CorrelatorNullTriple
open FourMass CorrelatorNull Filter Finset
open scoped Topology

theorem point7_cont(y z w:V ℂ)(i:Fin 7):Continuous (fun x:X=>point7 x y z w i):=by
  fin_cases i <;>simp [point7] <;>fun_prop

theorem W7_cont(y z w:V ℂ)(i j:Fin 7):Continuous (fun x:X=>W7 x y z w i j):=by
  have A:=point7_cont y z w i
  have B:=point7_cont y z w j
  unfold W7 FourMass.dist FourMass.sq dot
  simp only [Pi.sub_apply]
  fun_prop

theorem numerator_cont(y z w:V ℂ)(p:Equiv.Perm (Fin 7)):
    Continuous (fun x:X=>originalNumer (W7 x y z w) p):=by
  unfold originalNumer cycleProduct
  have A:Continuous (fun x:X=>W7 x y z w (p 0) (p 1)^2):=by
    simp_rw [pow_two]
    exact (W7_cont y z w (p 0) (p 1)).mul (W7_cont y z w (p 0) (p 1))
  refine A.mul ?_
  repeat' apply Continuous.mul
  all_goals exact W7_cont y z w _ _

theorem orbit_cont(y z w:V ℂ):Continuous (fun x:X=>literalOrbit (W7 x y z w)):=by
  unfold literalOrbit
  exact (continuous_finsetSum _ (fun p _=>numerator_cont y z w p)).const_mul (1/20)

theorem three_canceled_cont(h:Harm)(x:X)(y z w:V ℂ)(κ:ℂ)
    (D:denominator (W7 x y z w)≠0):
    ContinuousAt (fun x:X=>canceledRatio3 h x y z w κ) x:=by
  have A:Continuous (fun x:X=>2*(Rpoly h x/HP h)):=
    ((Rpoly_cont h).div_const (HP h)).const_mul 2
  have B:Continuous (fun x:X=>literalOrbit (W7 x y z w)):=orbit_cont y z w
  have E:Continuous (fun x:X=>denominator (W7 x y z w)):=by
    simp only [denominator_actual]
    exact (((((spokes_cont y).mul (spokes_cont z)).mul (spokes_cont w)).mul
      continuous_const).mul continuous_const).mul continuous_const
  have C:ContinuousAt (fun x:X=>Fthree (W7 x y z w) κ) x:=
    (B.continuousAt.div E.continuousAt D).const_mul (κ^3/6)
  exact A.continuousAt.mul C

theorem actual_three_loop_null_limit {α:Type*}(l:Filter α)(q:α→X)(x:X)
    (h:Harm)(y z w:V ℂ)(κ₀ κ₁:ℂ)(dA:ℕ)
    (Q:Tendsto q l (𝓝 x))(E:∀ᶠ a in l,external (q a)≠0)
    (C:(dA:ℂ)≠0)(K:κ₀≠0)(H:HP h≠0)
    (D:denominator (W7 x y z w)≠0)(N:nullEdge x):
    Tendsto (fun a=>corr3 h (q a) y z w κ₀ κ₁ dA/born (edgeCov h (q a) κ₀) dA)
      l (𝓝 (2*(symTriple (W7 x y z w) κ₁+
        (1/3)*(amplitude1 x y κ₁*symAmplitude2 x z w κ₁+
        amplitude1 x z κ₁*symAmplitude2 x y w κ₁+amplitude1 x w κ₁*symAmplitude2 x y z κ₁)))):=by
  have A: Tendsto (fun a=>canceledRatio3 h (q a) y z w κ₁) l
      (𝓝 (canceledRatio3 h x y z w κ₁)):=
    (three_canceled_cont h x y z w κ₁ D).tendsto.comp Q
  rw [actual_three_loop_square h x y z w κ₁ N H D,actual_old_mixed] at A
  apply A.congr'
  filter_upwards [E] with a ha
  exact (actual_offshell_ratio3 h (q a) y z w κ₀ κ₁ dA C K H ha).symm

#print axioms actual_three_loop_null_limit
end AdS5CFT4.Perturbative.CorrelatorNullTriple
