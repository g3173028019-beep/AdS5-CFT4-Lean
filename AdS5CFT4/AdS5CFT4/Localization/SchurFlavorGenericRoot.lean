import AdS5CFT4.Localization.SchurFlavorWeights
/-! # A nonzero integer character never collides almost everywhere
This avoids repeating case-by-case singular-set estimates for
different Weyl root systems. An actual finite Fejér-type positive
test made from the first L powers of any nonzero torus character
has true integral L (flat orthogonality); on its collision set
its value is L². Consequently the collision set has zero measure,
for every nonzero integral character including nonprimitive roots.
-/
noncomputable section
open MeasureTheory Filter Finset Complex
open scoped ComplexConjugate Topology ENNReal
namespace AdS5CFT4.Localization.SchurFlavor
open SchurGas LatitudeCylinder
theorem char_pow_nat(d:ℤ)(n:ℕ)(x:ℝ):char ((n:ℤ)*d) x=char d x^n:=by
  induction n with
  | zero=>simp [char_zero]
  | succ n ih=>
    rw [Nat.cast_succ,add_mul,one_mul,char_add,ih,pow_succ]
theorem torus_power{N:ℕ}(a:Fin N→ℤ)(n:ℕ)(x:Fin N→ℝ):
    torusChar (fun i↦(n:ℤ)*a i) x=torusChar a x^n:=by
  unfold torusChar
  simp_rw [char_pow_nat]
  rw [Finset.prod_pow]
def powerWeight{N L:ℕ}(a:Fin N→ℤ)(k:Fin L):Fin N→ℤ:=fun i↦(k.val:ℤ)*a i
theorem power_weight_inj{N L:ℕ}{a:Fin N→ℤ}(A:a≠0):Function.Injective (powerWeight (L:=L) a):=by
  have H:∃i:Fin N,a i≠0:=by
    by_contra! J
    exact A (funext J)
  obtain ⟨i,I⟩:=H
  intro j k E
  have F:=congrFun E i
  unfold powerWeight at F
  have G:((j.val:ℤ)-(k.val:ℤ))*a i=0:=by rw [sub_mul,F,sub_self]
  exact Fin.ext (by
    rcases mul_eq_zero.mp G with J|J
    · exact_mod_cast sub_eq_zero.mp J
    · exact False.elim (I J))
def fejerPolynomial{N:ℕ}(a:Fin N→ℤ)(L:ℕ)(x:Fin N→ℝ):ℂ:=
    finiteChar (powerWeight (L:=L) a) (fun _↦1) x
@[fun_prop] theorem fejer_cont{N:ℕ}(a:Fin N→ℤ)(L:ℕ):Continuous (fejerPolynomial a L):=by unfold fejerPolynomial;fun_prop
theorem fejer_norm_bound{N:ℕ}(a:Fin N→ℤ)(L:ℕ)(x:Fin N→ℝ):‖fejerPolynomial a L x‖≤(L:ℝ):=by
  simpa [fejerPolynomial] using finite_char_bound (powerWeight (L:=L) a) (fun _↦(1:ℂ)) x
theorem fejer_collider{N:ℕ}(a:Fin N→ℤ)(L:ℕ)(x:Fin N→ℝ)(X:torusChar a x=1):
    fejerPolynomial a L x=(L:ℂ):=by
  unfold fejerPolynomial finiteChar powerWeight
  simp_rw [torus_power,X,one_pow,one_mul]
  simp
theorem fejer_pair_integral{N:ℕ}{a:Fin N→ℤ}(A:a≠0)(L:ℕ):
    (∫x:Fin N→ℝ,fejerPolynomial a L x*conj (fejerPolynomial a L x) ∂angles N)=(L:ℂ):=by
  have H:=flat_character_pair (powerWeight (L:=L) a) (powerWeight (L:=L) a)
    (fun _↦(1:ℂ)) (fun _↦(1:ℂ))
  simpa only [fejerPolynomial,(power_weight_inj A).eq_iff,map_one,mul_one,Finset.sum_ite_eq,mem_univ,
    if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using H
theorem fejer_sq_i{N:ℕ}(a:Fin N→ℤ)(L:ℕ):
    Integrable (fun x:Fin N→ℝ↦‖fejerPolynomial a L x‖^2) (angles N):=by
  apply Integrable.mono' (integrable_const ((L:ℝ)^2)) (show Continuous (fun x:Fin N→ℝ↦‖fejerPolynomial a L x‖^2) by fun_prop).aestronglyMeasurable
  exact Eventually.of_forall (fun x↦by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (fejer_norm_bound a L x) _)
theorem fejer_sq_integral{N:ℕ}{a:Fin N→ℤ}(A:a≠0)(L:ℕ):
    (∫x:Fin N→ℝ,‖fejerPolynomial a L x‖^2 ∂angles N)=(L:ℝ):=by
  have E:=fejer_pair_integral A L
  simp_rw [Complex.mul_conj,←Complex.sq_norm,integral_complex_ofReal] at E
  exact_mod_cast E
def collisionSet{N:ℕ}(a:Fin N→ℤ):Set (Fin N→ℝ):={x|torusChar a x=1}
theorem collision_meas{N:ℕ}(a:Fin N→ℤ):MeasurableSet (collisionSet a):=
  measurableSet_eq_fun (torus_char_cont a).measurable measurable_const
theorem collision_small{N:ℕ}{a:Fin N→ℤ}(A:a≠0){L:ℕ}(P:0<L):
    (angles N).real (collisionSet a)≤1/(L:ℝ):=by
  have H:Integrable ((collisionSet a).indicator (fun _x:Fin N→ℝ↦(L:ℝ)^2)) (angles N):=
    (integrable_const _).indicator (collision_meas a)
  have J(x:Fin N→ℝ):(collisionSet a).indicator (fun _x:Fin N→ℝ↦(L:ℝ)^2) x≤‖fejerPolynomial a L x‖^2:=by
    by_cases E:x∈collisionSet a
    · rw [Set.indicator_of_mem E,fejer_collider a L x E,Complex.norm_natCast]
    · rw [Set.indicator_of_notMem E];positivity
  have T:=integral_mono H (fejer_sq_i a L) J
  rw [integral_indicator (collision_meas a),integral_const,smul_eq_mul,measureReal_restrict_apply_univ,fejer_sq_integral A L] at T
  have L0:0<(L:ℝ):=by exact_mod_cast P
  apply (le_div_iff₀ L0).mpr
  exact (le_of_mul_le_mul_right (by nlinarith : (angles N).real (collisionSet a)*L*L≤1*L) L0)
theorem nonzero_character_collision_null{N:ℕ}{a:Fin N→ℤ}(A:a≠0):
    angles N (collisionSet a)=0:=by
  have H:Tendsto (fun L:ℕ↦1/((L+1:ℕ):ℝ)) atTop (𝓝 0):=by
    exact (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have J:(angles N).real (collisionSet a)≤0:=
    ge_of_tendsto H (Eventually.of_forall (fun L↦collision_small A (Nat.succ_pos L)))
  have E:(angles N).real (collisionSet a)=0:=le_antisymm J ENNReal.toReal_nonneg
  have P:angles N (collisionSet a)≠⊤:=measure_ne_top _ _
  rcases (ENNReal.toReal_eq_zero_iff _).mp E with Q|Q
  · exact Q
  · exact False.elim (P Q)
theorem nonzero_character_ae{N:ℕ}{a:Fin N→ℤ}(A:a≠0):
    ∀ᵐx:Fin N→ℝ ∂angles N,torusChar a x≠1:=by
  apply ae_iff.mpr
  simpa only [collisionSet,not_not] using nonzero_character_collision_null A
#print axioms fejer_sq_integral
#print axioms nonzero_character_ae
end AdS5CFT4.Localization.SchurFlavor
