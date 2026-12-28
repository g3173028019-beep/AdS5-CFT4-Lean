import AdS5CFT4.Localization.SchurFlavorInsertion
/-! # Flat weight pairing of genuine refined-Schur holonomy characters
At the scalar pole the weight-character pairing becomes the torus
weight multiplicity pairing, not Haar representation orthogonality.
Every finite character is a bounded honest function of the original
angles. The fundamental Polyakov pair consequently tends to N.
-/
noncomputable section
open MeasureTheory Finset Filter Complex
open scoped ComplexConjugate Topology
namespace AdS5CFT4.Localization.SchurFlavor
open SchurGas LatitudeCylinder
def torusChar{N:ℕ}(a:Fin N→ℤ)(x:Fin N→ℝ):ℂ:=∏j,char (a j) (x j)
theorem torus_char_norm{N:ℕ}(a:Fin N→ℤ)(x:Fin N→ℝ):‖torusChar a x‖=1:=by
  unfold torusChar;rw [norm_prod];simp [char_norm]
@[fun_prop] theorem torus_char_cont{N:ℕ}(a:Fin N→ℤ):Continuous (torusChar a):=by unfold torusChar;fun_prop
theorem char_conj(d:ℤ)(x:ℝ):conj (char d x)=char (-d) x:=by
  unfold char
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,map_natCast,map_intCast,map_ofNat,Complex.conj_I,Int.cast_neg]
  ring
theorem char_pair_integral(a b:ℤ):
    (∫x,char a x*conj (char b x) ∂circle)=if a=b then 1 else 0:=by
  simp_rw [char_conj,←char_add]
  rw [char_integral]
  simp only [←sub_eq_add_neg,sub_eq_zero]
theorem torus_weight_orthogonal{N:ℕ}(a b:Fin N→ℤ):
    (∫x,torusChar a x*conj (torusChar b x) ∂angles N)=if a=b then 1 else 0:=by
  unfold torusChar angles
  simp_rw [map_prod,←prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun j (x:ℝ)↦char (a j) x*conj (char (b j) x))]
  simp_rw [char_pair_integral]
  by_cases E:a=b
  · subst b;simp
  · rw [if_neg E]
    obtain ⟨j,J⟩:∃j:Fin N,a j≠b j:=by by_contra! H;exact E (funext H)
    exact prod_eq_zero (mem_univ j) (if_neg J)
def finiteChar{N:ℕ}{ι:Type*}[Fintype ι](a:ι→Fin N→ℤ)(c:ι→ℂ)(x:Fin N→ℝ):ℂ:=
    ∑i,c i*torusChar (a i) x
@[fun_prop] theorem finite_char_cont{N:ℕ}{ι:Type*}[Fintype ι](a:ι→Fin N→ℤ)(c:ι→ℂ):
    Continuous (finiteChar a c):=by unfold finiteChar;fun_prop
theorem finite_char_bound{N:ℕ}{ι:Type*}[Fintype ι](a:ι→Fin N→ℤ)(c:ι→ℂ)(x:Fin N→ℝ):
    ‖finiteChar a c x‖≤∑i,‖c i‖:=by
  unfold finiteChar
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul,torus_char_norm,mul_one])
theorem finite_weight_pair_cont{N:ℕ}{ι κ:Type*}[Fintype ι][Fintype κ]
    (a:ι→Fin N→ℤ)(b:κ→Fin N→ℤ)(c:ι→ℂ)(d:κ→ℂ):
    Continuous (fun x↦finiteChar a c x*conj (finiteChar b d x)):=by fun_prop
theorem finite_weight_pair_bound{N:ℕ}{ι κ:Type*}[Fintype ι][Fintype κ]
    (a:ι→Fin N→ℤ)(b:κ→Fin N→ℤ)(c:ι→ℂ)(d:κ→ℂ)(x:Fin N→ℝ):
    ‖finiteChar a c x*conj (finiteChar b d x)‖≤(∑i,‖c i‖)*(∑j,‖d j‖):=by
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul (finite_char_bound a c x) (finite_char_bound b d x) (norm_nonneg _) (sum_nonneg (fun _ _↦norm_nonneg _))
theorem flat_character_pair{N:ℕ}{ι κ:Type*}[Fintype ι][Fintype κ]
    (a:ι→Fin N→ℤ)(b:κ→Fin N→ℤ)(c:ι→ℂ)(d:κ→ℂ):
    (∫x,finiteChar a c x*conj (finiteChar b d x) ∂angles N)=
      ∑i,∑j,if a i=b j then c i*conj (d j) else 0:=by
  classical
  have E(x:Fin N→ℝ):finiteChar a c x*conj (finiteChar b d x)=
      ∑i,∑j,(c i*conj (d j))*(torusChar (a i) x*conj (torusChar (b j) x)):=by
    unfold finiteChar
    simp_rw [map_sum,map_mul,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have H(i:ι)(j:κ):Integrable (fun x:Fin N→ℝ↦(c i*conj (d j))*(torusChar (a i) x*conj (torusChar (b j) x))) (angles N):=by
    have J:Continuous (fun x:Fin N→ℝ↦(c i*conj (d j))*(torusChar (a i) x*conj (torusChar (b j) x))):=by fun_prop
    apply Integrable.mono' (integrable_const (‖c i‖*‖d j‖)) J.aestronglyMeasurable
    exact Eventually.of_forall (fun x↦by simp [norm_mul,Complex.norm_conj,torus_char_norm])
  simp_rw [E]
  rw [integral_finsetSum _ (fun i _↦integrable_finsetSum _ (fun j _↦H i j))]
  simp_rw [integral_finsetSum _ (fun j _↦H _ j),integral_const_mul,torus_weight_orthogonal]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases T:a i=b j <;> simp [T]
theorem flavor_character_pair_limit{N:ℕ}{ι κ:Type*}[Fintype ι][Fintype κ]{q:ℝ}(Q:0<q)(Q1:q<1)
    (a:ι→Fin N→ℤ)(b:κ→Fin N→ℤ)(c:ι→ℂ)(d:κ→ℂ):
    Tendsto (fun z:ℝ↦relativeInsertion q z (fun x↦finiteChar a c x*conj (finiteChar b d x)))
      (𝓝[<] 1) (𝓝 (∑i,∑j,if a i=b j then c i*conj (d j) else 0)):=by
  rw [←flat_character_pair a b c d]
  exact relative_insertion_limit Q Q1 _ (finite_weight_pair_cont a b c d).measurable _
    (mul_nonneg (sum_nonneg (fun _ _↦norm_nonneg _)) (sum_nonneg (fun _ _↦norm_nonneg _))) (finite_weight_pair_bound a b c d)
def fundWeight{N:ℕ}(i:Fin N):Fin N→ℤ:=fun j↦if i=j then 1 else 0
theorem fund_weight_injective(N:ℕ):Function.Injective (fundWeight (N:=N)):=by
  intro i j H
  have E:=congrFun H i
  by_contra D
  simp [fundWeight,Ne.symm D] at E
theorem fund_char_actual{N:ℕ}(x:Fin N→ℝ):finiteChar (fundWeight (N:=N)) (fun _↦(1:ℂ)) x=∑i,char 1 (x i):=by
  unfold finiteChar torusChar
  simp only [one_mul]
  apply sum_congr rfl
  intro i _
  rw [prod_eq_single i]
  · simp [fundWeight]
  · intro j _ J;simp [fundWeight,Ne.symm J,char_zero]
  · simp
theorem fundamental_pair_limit{q:ℝ}(Q:0<q)(Q1:q<1)(N:ℕ):
    Tendsto (fun z:ℝ↦relativeInsertion q z (fun x:Fin N→ℝ↦
      (∑i,char 1 (x i))*conj (∑j,char 1 (x j)))) (𝓝[<] 1) (𝓝 (N:ℂ)):=by
  have H:=flavor_character_pair_limit Q Q1 (fundWeight (N:=N)) (fundWeight (N:=N))
    (fun _↦(1:ℂ)) (fun _↦(1:ℂ))
  simp_rw [fund_char_actual,(fund_weight_injective N).eq_iff] at H
  simpa using H
#print axioms flat_character_pair
#print axioms flavor_character_pair_limit
#print axioms fundamental_pair_limit
end AdS5CFT4.Localization.SchurFlavor
