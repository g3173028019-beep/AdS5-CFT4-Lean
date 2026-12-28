import AdS5CFT4.Moduli.LLMWaveAngularFlux
/-! All ten rows of the literal inverse-metric scalar flux factor
for an arbitrary separated scalar in the stationary LLM chart. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Wave
open Matrix Real Finset
open scoped Matrix BigOperators

@[simp] theorem weighted_cross_upper(A V P M:Profile)(C D:AngularChart)(r y:ℝ)(p q:Point3)(i:BaseIx)(j:AngIx):
    actualWeighted A V P M C D r y p q (.inl i) (.inr j)=0:=by
  simp [actualWeighted,tenInverse,Matrix.smul_apply]
@[simp] theorem weighted_cross_lower(A V P M:Profile)(C D:AngularChart)(r y:ℝ)(p q:Point3)(i:AngIx)(j:BaseIx):
    actualWeighted A V P M C D r y p q (.inr i) (.inl j)=0:=by
  simp [actualWeighted,tenInverse,Matrix.smul_apply]
@[simp] theorem weighted_cross_pm(A V P M:Profile)(C D:AngularChart)(r y:ℝ)(p q:Point3)(i j:Fin 3):
    actualWeighted A V P M C D r y p q (.inr (.inl i)) (.inr (.inr j))=0:=by
  simp [actualWeighted,tenInverse,angularInverse,Matrix.smul_apply]
@[simp] theorem weighted_cross_mp(A V P M:Profile)(C D:AngularChart)(r y:ℝ)(p q:Point3)(i j:Fin 3):
    actualWeighted A V P M C D r y p q (.inr (.inr i)) (.inr (.inl j))=0:=by
  simp [actualWeighted,tenInverse,angularInverse,Matrix.smul_apply]

theorem factor_flux_base(A V P M:Profile)(C D:AngularChart)(F:Field)(Y Z:AngularField)
    (t φ r y:ℝ)(p q:Point3)(rp:0<r)(yp:0<y)(ap:0<A r y)(pm:P r y*M r y=y^2)
    (h:BaseDifferentiable F t φ r y)(i:BaseIx):
    fullFlux A V P M C D (factorField F Y Z) t φ r y p q (.inl i)=
      ((angularVolume (C.G p) (D.G q):ℝ):ℂ)*(Y p*Z q)*flux A V F t φ r y i:=by
  simp only [fullFlux,flux,Matrix.mulVec,dotProduct,Matrix.map_apply,Fintype.sum_sum_type,
    weighted_cross_upper,Complex.ofReal_zero,zero_mul,Finset.sum_const_zero,add_zero]
  rw [mul_add,Finset.mul_sum,Finset.mul_sum]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro j _
    rw [full_weighted_base_entry A V P M C D rp yp ap pm p q i (.inl j),
      factor_gradient_base F Y Z t φ r y p q h (.inl j)]
    push_cast
    ring
  · apply Finset.sum_congr rfl
    intro j _
    rw [full_weighted_base_entry A V P M C D rp yp ap pm p q i (.inr j),
      factor_gradient_base F Y Z t φ r y p q h (.inr j)]
    push_cast
    ring

theorem factor_flux_plus(A V P M:Profile)(C D:AngularChart)(F:Field)(Y Z:AngularField)
    (t φ r y:ℝ)(p q:Point3)(rp:0<r)(yp:0<y)(ap:0<A r y)(pm:P r y*M r y=y^2)
    (h:∀j,DifferentiableAt ℝ (fun s=>Y (Function.update p j s)) (p j))(i:Fin 3):
    fullFlux A V P M C D (factorField F Y Z) t φ r y p q (.inr (.inl i))=
      ((density (A r y) r y/(P r y)*chartDensity D q:ℝ):ℂ)*
        (F t φ r y*Z q)*angularFlux C Y p i:=by
  simp only [fullFlux,Matrix.mulVec,dotProduct,Matrix.map_apply,Fintype.sum_sum_type,
    weighted_cross_lower,weighted_cross_pm,Complex.ofReal_zero,zero_mul,Finset.sum_const_zero,
    zero_add,add_zero,angularFlux]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [full_weighted_plus_entry A V P M C D rp yp ap pm p q i j,
    factor_gradient_plus F Y Z t φ r y p q j (h j)]
  push_cast
  ring

theorem factor_flux_minus(A V P M:Profile)(C D:AngularChart)(F:Field)(Y Z:AngularField)
    (t φ r y:ℝ)(p q:Point3)(rp:0<r)(yp:0<y)(ap:0<A r y)(pm:P r y*M r y=y^2)
    (h:∀j,DifferentiableAt ℝ (fun s=>Z (Function.update q j s)) (q j))(i:Fin 3):
    fullFlux A V P M C D (factorField F Y Z) t φ r y p q (.inr (.inr i))=
      ((density (A r y) r y/(M r y)*chartDensity C p:ℝ):ℂ)*
        (F t φ r y*Y p)*angularFlux D Z q i:=by
  simp only [fullFlux,Matrix.mulVec,dotProduct,Matrix.map_apply,Fintype.sum_sum_type,
    weighted_cross_lower,weighted_cross_mp,Complex.ofReal_zero,zero_mul,Finset.sum_const_zero,
    zero_add,add_zero,angularFlux]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [full_weighted_minus_entry A V P M C D rp yp ap pm p q i j,
    factor_gradient_minus F Y Z t φ r y p q j (h j)]
  push_cast
  ring

#print axioms factor_flux_base
#print axioms factor_flux_plus
#print axioms factor_flux_minus
end AdS5CFT4.Moduli.LLM.Wave
