import AdS5CFT4.Moduli.LLMWaveBaseEquation
/-! Actual product-coordinate gradient and weighted inverse flux of
an LLM scalar. The two S³ angular charts carry their own Gram
and inverse matrices, not coordinate-constant angular densities.
All angular partial derivatives are real coordinate derivatives. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Wave
open Matrix Real Finset Function
open scoped Matrix BigOperators

abbrev Point3:=Fin 3→ℝ
abbrev AngularField:=Point3→ℂ
abbrev FullField:=ℝ→ℝ→ℝ→ℝ→Point3→Point3→ℂ
structure AngularChart where
  G : Point3→SphereMat
  Inv : Point3→SphereMat
  detPos : ∀p,0<(G p).det
  inverse : ∀p,G p*Inv p=1

def angularPartial(Y:AngularField)(p:Point3)(i:Fin 3):ℂ:=
  deriv (fun q:ℝ=>Y (Function.update p i q)) (p i)
def chartDensity(C:AngularChart)(p:Point3):ℝ:=sqrt (C.G p).det
def angularFlux(C:AngularChart)(Y:AngularField)(p:Point3)(i:Fin 3):ℂ:=
  ∑j:Fin 3,(chartDensity C p*C.Inv p i j:ℝ)*angularPartial Y p j

def angularDiv(C:AngularChart)(Y:AngularField)(p:Point3):ℂ:=
  ∑i:Fin 3,deriv (fun s=>angularFlux C Y (Function.update p i s) i) (p i)
def angularLB(C:AngularChart)(Y:AngularField)(p:Point3):ℂ:=angularDiv C Y p/(chartDensity C p:ℂ)

def factorField(F:Field)(Y Z:AngularField):FullField:=fun t φ r y p q=>F t φ r y*(Y p*Z q)
def fullGradient(F:FullField)(t φ r y:ℝ)(p q:Point3):TenIx→ℂ:=
  Sum.elim (gradient (fun t φ r y=>F t φ r y p q) t φ r y)
    (Sum.elim (angularPartial (fun x=>F t φ r y x q) p) (angularPartial (F t φ r y p) q))

def actualWeighted(A V P M:Profile)(C D:AngularChart)(r y:ℝ)(p q:Point3):TenMat:=
  sqrt (-(tenMetric (A r y) r (V r y) (P r y) (M r y) (C.G p) (D.G q)).det) •
     tenInverse (A r y) r (V r y) (P r y) (M r y) (C.Inv p) (D.Inv q)
def fullFlux(A V P M:Profile)(C D:AngularChart)(F:FullField)(t φ r y:ℝ)(p q:Point3):TenIx→ℂ:=
  (actualWeighted A V P M C D r y p q).map Complex.ofReal *ᵥ fullGradient F t φ r y p q

structure BaseDifferentiable(F:Field)(t φ r y:ℝ):Prop where
  time : DifferentiableAt ℝ (fun s=>F s φ r y) t
  azimuth : DifferentiableAt ℝ (fun s=>F t s r y) φ
  radial : DifferentiableAt ℝ (fun s=>F t φ s y) r
  height : DifferentiableAt ℝ (F t φ r) y

theorem factor_gradient_base(F:Field)(Y Z:AngularField)(t φ r y:ℝ)(p q:Point3)
    (h:BaseDifferentiable F t φ r y)(i:BaseIx):
    fullGradient (factorField F Y Z) t φ r y p q (Sum.inl i)=
      gradient F t φ r y i*(Y p*Z q):=by
  cases i with
  | inl i=>
    fin_cases i
    · exact deriv_mul_const h.time _
    · exact deriv_mul_const h.azimuth _
  | inr i=>
    fin_cases i
    · exact deriv_mul_const h.radial _
    · exact deriv_mul_const h.height _

theorem factor_gradient_plus(F:Field)(Y Z:AngularField)(t φ r y:ℝ)(p q:Point3)(i:Fin 3)
    (h:DifferentiableAt ℝ (fun s=>Y (Function.update p i s)) (p i)):
    fullGradient (factorField F Y Z) t φ r y p q (Sum.inr (Sum.inl i))=
      F t φ r y*angularPartial Y p i*Z q:=by
  change deriv (fun s:ℝ=>F t φ r y*(Y (Function.update p i s)*Z q)) (p i)=_
  rw [deriv_const_mul _ (h.mul_const _),deriv_mul_const h]
  unfold angularPartial;ring

theorem factor_gradient_minus(F:Field)(Y Z:AngularField)(t φ r y:ℝ)(p q:Point3)(i:Fin 3)
    (h:DifferentiableAt ℝ (fun s=>Z (Function.update q i s)) (q i)):
    fullGradient (factorField F Y Z) t φ r y p q (Sum.inr (Sum.inr i))=
      F t φ r y*Y p*angularPartial Z q i:=by
  change deriv (fun s:ℝ=>F t φ r y*(Y p*Z (Function.update q i s))) (q i)=_
  rw [deriv_const_mul _ (h.const_mul _),deriv_const_mul _ h]
  unfold angularPartial;ring

theorem full_weighted_base_entry(A V P M:Profile)(C D:AngularChart){r y:ℝ}(rp:0<r)(yp:0<y)
    (ap:0<A r y)(pm:P r y*M r y=y^2)(p q:Point3)(i j:BaseIx):
    actualWeighted A V P M C D r y p q (Sum.inl i) (Sum.inl j)=
      angularVolume (C.G p) (D.G q)*weightedBase (A r y) r y (V r y) i j:=by
  rw [actualWeighted,true_volume ap rp yp pm _ _ _ (C.detPos _) (D.detPos _)]
  simp [tenInverse,weightedBase,Matrix.smul_apply,smul_eq_mul]
  ring

theorem full_weighted_plus_entry(A V P M:Profile)(C D:AngularChart){r y:ℝ}(rp:0<r)(yp:0<y)
    (ap:0<A r y)(pm:P r y*M r y=y^2)(p q:Point3)(i j:Fin 3):
    actualWeighted A V P M C D r y p q (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))=
      density (A r y) r y/(P r y)*chartDensity D q*(chartDensity C p*C.Inv p i j):=by
  rw [actualWeighted,true_volume ap rp yp pm _ _ _ (C.detPos _) (D.detPos _)]
  simp [tenInverse,angularInverse,angularVolume,chartDensity,Matrix.smul_apply,smul_eq_mul]
  ring

theorem full_weighted_minus_entry(A V P M:Profile)(C D:AngularChart){r y:ℝ}(rp:0<r)(yp:0<y)
    (ap:0<A r y)(pm:P r y*M r y=y^2)(p q:Point3)(i j:Fin 3):
    actualWeighted A V P M C D r y p q (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))=
      density (A r y) r y/(M r y)*chartDensity C p*(chartDensity D q*D.Inv q i j):=by
  rw [actualWeighted,true_volume ap rp yp pm _ _ _ (C.detPos _) (D.detPos _)]
  simp [tenInverse,angularInverse,angularVolume,chartDensity,Matrix.smul_apply,smul_eq_mul]
  ring

#print axioms factor_gradient_base
#print axioms factor_gradient_plus
#print axioms full_weighted_plus_entry
end AdS5CFT4.Moduli.LLM.Wave
