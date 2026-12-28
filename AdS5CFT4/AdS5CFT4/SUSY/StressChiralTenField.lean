import AdS5CFT4.SUSY.StressChiralTenWeights
import AdS5CFT4.Protected.GauginoSUFree
/-! Evaluate the actual two-charge stress descendant into the
existing physical Grassmann bilinear. Both chiralities use
their separately labelled copy of the exterior algebra; no
commuting-matrix product is substituted for a fermion pair.
The adjoint metric contraction is the original colour frame
of the independently measured GauginoSUFree result. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open AdS5CFT4.Protected
open scoped TensorProduct
def tenFlavor(s:Bool):Fin 4:=if s then 0 else 3
def sb(i:Fin 2):Bool:=decide (i=1)
def tenColorRead(d:ℕ)(s:Bool)(c:Fin d):DoubleFock→ₗ[ℂ]Gaugino.F d:=
 ∑i:Fin 2,∑j:Fin 2,
  (doubleCoord (tenOcc s i,tenOcc s j)).smulRight
    (Gaugino.pair (c,tenFlavor s,sb i) (c,tenFlavor s,sb j))
def tenFieldRead(d:ℕ)(s:Bool):DoubleFock→ₗ[ℂ]Gaugino.F d:=∑c:Fin d,tenColorRead d s c
lemma ten_occ_inj(s:Bool):Function.Injective (tenOcc s):=by
 intro i j H
 cases s
 · have E:=congrArg (fun p:Occupation=>p.1 (.inr 0)) H
   fin_cases i <;>fin_cases j <;>simp [tenOcc,bStep,Finsupp.single_apply] at E ⊢
 · have E:=congrArg (fun p:Occupation=>p.1 (.inl 0)) H
   fin_cases i <;>fin_cases j <;>simp [tenOcc,aStep,Finsupp.single_apply] at E ⊢
lemma ten_color_basis(d:ℕ)(s:Bool)(c:Fin d)(i j:Fin 2):
 tenColorRead d s c (doubleBasis (tenOcc s i,tenOcc s j))=
 Gaugino.pair (c,tenFlavor s,sb i) (c,tenFlavor s,sb j):=by
 classical
 unfold tenColorRead
 simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,doubleCoord_basis]
 have H(a b:Fin 2): (tenOcc s i,tenOcc s j)=(tenOcc s a,tenOcc s b) ↔ i=a∧j=b:=by
  simp only [Prod.mk.injEq,(ten_occ_inj s).eq_iff]
 simp_rw [H]
 rw [Finset.sum_eq_single i]
 · simp [Finset.sum_ite_eq']
 · intro a ha h
   simp [h.symm]
 · simp
theorem ten_color_physical(d:ℕ)(s:Bool)(c:Fin d):
 tenColorRead d s c (tenChild s)= -Gaugino.colorPair c (tenFlavor s) (tenFlavor s):=by
 rw [ten_actual,map_sub,ten_color_basis,ten_color_basis]
 simp [Gaugino.colorPair,sb]
theorem ten_field_physical(d:ℕ)(s:Bool):
 tenFieldRead d s (tenChild s)= -Gaugino.E d (tenFlavor s) (tenFlavor s):=by
 simp [tenFieldRead,LinearMap.sum_apply,ten_color_physical,Gaugino.E,Finset.sum_neg_distrib]
/-- Connect the same highest flavour read to the separately
proved finite SU(N) physical separated-point contraction (the
minus sign from epsilon orientation cancels on the two insertions). -/
theorem ten_SU_separated(N:ℕ)(hN:0<N)(s:Bool)(x:Fin 4→ℝ)(hx:0<Gaugino.radiusSq x):
 (-Gaugino.EBra (Gauge.Anomaly.adjointDim N) (tenFlavor s) (tenFlavor s))
  (-(Gaugino.transfer (Gauge.Anomaly.adjointDim N) (Gaugino.propagator x) (tenFlavor s) (tenFlavor s)))=
 (((N:ℂ)^2-1)/((Real.pi:ℂ)^4*(Gaugino.radiusSq x:ℂ)^3)) • (1:Gaugino.F (Gauge.Anomaly.adjointDim N)):=by
 simp only [LinearMap.neg_apply,map_neg,neg_neg]
 exact Gaugino.highest_norm N hN x hx _
#print axioms ten_color_basis
#print axioms ten_field_physical
#print axioms ten_SU_separated
end AdS5CFT4.SUSY.Singleton.Stress
