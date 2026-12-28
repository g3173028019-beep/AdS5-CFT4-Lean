import AdS5CFT4.Moduli.CoulombKineticBlock
import AdS5CFT4.Moduli.TangentCone
import AdS5CFT4.Moduli.CoulombOrbitGeneralVacuum
/-! Any genuine differentiable zero-potential curve, including one
through a joint-eigenvalue collision, admits the exact kinetic
minimum. Reuse the actual earlier tangent-cone theorem (commuting
residuals, not merely zero Hessian) and the independently checked
unitary norm invariance. The residual six-eigenvalue velocity
energy is Euclidean, without requiring an arbitrary curve admit
one smoothly labelled global eigenframe. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombKinetic
open Matrix Finset CoulombDistance
open scoped Matrix Matrix.Norms.L2Operator BigOperators

theorem diagonal_residual_norm {N:ℕ}(v:Positions N)(I:Fin 6):
    frobeniusSq (diagonalScalars v I)=∑a,(v a I)^2:=by
  unfold frobeniusSq
  have E(a b:Fin N):Complex.normSq (diagonalScalars v I b a)=if b=a then (v a I)^2 else 0:=by
    by_cases h:b=a
    · subst b;simp [diagonalScalars,Complex.normSq_ofReal,pow_two]
    · simp [diagonalScalars,Matrix.diagonal_apply_ne _ h,h]
  simp [E]

theorem residual_spectrum_energy {N:ℕ}(g:ℝ)(R:Scalars N)(hR:HermitianScalars R)
    (hC:∀I J,Commute (R I) (R J)):
    ∃v:Positions N,GaugeEquivalent R (diagonalScalars v) ∧ residualEnergy g R=flatEnergy g v:=by
  obtain ⟨v,U,hU⟩:=simultaneous_real_spectrum hR hC
  refine ⟨v,⟨U,hU⟩,?_⟩
  unfold residualEnergy flatEnergy flatNumerator
  congr 1
  apply sum_congr rfl
  intro I _
  rw [←right_unitary_norm (R I) U,hU, left_unitary_norm, diagonal_residual_norm]

theorem actual_velocity_physical {N:ℕ}(p:Gauge.Point)(μ:Gauge.Space)(x:Positions N)(Y:Scalars N)(A:Color N)
    (X:Fin 6→Gauge.Colour N Gauge.Smooth)(C:Gauge.Connection N Gauge.Smooth)
    (hx:∀I,Gauge.evColour p (X I)=diagonalScalars x I)
    (hv:∀I,Gauge.evColour p (Gauge.entryD Gauge.continuum μ (X I))=Y I)
    (hA:Gauge.evColour p (C μ)=A)(I:Fin 6):
    Gauge.evColour p (Gauge.physicalD C μ (X I))=generalJet x Y A I:=by
  rw [evaluate_physicalD,hx,hv,hA,generalJet]

theorem arbitrary_vacuum_velocity_minimum {N:ℕ}{g:ℝ}(hg:g≠0)(x:Positions N)
    {Y:Scalars N}(hY:HermitianScalars Y)(hv:IsVacuumVelocity g x Y):
    ∃(K:Color N)(R:Scalars N)(v:Positions N), K.IsHermitian ∧ HermitianScalars R ∧
      (∀I,Y I=gaugeVariation x K I+R I) ∧
      (∀I J,Commute (diagonalScalars x J) (R I)) ∧
      (∀I J,Commute (R I) (R J)) ∧ GaugeEquivalent R (diagonalScalars v) ∧
      IsLeast {e:ℝ|∃A:Color N,A.IsHermitian∧e=generalEnergy g x Y A} (flatEnergy g v) ∧
      (∀A:Color N,generalEnergy g x Y A=flatEnergy g v ↔ generalGauss x Y A=0):=by
  obtain ⟨K,R,hK,hR,hs,hb,hc⟩:=(integrable_velocity_iff hg x hY).mp hv
  obtain ⟨v,U,E⟩:=residual_spectrum_energy g R hR hc
  refine ⟨K,R,v,hK,hR,hs,hb,hc,U,?_,?_⟩
  · rw [←E];exact general_min hg x Y R hK hs hb
  · intro A;rw [←E];exact general_equal_gauss hg x Y R K A hs hb

#print axioms residual_spectrum_energy
#print axioms arbitrary_vacuum_velocity_minimum
end AdS5CFT4.Moduli.CoulombKinetic
