import AdS5CFT4.Perturbative.CuspLadderRung

/-! Original ordered ladder diagrams on finite log-time
rectangle [0,T]×[0,S]. Each added outermost rung is measured
by a double interval integral of the smaller ladder packet.
First prove continuous integrands and the actual mixed jet
of this order-by-order recursion. No PDE is used as a
definition of the ladder integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open MeasureTheory intervalIntegral Set

def step (P F:ℝ×ℝ→ℝ)(z:ℝ×ℝ):ℝ:=
  ∫t in (0:ℝ)..z.1,∫s in (0:ℝ)..z.2,P (t,s)*F (t,s)

theorem inner_cont {P F:ℝ×ℝ→ℝ}(A:Continuous P)(B:Continuous F):
    Continuous (fun z:ℝ×ℝ=>∫s in (0:ℝ)..z.2,P (z.1,s)*F (z.1,s)):=by
  apply continuous_parametric_intervalIntegral_of_continuous _ continuous_snd
  exact (A.comp (continuous_fst.fst.prodMk continuous_snd)).mul
    (B.comp (continuous_fst.fst.prodMk continuous_snd))

theorem step_cont {P F:ℝ×ℝ→ℝ}(A:Continuous P)(B:Continuous F):
    Continuous (step P F):=by
  unfold step
  apply continuous_parametric_intervalIntegral_of_continuous _ continuous_fst
  exact (inner_cont A B).comp (continuous_snd.prodMk continuous_fst.snd)

def ladder(P:ℝ×ℝ→ℝ):ℕ→ℝ×ℝ→ℝ
  | 0=>fun _=>1
  | n+1=>step P (ladder P n)

theorem ladder_cont {P:ℝ×ℝ→ℝ}(A:Continuous P)(n:ℕ):Continuous (ladder P n):=by
  induction n with
  | zero=>exact continuous_const
  | succ n ih=>exact step_cont A ih

theorem rung_first_jet {P F:ℝ×ℝ→ℝ}(A:Continuous P)(B:Continuous F)(T S:ℝ):
    HasDerivAt (fun t=>step P F (t,S))
      (∫s in (0:ℝ)..S,P (T,s)*F (T,s)) T:=by
  have C:Continuous (fun t:ℝ=>∫s in (0:ℝ)..S,P (t,s)*F (t,s)):=by
    apply continuous_parametric_intervalIntegral_of_continuous' (a₀:=0) (b₀:=S)
    exact A.mul B
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
    (C.stronglyMeasurable.stronglyMeasurableAtFilter) (C.continuousAt)

theorem rung_mixed_jet {P F:ℝ×ℝ→ℝ}(A:Continuous P)(B:Continuous F)(T S:ℝ):
    HasDerivAt (fun s=>deriv (fun t=>step P F (t,s)) T) (P (T,S)*F (T,S)) S:=by
  have E:(fun s=>deriv (fun t=>step P F (t,s)) T)=
      (fun s=>∫u in (0:ℝ)..s,P (T,u)*F (T,u)):=by
    funext s;exact (rung_first_jet A B T s).deriv
  rw [E]
  have C:Continuous (fun s:ℝ=>P (T,s)*F (T,s)):=
    (A.mul B).comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
    (C.stronglyMeasurable.stronglyMeasurableAtFilter) C.continuousAt

theorem recursive_mixed_jet {P:ℝ×ℝ→ℝ}(A:Continuous P)(n:ℕ)(T S:ℝ):
    HasDerivAt (fun s=>deriv (fun t=>ladder P (n+1) (t,s)) T)
      (P (T,S)*ladder P n (T,S)) S:=
  rung_mixed_jet A (ladder_cont A n) T S

theorem boundary_ladder(P:ℝ×ℝ→ℝ)(n:ℕ)(T S:ℝ):
    ladder P (n+1) (0,S)=0 ∧ ladder P (n+1) (T,0)=0:=by
  simp [ladder,step]

#print axioms recursive_mixed_jet
#print axioms boundary_ladder
end AdS5CFT4.Perturbative.CuspLadder
