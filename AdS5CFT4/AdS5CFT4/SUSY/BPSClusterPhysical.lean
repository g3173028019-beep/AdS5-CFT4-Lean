import AdS5CFT4.SUSY.BPSClusterOpeningBound
/-! Bind the gap jet to the standard selected PSU(2,2|4) index root
normalization. The earlier actual algebra `IndexQ.hamiltonian` gives
Δ−2j_L−ΣR_i=2{Q,Q†} on a center-free physical representation.
Here the actual smooth finite physical matrix representation of that
relation is explicitly supplied, not constructed for arbitrary SYM. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

def indexChargeGap(Δ JL R:Mat J):Mat J:=Δ-(2:ℝ)•JL-R

theorem actual_index_gap_opening(Q Δ JL R:ℝ→Mat J)(t:ℝ)(D:Mat J)
    (dQ:HasDerivAt Q D t)(N:∀s,Q s*Q s=0)
    (physicalRoot:∀s,indexChargeGap (Δ s) (JL s) (R s)=(2:ℝ)•BPSGap (Q s)):
    ∃r>0,contourFree (BPSGap (Q t)) 0 r ∧
      indexChargeGap (Δ t) (JL t) (R t)*zeroProjector (Q t) r=0 ∧
      let q:=effectiveCharge (Q t) D r
      q*q=0 ∧ Tendsto (fun s=>(((s-t)^2)⁻¹:ℝ) •
        (indexChargeGap (Δ s) (JL s) (R s)*zeroProjector (Q s) r))
        (𝓝[≠] t) (𝓝 ((2:ℝ)•BPSGap q)):=by
  obtain ⟨r,hr,G,Z,A,_,T⟩:=actual_finite_shortening_opening Q t D dQ N
  refine ⟨r,hr,G,?_,A,?_⟩
  · rw [physicalRoot,Matrix.smul_mul,Z,smul_zero]
  · apply ((continuous_const_smul (2:ℝ)).continuousAt.tendsto.comp T).congr'
    filter_upwards with s
    change (2:ℝ)•(((s-t)^2)⁻¹:ℝ) • (BPSGap (Q s)*zeroProjector (Q s) r)=_
    rw [physicalRoot,Matrix.smul_mul,smul_smul,smul_smul,mul_comm]

theorem actual_positive_sector_supertrace(Γ q P:Mat J)(S:star Γ=Γ)(O:OddFor Γ q)(N:q*q=0)
    (C:gapDirac q*P=P*gapDirac q)(e:ℝ)(E:e≠0)(H:BPSGap q*P=(e:ℂ)•P):
    (Γ*P).trace=0:=by
  let D:=gapDirac q
  have H2:D*D*P=(e:ℂ)•P:=by rw [gap_dirac_square q N,H]
  have A:=gapDirac_odd Γ q S O
  unfold OddFor at A
  change Γ*D= -(D*Γ) at A
  have T:(Γ*(D*D)*P).trace= -(Γ*(D*D)*P).trace:=by
    calc
      _=(Γ*D*(D*P)).trace:=by rw [←Matrix.mul_assoc];noncomm_ring
      _=((D*P)*(Γ*D)).trace:=Matrix.trace_mul_comm _ _
      _= -(D*P*(D*Γ)).trace:=by rw [A,Matrix.mul_neg,trace_neg]
      _= -(D*(P*D)*Γ).trace:=by congr 2 <;> noncomm_ring
      _= -(D*(D*P)*Γ).trace:=by rw [←C]
      _= -(Γ*(D*D*P)).trace:=by rw [←Matrix.mul_assoc,Matrix.trace_mul_comm]
      _=_:=by congr 2 <;> noncomm_ring
  have B:(Γ*(D*D)*P).trace=0:=by linear_combination T/2
  have F:(e:ℂ)≠0:=by exact_mod_cast E
  rw [Matrix.mul_assoc Γ (D*D) P,H2,Matrix.mul_smul,trace_smul,smul_eq_mul] at B
  exact (mul_eq_zero.mp B).resolve_left F

#print axioms actual_index_gap_opening
#print axioms actual_positive_sector_supertrace
end AdS5CFT4.SUSY.Riesz
