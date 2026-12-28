import AdS5CFT4.SUSY.BPSClusterProjector
/-! Actual moving zero-gap cluster derivative. Its effective supercharge
is not the unprojected derivative: the genuinely isolated moving
projection removes all transitions to the exterior. The compressed Q jet
is obtained from actual product differentiation and literal commuting
projector identities. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

lemma projected_zero_derivative(A P:ℝ→Mat J)(t:ℝ)(D X:Mat J)
    (dA:HasDerivAt A D t)(dP:HasDerivAt P X t)(Z:A t*P t=0)
    (C:∀ᶠ s in 𝓝 t,A s*P s=P s*A s)(I:∀ᶠ s in 𝓝 t,P s*P s=P s):
    HasDerivAt (fun s=>A s*P s) (P t*D*P t) t:=by
  have L:P t*A t=0:=C.self_of_nhds.symm.trans Z
  have V:HasDerivAt (fun s=>P s*A s*P s) ((X*A t+P t*D)*P t+P t*A t*X) t:=((dP.mul dA).mul dP)
  have E:(X*A t+P t*D)*P t+P t*A t*X=P t*D*P t:=by
    rw [add_mul,Matrix.mul_assoc X (A t) (P t),Z,L,mul_zero,zero_mul,zero_add,add_zero]
  rw [E] at V
  apply V.congr_of_eventuallyEq
  filter_upwards [C,I] with s c i
  calc
    A s*P s=P s*A s:=c
    _=P s*(P s*A s):=by rw [←Matrix.mul_assoc,i]
    _=P s*(A s*P s):=by rw [c]
    _=_:=by rw [Matrix.mul_assoc]

lemma actual_gap_derivative(Q:ℝ→Mat J)(t:ℝ)(D:Mat J)(dQ:HasDerivAt Q D t):
    HasDerivAt (fun s=>BPSGap (Q s))
      (star D*Q t+star (Q t)*D+(D*star (Q t)+Q t*star D)) t:=by
  have S:=starMatrixCLM.hasFDerivAt.comp_hasDerivAt t dQ
  exact (S.mul dQ).add (dQ.mul S)

lemma actual_gapDirac_derivative(Q:ℝ→Mat J)(t:ℝ)(D:Mat J)(dQ:HasDerivAt Q D t):
    HasDerivAt (fun s=>gapDirac (Q s)) (gapDirac D) t:=by
  have S:HasDerivAt (fun s=>star (Q s)) (star D) t:=
    (starMatrixCLM (J:=J)).hasFDerivAt.comp_hasDerivAt t dQ
  exact dQ.add S

def zeroProjector(Q:Mat J)(r:ℝ):Mat J:=projector (BPSGap Q) 0 r

def projectedCharge(Q:Mat J)(r:ℝ):Mat J:=Q*zeroProjector Q r

def projectedDirac(Q:Mat J)(r:ℝ):Mat J:=gapDirac Q*zeroProjector Q r

def effectiveCharge(Q D:Mat J)(r:ℝ):Mat J:=zeroProjector Q r*D*zeroProjector Q r

theorem actual_projected_charge_jet(Q:ℝ→Mat J)(t:ℝ)(D:Mat J)(dQ:HasDerivAt Q D t)
    (N:∀s,Q s*Q s=0)(r:ℝ)(hr:0<r)(G:contourFree (BPSGap (Q t)) 0 r)
    (Z:BPSGap (Q t)*zeroProjector (Q t) r=0):
    HasDerivAt (fun s=>projectedCharge (Q s) r) (effectiveCharge (Q t) D r) t ∧
    HasDerivAt (fun s=>projectedDirac (Q s) r) (effectiveCharge (Q t) (gapDirac D) r) t ∧
    (∀ᶠ s in 𝓝 t,contourFree (BPSGap (Q s)) 0 r ∧
      projectedCharge (Q s) r*projectedCharge (Q s) r=0 ∧
      projectedDirac (Q s) r*projectedDirac (Q s) r=BPSGap (Q s)*zeroProjector (Q s) r) :=by
  let P:=fun s=>zeroProjector (Q s) r
  let H:=fun s=>BPSGap (Q s)
  let A:=fun s=>gapDirac (Q s)
  have dH:=actual_gap_derivative Q t D dQ
  have V:∀ᶠ s in 𝓝 t,contourFree (H s) 0 r:=dH.continuousAt.tendsto.eventually ((free_open 0 r).mem_nhds G)
  have dP:=actual_projector_derivative H t _ dH 0 r hr.le G
  have I:∀ᶠ s in 𝓝 t,P s*P s=P s:=V.mono fun s h=>
    actual_idempotent (actual_gap_hermitian (Q s)) 0 r hr
      ((physical_contour_free_iff (actual_gap_hermitian (Q s)) 0 r).mp h)
  have C:∀ᶠ s in 𝓝 t,Q s*P s=P s*Q s:=V.mono fun s h=>
    actual_commuting_projection (actual_gap_hermitian (Q s)) (Q s) (actual_Q_commutes_gap _ (N s)) 0 r hr h
  have CA:∀ᶠ s in 𝓝 t,A s*P s=P s*A s:=V.mono fun s h=>
    actual_commuting_projection (actual_gap_hermitian (Q s)) (A s) (actual_D_commutes_gap _ (N s)) 0 r hr h
  have dA:=actual_gapDirac_derivative Q t D dQ
  refine ⟨projected_zero_derivative Q P t D _ dQ dP (gap_null_matrix _ _ Z).1 C I,
    projected_zero_derivative A P t (gapDirac D) _ dA dP (actual_gapDirac_null _ _ Z) CA I,?_⟩
  filter_upwards [V,I,C,CA] with s hs i c a
  refine ⟨hs,?_,?_⟩
  · change (Q s*P s)*(Q s*P s)=0
    calc
      _=Q s*(P s*Q s)*P s:=by noncomm_ring
      _=(Q s*Q s)*(P s*P s):=by rw [←c];noncomm_ring
      _=0:=by rw [N s,zero_mul]
  · change (A s*P s)*(A s*P s)=H s*P s
    calc
      _=A s*(P s*A s)*P s:=by noncomm_ring
      _=(A s*A s)*(P s*P s):=by rw [←a];noncomm_ring
      _=_:=by rw [i,gap_dirac_square _ (N s)]

#print axioms projected_zero_derivative
#print axioms actual_gap_derivative
#print axioms actual_projected_charge_jet
end AdS5CFT4.SUSY.Riesz
