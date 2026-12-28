import AdS5CFT4.Perturbative.QSCResonantPairGauge

/-! The literal resonant shear is a true charge-preserving mixed-Q
gauge transformation. Its lower weight contribution is suppressed
by the actual z^(−Δ) factor, so the original common leading basis
and charge normalization, as well as transport, stay unchanged. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

theorem shear_powerNormalized_other(d:ℝ)(M:Mat4)(t z:ℂ)(a i:Fin 4)(I0:i≠0):
    powerNormalized kinM (kinH d) (M*pairShear t) z a i=
      powerNormalized kinM (kinH d) M z a i:=by
  unfold powerNormalized
  rw [pairShear_entry,ite_eq_right I0,add_zero]

theorem shear_powerNormalized_first(d:ℝ)(M:Mat4)(t z:ℂ)(Z:z≠0)(a:Fin 4):
    powerNormalized kinM (kinH d) (M*pairShear t) z a 0=
      powerNormalized kinM (kinH d) M z a 0+
      t*(z^(((-d:ℝ):ℂ))*powerNormalized kinM (kinH d) M z a 2):=by
  unfold powerNormalized
  rw [pairShear_entry,ite_eq_left rfl]
  have E:(((-d:ℝ):ℂ))=(kinH d 2-kinM a)-(kinH d 0-kinM a):=by
    simp [kinH,Complex.ofReal_neg]
    ring
  rw [E,cpow_sub (kinH d 2-kinM a) (kinH d 0-kinM a) Z]
  let A:=z^(kinH d 2-kinM a)
  let B:=z^(kinH d 0-kinM a)
  have A0:A≠0:=cpow_ne_zero_iff.mpr (Or.inl Z)
  have B0:B≠0:=cpow_ne_zero_iff.mpr (Or.inl Z)
  change (M a 0+t*M a 2)/B=M a 0/B+t*(A/B*(M a 2/A))
  field_simp [A0,B0]

theorem shear_common_limit {d:ℝ}{X:KonishiUpperData d}(S:KonishiMixedSolution X)
    (D:4<d)(t z:ℂ)(Z:Above (max 1 S.asymHeight) z):
    Tendsto (fun n=>powerNormalized kinM (kinH d) (S.Q (rising z n)*pairShear t) (rising z n))
      atTop (𝓝 (kinLeading (X.reducedP 0) d)):=by
  have Z0:High 1 z:=by
    have K:1<z.im:=(le_max_left _ _).trans_lt Z
    exact ⟨K,by simpa using K⟩
  have H:=S.commonLeading z ((le_max_right _ _).trans_lt Z)
  have P:=negative_power_zero (rising z) (vertical_inverse_tendsto z 1 Z0) (-d) (by linarith)
  apply tendsto_pi_nhds.mpr
  intro a
  apply tendsto_pi_nhds.mpr
  intro i
  have B(j:Fin 4):Tendsto
    (fun n=>powerNormalized kinM (kinH d) (S.Q (rising z n)) (rising z n) a j)
    atTop (𝓝 (kinLeading (X.reducedP 0) d a j)):=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp H a) j
  by_cases E:i=0
  · subst i
    have L: Tendsto (fun n=>powerNormalized kinM (kinH d) (S.Q (rising z n)) (rising z n) a 0+
      t*((rising z n)^(((-d:ℝ):ℂ))*powerNormalized kinM (kinH d) (S.Q (rising z n)) (rising z n) a 2))
        atTop (𝓝 (kinLeading (X.reducedP 0) d a 0)):=by
      simpa only [zero_mul,mul_zero,add_zero] using (B 0).add ((P.mul (B 2)).const_mul t)
    apply L.congr
    intro n
    exact (shear_powerNormalized_first d _ t _ (high_nonzero _ _ (high_rising _ _ Z0 n)) a).symm
  · apply (B i).congr
    intro n
    exact (shear_powerNormalized_other d _ t _ a i E).symm

def shearMixed {d:ℝ}{X:KonishiUpperData d}(S:KonishiMixedSolution X)(D:4<d)(t:ℂ):KonishiMixedSolution X where
  Q:=fun z=>S.Q z*pairShear t
  upperHolomorphic:=fun z Z=>matrixDiff_mul S.Q (fun _=>pairShear t) z
    (S.upperHolomorphic z Z) (matrixDiff_const _ _)
  physicalTransport:=by
    intro u U
    change S.Q (u-I/2)*pairShear t=MixedQ.U (X.P u) (X.R u)*(S.Q (u+I/2)*pairShear t)
    have H:=S.physicalTransport u U
    unfold lower upper at H
    rw [H,Matrix.mul_assoc]
  determinant:=by
    intro z Z
    rw [det_mul,pairShear_det,mul_one,S.determinant z Z]
  asymHeight:=max 1 S.asymHeight
  commonLeading:=shear_common_limit S D t

#print axioms shear_common_limit
#print axioms shearMixed
end AdS5CFT4.Perturbative.QSC.MixedQ
