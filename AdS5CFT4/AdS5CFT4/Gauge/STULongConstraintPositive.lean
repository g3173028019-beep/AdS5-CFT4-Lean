import AdS5CFT4.Gauge.STULongConstraintSolve
import AdS5CFT4.Gauge.STULongRationalJets
/-! No coordinate constraint singularity on the actual positive-T
STU exterior for real growth parameter s and real k≠0.
This is a constraint invertibility result, explicitly *not* a
proof of stable dynamics; a scalar negative mode can still exist. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
theorem pair_coeff{Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i):
    pPoly Q r*c Q r=bPoly Q r 0*bPoly Q r 1+
      bPoly Q r 0*bPoly Q r 2+bPoly Q r 1*bPoly Q r 2:=by
  unfold c pPoly bPoly Moduli.STU.P w
  field_simp [(Bpos rp qp 0).ne',(Bpos rp qp 1).ne',(Bpos rp qp 2).ne'] <;>ring
theorem exterior_aprime{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    0<DD Q (horizonM Q h) r:=by
  have rp:=hp.trans hr
  have H:pPoly Q h*c Q h-horizonM Q h=h^4*(2+STUTensor.s1 Q h-STUTensor.s3 Q h):=by
    rw [pair_coeff hp qp]
    unfold bPoly horizonM Moduli.STU.P Moduli.STU.B STUTensor.s1 STUTensor.s3 STUTensor.a
    field_simp [hp.ne'] <;>ring
  have A:0<pPoly Q h*c Q h-horizonM Q h:=by rw [H];positivity
  have B (i:N):bPoly Q h i<bPoly Q r i:=by unfold bPoly Moduli.STU.B; nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]
  have C (i j:N):bPoly Q h i*bPoly Q h j<bPoly Q r i*bPoly Q r j:=
    mul_lt_mul (B i) (B j).le (Bpos hp qp j) (Bpos rp qp i).le
  rw [pair_coeff hp qp] at A
  have X:=pair_coeff rp qp
  unfold DD
  rw [X]
  have Y:0<bPoly Q r 0*bPoly Q r 1+bPoly Q r 0*bPoly Q r 2+bPoly Q r 1*bPoly Q r 2-horizonM Q h:=by
    linarith [C 0 1,C 0 2,C 1 2]
  positivity
theorem cp_real_nonzero(M:Base)(B:BgJet)(α:0<radialAlpha M B)(γ:0<radialGamma M B)(s k:ℝ)(hk:k≠0):
    conDet M B (s:ℂ) (Complex.I*(k:ℂ))≠0:=by
  have E:conDet M B (s:ℂ) (Complex.I*(k:ℂ))=
    ((-(radialAlpha M B)*k^2/M.C-(radialGamma M B)*s^2/M.A:ℝ):ℂ):=by
    unfold conDet
    push_cast
    rw [mul_pow,Complex.I_sq]
    ring
  rw [E]
  apply ofReal_ne_zero.mpr
  have X:0<radialAlpha M B*k^2/M.C:=by positivity [sq_pos_of_ne_zero hk,M.Cpos]
  have Y:0≤radialGamma M B*s^2/M.A:=by positivity [M.Apos]
  rw [show -(radialAlpha M B)*k^2/M.C= -(radialAlpha M B*k^2/M.C) by ring]
  exact (show -(radialAlpha M B*k^2/M.C)-radialGamma M B*s^2/M.A<0 by linarith).ne
theorem physical_ap{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):0<aPoly Q (horizonM Q h) r:=by
  have U:h/r∈STUHelicalExterior.ex:=⟨div_pos hp (hp.trans hr),(div_lt_one (hp.trans hr)).mpr hr⟩
  have F:=STUHelicalExterior.physical_f_pos hp qp temp U
  have E:h/(h/r)=r:=by field_simp [hp.ne',(hp.trans hr).ne']
  rw [E] at F
  unfold fEF at F
  exact (div_pos_iff_of_pos_right (by positivity [root_pos Q r])).mp F
theorem actual_exterior_constraint_nonsingular{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s k:ℝ)(hk:k≠0):
    let ap:=physical_ap hp hr qp temp
    conDet (rationalBase Q (horizonM Q h) r (hp.trans hr) qp ap)
      (physicalBGJet Q (horizonM Q h) r) (s:ℂ) (Complex.I*k)≠0:=by
  dsimp only
  apply cp_real_nonzero
  · unfold radialAlpha
    exact div_pos (exterior_aprime hp hr qp temp) (physical_ap hp hr qp temp)
  · unfold radialGamma
    change 0<PD Q r/pPoly Q r
    unfold PD c w
    positivity [hp.trans hr,Ppos (hp.trans hr) qp,Bpos (hp.trans hr) qp 0,Bpos (hp.trans hr) qp 1,Bpos (hp.trans hr) qp 2]
  · exact hk
#print axioms exterior_aprime
#print axioms actual_exterior_constraint_nonsingular
end AdS5CFT4.Gauge.STULongDual
