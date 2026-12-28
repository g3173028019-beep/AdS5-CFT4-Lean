import AdS5CFT4.Moduli.DiagonalCigarRead
import AdS5CFT4.SUSY.TwistSolitonMaxwell
/-! Literal five-dimensional Einstein tensor for the charged,
R-twisted spatial cigar. Reuse the now-proved generic diagonal
metric Ricci contraction from Moduli rather than the abandoned
25-component expansion. The original metric jets and actual
Maxwell stress were independently computed. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpatialSoliton
theorem actual_Einstein{L Q r:ℝ}(hL:0<L)(hQ:0<Q)(hr:r0 L Q<r)(i j:Ix):
 Ric (gDiag L r (K L (r0 L Q) r))
     (dgDiag L r (K L (r0 L Q) r) (DK L (r0 L Q) r))
     (ddgDiag L r (K L (r0 L Q) r) (DK L (r0 L Q) r) (DDK L (r0 L Q) r)) i j=
 traceSource L (gDiag L r (K L (r0 L Q) r)) (DA L Q r) i j:=by
 have H0:0<r0 L Q:=by unfold r0;positivity
 have HR:=lt_trans H0 hr
 have HK:0<K L (r0 L Q) r:=by unfold K;exact mul_pos (by positivity) (f_pos H0 hr)
 have B:baseR r (DK L (r0 L Q) r) (DDK L (r0 L Q) r)= -4/L^2+L^2*(DA L Q r)^2:=by
  unfold baseR DK DDK DA r0
  field_simp [hL.ne',HR.ne'] <;>ring
 have P:flatR r (K L (r0 L Q) r) (DK L (r0 L Q) r)= -4/L^2-L^2*(DA L Q r)^2/2:=by
  unfold flatR DK K f DA r0
  field_simp [hL.ne',HR.ne'] <;>ring
 rw [AdS5CFT4.Moduli.DiagonalRadial.lorentz_cigar_read hL HR HK,source_read hL HR HK,B,P]
 split_ifs <;>ring

#print axioms actual_Einstein
end AdS5CFT4.SUSY.SpatialSoliton
