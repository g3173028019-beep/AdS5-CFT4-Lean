import AdS5CFT4.Localization.KonishiLineColor
import AdS5CFT4.Localization.KonishiLineIntegral
/-! Leading finite-rank bulk-to-line data of the Konishi quadratic
singlet and the protected 20' direction. Keep the actual independent
ordered line measure, scalar normalization and finite rank. The free
propagator is κ/(distance²), κ=gYM²/(4π²) in Tr(TaTb)=δab/2.
No assertion about the exact interacting Konishi normalization or
the all-coupling defect Φ6 eigenoperator. -/
noncomputable section
open Real Filter MeasureTheory Set
namespace AdS5CFT4.Localization.KonishiLine
open DefectWeak

def bulkNorm(N:ℕ)(κ:ℝ)(w:Fin 6→ℝ):ℝ:=κ*sqrt (localTraceColor N*flavor w w)
def lineNorm(N:ℕ)(κ:ℝ):ℝ:=sqrt (κ*cas N (1/N))
def rawOne(N:ℕ)(κ:ℝ)(w:Fin 6→ℝ)(r z:ℝ):ℝ:=
  κ^2*w 5*lineTraceColor N*(∫t:ℝ,leg r z t*(∫u in Iio t,leg r z u))
def rawMixed(N:ℕ)(κ:ℝ)(w:Fin 6→ℝ)(r z t:ℝ):ℝ:=
  κ^2*w 5*lineTraceColor N*(leg r z t*((∫u in Iio t,leg r z u)+(∫u in Ioi t,leg r z u)))
def normOne(N:ℕ)(κ:ℝ)(w:Fin 6→ℝ)(r z:ℝ):ℝ:=rawOne N κ w r z/bulkNorm N κ w
def normMixed(N:ℕ)(κ:ℝ)(w:Fin 6→ℝ)(r z t:ℝ):ℝ:=rawMixed N κ w r z t/(bulkNorm N κ w*lineNorm N κ)

theorem rank_pos{N:ℕ}(H:1<N):0<d N:=by
  unfold d
  have A:(1:ℝ)<N:=by exact_mod_cast H
  nlinarith
theorem color_pos{N:ℕ}(H:1<N):0<cas N (1/N):=by
  rw [←line_su (by omega),lineTraceColor,local_su (by omega)]
  exact div_pos (half_pos (rank_pos H)) (by positivity)
theorem kon_bulk(N:ℕ)(H:1<N)(κ:ℝ):bulkNorm N κ kon=κ*sqrt (3*d N):=by
  unfold bulkNorm;rw [local_su (by omega),kon_norm];congr 2;ring
theorem bps_bulk(N:ℕ)(H:1<N)(κ:ℝ):bulkNorm N κ bps=κ*sqrt (5*d N/12):=by
  unfold bulkNorm;rw [local_su (by omega),protected_norm];congr 2;ring
theorem kon_bulk_pos{N:ℕ}(H:1<N){κ:ℝ}(K:0<κ):0<bulkNorm N κ kon:=by
  rw [kon_bulk N H];exact mul_pos K (sqrt_pos.mpr (mul_pos (by norm_num) (rank_pos H)))
theorem bps_bulk_pos{N:ℕ}(H:1<N){κ:ℝ}(K:0<κ):0<bulkNorm N κ bps:=by
  rw [bps_bulk N H];have P:=rank_pos H;exact mul_pos K (sqrt_pos.mpr (by positivity))
theorem line_pos{N:ℕ}(H:1<N){κ:ℝ}(K:0<κ):0<lineNorm N κ:=sqrt_pos.mpr (mul_pos K (color_pos H))

theorem raw_one_exact{N:ℕ}(H:1<N)(κ:ℝ)(w:Fin 6→ℝ){r:ℝ}(R:0<r)(z:ℝ):
    rawOne N κ w r z=κ^2*w 5*cas N (1/N)*π^2/(2*r^2):=by
  unfold rawOne
  rw [line_su (by omega),actual_ordered R z]
  ring
theorem raw_mixed_exact{N:ℕ}(H:1<N)(κ:ℝ)(w:Fin 6→ℝ){r:ℝ}(R:0<r)(z t:ℝ):
    rawMixed N κ w r z t=κ^2*w 5*cas N (1/N)*π/r*leg r z t:=by
  unfold rawMixed
  rw [line_su (by omega),insertion_glue R z t]
  ring

def aK(N:ℕ)(κ:ℝ):ℝ:=κ*(d N)*π^2/(4*N*sqrt (3*d N))
def bK(N:ℕ)(κ:ℝ):ℝ:=κ^2*cas N (1/N)*π/(bulkNorm N κ kon*lineNorm N κ)

theorem kon_identity{N:ℕ}(H:1<N){κ:ℝ}(K:0<κ){r:ℝ}(R:0<r)(z:ℝ):
    normOne N κ kon r z=aK N κ/r^2:=by
  unfold normOne aK
  rw [raw_one_exact H κ kon R,kon_bulk N H κ,source_kon,←line_su (by omega),lineTraceColor,local_su (by omega)]
  have A:0<sqrt (3*d N):=sqrt_pos.mpr (mul_pos (by norm_num) (rank_pos H))
  field_simp [K.ne',R.ne',A.ne',show (N:ℝ)≠0 by positivity]
  ring
theorem kon_boe{N:ℕ}(H:1<N){κ r:ℝ}(K:0<κ)(R:0<r)(z t:ℝ):
    normMixed N κ kon r z t=bK N κ/(r*(r^2+(t-z)^2)):=by
  unfold normMixed bK
  rw [raw_mixed_exact H κ kon R,source_kon]
  unfold leg
  field_simp [R.ne',(kon_bulk_pos H K).ne',(line_pos H K).ne',show r^2+(t-z)^2≠0 by positivity] <;> ring

theorem bK_pos{N:ℕ}(H:1<N){κ:ℝ}(K:0<κ):0<bK N κ:=by
  unfold bK
  exact div_pos (mul_pos (mul_pos (pow_pos K _) (color_pos H)) pi_pos) (mul_pos (kon_bulk_pos H K) (line_pos H K))
theorem bK_squared{N:ℕ}(H:1<N){κ:ℝ}(K:0<κ):
    (bK N κ)^2=π^2*κ/(6*N):=by
  unfold bK
  rw [kon_bulk N H κ]
  unfold lineNorm
  have P:=rank_pos H
  simp only [div_pow,mul_pow,Real.sq_sqrt (show 0≤3*d N by positivity),Real.sq_sqrt (mul_pos K (color_pos H)).le]
  rw [←line_su (by omega),lineTraceColor,local_su (by omega)]
  field_simp [P.ne',K.ne',show (N:ℝ)≠0 by positivity]
  ring

theorem protected_comparison{N:ℕ}(H:1<N){κ r:ℝ}(K:0<κ)(R:0<r)(z:ℝ):
    (normOne N κ bps r z)^2=5*(normOne N κ kon r z)^2:=by
  unfold normOne
  rw [raw_one_exact H κ bps R,raw_one_exact H κ kon R,bps_bulk N H κ,kon_bulk N H κ,source_kon,source_protected]
  have P:=rank_pos H
  simp only [div_pow,mul_pow,Real.sq_sqrt (show 0≤5*d N/12 by positivity),Real.sq_sqrt (show 0≤3*d N by positivity)]
  field_simp [P.ne',K.ne',R.ne']
  ring
theorem protected_mixed_comparison{N:ℕ}(H:1<N){κ r:ℝ}(K:0<κ)(R:0<r)(z t:ℝ):
    (normMixed N κ bps r z t)^2=5*(normMixed N κ kon r z t)^2:=by
  unfold normMixed
  rw [raw_mixed_exact H κ bps R,raw_mixed_exact H κ kon R,bps_bulk N H κ,kon_bulk N H κ,source_kon,source_protected]
  have P:=rank_pos H
  simp only [div_pow,mul_pow,Real.sq_sqrt (show 0≤5*d N/12 by positivity),Real.sq_sqrt (show 0≤3*d N by positivity)]
  field_simp [P.ne',K.ne',R.ne',(line_pos H K).ne']
  ring

#print axioms kon_identity
#print axioms kon_boe
#print axioms bK_squared
#print axioms protected_comparison
#print axioms protected_mixed_comparison
end AdS5CFT4.Localization.KonishiLine
