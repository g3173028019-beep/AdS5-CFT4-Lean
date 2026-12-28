import AdS5CFT4.Gauge.VaidyaNullDust
/-! Actual two normalized radial null congruences. The transverse
expansions are contractions of the original covariant derivatives
of the null one-forms on the three Cartesian screen directions.
Their positive-area and focusing signs are not inferred from static
horizon intuition. The outgoing field has nonaffinity F_r/2. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya
open Real AdS5CFT4.Moduli.Black Ix
def outCov (L:ℝ) (m:ℝ→ℝ) (t r:ℝ) (a:Ix):ℝ:=
  sum5 (fun b=>dynamicMetric L m t r a b*outgoing (f L (m t) r) b)
def inCov (L:ℝ) (m:ℝ→ℝ) (t r:ℝ) (a:Ix):ℝ:=
  sum5 (fun b=>dynamicMetric L m t r a b*incoming b)
theorem outCov_components (L:ℝ) (m:ℝ→ℝ) (t r:ℝ) (a:Ix):
    outCov L m t r a=match a with | v=> -f L (m t) r/2 | Ix.r=>1 | x _=>0:=by
  cases a <;>simp [outCov,sum5,dynamicMetric,metric,outgoing] <;>ring
theorem inCov_components (L:ℝ) (m:ℝ→ℝ) (t r:ℝ) (a:Ix):
    inCov L m t r a=if a=v then -1 else 0:=by
  cases a <;>simp [inCov,sum5,dynamicMetric,metric,incoming]
theorem actual_null_norm (L r F:ℝ):
    pair (metric L r F) (outgoing F) incoming= -1:=by simp [pair,sum5,metric,outgoing,incoming]
def covD (L:ℝ) (m:ℝ→ℝ) (N:ℝ→ℝ→Ix→ℝ) (t r:ℝ) (a b:Ix):ℝ:=
  coordD (fun s u=>N s u b) t r a-
    sum5 (fun k=>actualConnection L m t r k a b*N t r k)
def expansion (L:ℝ) (m:ℝ→ℝ) (N:ℝ→ℝ→Ix→ℝ) (t r:ℝ):ℝ:=
  ∑i:Fin 3,∑j:Fin 3,dynamicInverse L m t r (x i) (x j)*covD L m N t r (x i) (x j)
theorem screen_cov_out {L r t:ℝ} (hl:0<L) (hr:0<r) {m d:ℝ→ℝ}
    (D:HasDerivAt m (d t) t) (i j:Fin 3):
    covD L m (outCov L m) t r (x i) (x j)=if i=j then f L (m t) r*r/(2*L^2) else 0:=by
  unfold covD
  simp_rw [actual_connection hl hr D,outCov_components]
  simp [sum5,coordD,connection,coeff]
  split_ifs <;>ring
theorem screen_cov_in {L r t:ℝ} (hl:0<L) (hr:0<r) {m d:ℝ→ℝ}
    (D:HasDerivAt m (d t) t) (i j:Fin 3):
    covD L m (inCov L m) t r (x i) (x j)=if i=j then -r/L^2 else 0:=by
  unfold covD
  simp_rw [actual_connection hl hr D,inCov_components]
  simp [sum5,coordD,connection,coeff]
theorem actual_expansions {L r t:ℝ} (hl:0<L) (hr:0<r) {m d:ℝ→ℝ}
    (D:HasDerivAt m (d t) t):
    expansion L m (outCov L m) t r=3*f L (m t) r/(2*r) ∧
      expansion L m (inCov L m) t r= -3/r:=by
  unfold expansion dynamicInverse
  simp_rw [screen_cov_out hl hr D,screen_cov_in hl hr D]
  simp [inverse,ite_mul,mul_ite]
  constructor <;>field_simp [hl.ne',hr.ne'] <;>ring
def outField (L:ℝ) (m:ℝ→ℝ) (t r:ℝ):Ix→ℝ:=outgoing (f L (m t) r)
def outAcceleration (L:ℝ) (m:ℝ→ℝ) (t r:ℝ) (a:Ix):ℝ:=
  sum5 (fun b=>outField L m t r b*coordD (fun s u=>outField L m s u a) t r b+
    sum5 (fun c=>actualConnection L m t r a b c*outField L m t r b*outField L m t r c))
theorem outgoing_nonaffinity {L r t:ℝ} (hl:0<L) (hr:0<r) {m d:ℝ→ℝ}
    (D:HasDerivAt m (d t) t) (a:Ix):
    outAcceleration L m t r a=fr L (m t) r/2*outField L m t r a:=by
  unfold outAcceleration
  simp_rw [actual_connection hl hr D]
  have V:deriv (fun s=>f L (m s) r/2) t=fv L (d t) r/2:=((f_v D hl hr).div_const 2).deriv
  have R:deriv (fun u=>f L (m t) u/2) r=fr L (m t) r/2:=((f_r L (m t) hr).div_const 2).deriv
  cases a <;>simp [sum5,outField,coordD,outgoing,connection,coeff,V,R] <;>ring
#print axioms actual_null_norm
#print axioms actual_expansions
#print axioms outgoing_nonaffinity
end AdS5CFT4.Gauge.Vaidya
