import AdS5CFT4.Protected.ShadowScalarOPE

/-! True Euclidean scalar conformal partial-wave overlap, with
real exchanged dimension 0<Δ<4, equal external weights in each
pair. Four weights a,a,b,b with a=Δ/2, b=2−a. On each region
where one insertion is furthest, spread that omitted weight
across the opposite pair; the majorant is a sum of four
independently integrable star–triangle kernels. This avoids
assuming convergence of the dynamical OPE or closing a spectral
contour. -/
noncomputable section
namespace AdS5CFT4.Protected.Shadow
open Real MeasureTheory
open AdS5CFT4.Protected.Witten (E)

def waveRaw(a b:ℝ)(p q r s y:E 4):ℝ:=
    distRiesz a p y*distRiesz a q y*distRiesz b r y*distRiesz b s y
def waveMajor(a b:ℝ)(p q r s y:E 4):ℝ:=
    tripleRiesz a (b+a/2) (b+a/2) q r s y +
    tripleRiesz a (b+a/2) (b+a/2) p r s y +
    tripleRiesz (a+b/2) (a+b/2) b p q s y +
    tripleRiesz (a+b/2) (a+b/2) b p q r y
lemma raw_nonneg(a b:ℝ)(p q r s y:E 4):0≤waveRaw a b p q r s y:=by unfold waveRaw distRiesz;positivity
lemma tri_nonneg(a b c:ℝ)(p q r y:E 4):0≤tripleRiesz a b c p q r y:=by unfold tripleRiesz distRiesz;positivity
lemma spread(a b:ℝ)(ha:0<a)(A B C:ℝ)(hA:0<A)(hB:0<B)(hC:0<C)(hAB:B≤A)(hAC:C≤A):
    A^(-2*a)*B^(-2*b)*C^(-2*b)≤B^(-2*(b+a/2))*C^(-2*(b+a/2)):=by
  have I:=Real.rpow_le_rpow_of_nonpos hB hAB (show -a≤0 by linarith)
  have J:=Real.rpow_le_rpow_of_nonpos hC hAC (show -a≤0 by linarith)
  rw [show -2*a=(-a)+(-a) by ring,Real.rpow_add hA]
  calc _ ≤ (B^(-a)*C^(-a))*B^(-2*b)*C^(-2*b):=by gcongr
       _=(B^(-2*b)*B^(-a))*(C^(-2*b)*C^(-a)):=by ring
       _=_:=by rw [←Real.rpow_add hB,←Real.rpow_add hC];congr 1 <;> congr 1 <;> ring
lemma omit_first(a b:ℝ)(ha:0<a)(p q r s y:E 4)(hr:y≠r)(hs:y≠s)
    (hpr:dist y r≤dist y p)(hps:dist y s≤dist y p):
    waveRaw a b p q r s y≤tripleRiesz a (b+a/2) (b+a/2) q r s y:=by
  have I:=spread a b ha (dist y p) (dist y r) (dist y s) (lt_of_lt_of_le (dist_pos.mpr hr) hpr)
      (dist_pos.mpr hr) (dist_pos.mpr hs) hpr hps
  unfold waveRaw tripleRiesz distRiesz
  calc _=(dist y q)^(-2*a)*((dist y p)^(-2*a)*(dist y r)^(-2*b)*(dist y s)^(-2*b)):=by ring
       _≤(dist y q)^(-2*a)*((dist y r)^(-2*(b+a/2))*(dist y s)^(-2*(b+a/2))):=mul_le_mul_of_nonneg_left I (by positivity)
       _=_:=by ring
lemma omit_third(a b:ℝ)(hb:0<b)(p q r s y:E 4)(hp:y≠p)(hq:y≠q)
    (hrp:dist y p≤dist y r)(hrq:dist y q≤dist y r):
    waveRaw a b p q r s y≤tripleRiesz (a+b/2) (a+b/2) b p q s y:=by
  have I:=omit_first b a hb r s p q y hp hq hrp hrq
  unfold waveRaw tripleRiesz at I ⊢
  calc _=distRiesz b r y*distRiesz b s y*distRiesz a p y*distRiesz a q y:=by ring
       _≤distRiesz b s y*distRiesz (a+b/2) p y*distRiesz (a+b/2) q y:=I
       _=_:=by ring
lemma swapFirst(a b:ℝ)(p q r s y:E 4):waveRaw a b p q r s y=waveRaw a b q p r s y:=by unfold waveRaw;ring
lemma swapSecond(a b:ℝ)(p q r s y:E 4):waveRaw a b p q r s y=waveRaw a b p q s r y:=by unfold waveRaw;ring
lemma majorize(a b:ℝ)(ha:0<a)(hb:0<b)(p q r s y:E 4)
    (hp:y≠p)(hq:y≠q)(hr:y≠r)(hs:y≠s):waveRaw a b p q r s y≤waveMajor a b p q r s y:=by
  have T1:=tri_nonneg a (b+a/2) (b+a/2) q r s y
  have T2:=tri_nonneg a (b+a/2) (b+a/2) p r s y
  have T3:=tri_nonneg (a+b/2) (a+b/2) b p q s y
  have T4:=tri_nonneg (a+b/2) (a+b/2) b p q r y
  unfold waveMajor
  by_cases P:dist y r≤dist y p ∧ dist y s≤dist y p
  · linarith [omit_first a b ha p q r s y hr hs P.1 P.2]
  by_cases Q:dist y r≤dist y q ∧ dist y s≤dist y q
  · have I:=omit_first a b ha q p r s y hr hs Q.1 Q.2
    rw [←swapFirst a b p q r s y] at I
    linarith
  have U:dist y p<dist y r ∨ dist y p<dist y s:=by simpa only [not_and_or,not_le] using P
  have V:dist y q<dist y r ∨ dist y q<dist y s:=by simpa only [not_and_or,not_le] using Q
  by_cases R:dist y r≤dist y s
  · have A:dist y p≤dist y s:=by rcases U with h|h <;> linarith
    have B:dist y q≤dist y s:=by rcases V with h|h <;> linarith
    have I:=omit_third a b hb p q s r y hp hq A B
    rw [←swapSecond a b p q r s y] at I
    linarith
  · have A:dist y p≤dist y r:=by rcases U with h|h <;> linarith
    have B:dist y q≤dist y r:=by rcases V with h|h <;> linarith
    linarith [omit_third a b hb p q r s y hp hq A B]
theorem actual_wave_L1(a b:ℝ)(ha:0<a)(hb:0<b)(hab:a+b=2)(p q r s:E 4)
    (hpq:p≠q)(hpr:p≠r)(hps:p≠s)(hqr:q≠r)(hqs:q≠s)(hrs:r≠s):Integrable (waveRaw a b p q r s):=by
  have I1:=actual_star_L1 (n:=4) a (b+a/2) (b+a/2) ha (by positivity) (by positivity)
    (by norm_num;linarith) (by norm_num;linarith) (by norm_num;linarith) (by norm_num;linarith) q r s hqr hqs hrs
  have I2:=actual_star_L1 (n:=4) a (b+a/2) (b+a/2) ha (by positivity) (by positivity)
    (by norm_num;linarith) (by norm_num;linarith) (by norm_num;linarith) (by norm_num;linarith) p r s hpr hps hrs
  have I3:=actual_star_L1 (n:=4) (a+b/2) (a+b/2) b (by positivity) (by positivity) hb
    (by norm_num;linarith) (by norm_num;linarith) (by norm_num;linarith) (by norm_num;linarith) p q s hpq hps hqs
  have I4:=actual_star_L1 (n:=4) (a+b/2) (a+b/2) b (by positivity) (by positivity) hb
    (by norm_num;linarith) (by norm_num;linarith) (by norm_num;linarith) (by norm_num;linarith) p q r hpq hpr hqr
  have J:Integrable (waveMajor a b p q r s):=((I1.add I2).add I3).add I4
  apply J.mono'
  · apply Measurable.aestronglyMeasurable
    unfold waveRaw distRiesz;fun_prop
  · filter_upwards [volume.ae_ne p,volume.ae_ne q,volume.ae_ne r,volume.ae_ne s] with y yp yq yr ys
    rw [Real.norm_eq_abs,abs_of_nonneg (raw_nonneg _ _ _ _ _ _ _)]
    exact majorize a b ha hb p q r s y yp yq yr ys
#print axioms actual_wave_L1
end AdS5CFT4.Protected.Shadow
