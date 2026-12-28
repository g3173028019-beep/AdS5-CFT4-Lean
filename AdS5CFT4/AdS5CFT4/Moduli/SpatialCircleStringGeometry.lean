import AdS5CFT4.Moduli.SpatialCirclePhase
/-! Actual static F1 pullback in the neutral AdS soliton. The two
noncompact flat directions retain the same warp as time, whereas
the radial metric opens into the spatial cigar. Constant dilaton and
classical string tension 1/(2πα′) are the supplied background inputs.
The optical length is calibrated using the actual local minimum radius,
not a formal confining potential defined from the expected answer. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle.String
open Real Set Matrix Filter
open scoped Topology BigOperators
abbrev Ix:=Fin 5

def horizontal(L r:ℝ):ℝ:=r^2/L^2
def vertical(H r:ℝ):ℝ:=1/Black.wcut H r

def optical(L H r dx dr:ℝ):ℝ:=
  sqrt ((horizontal L r*dx)^2+(vertical H r*dr)^2)

/-- Static worldsheet embedding jet: first tangent along physical time,
second tangent in one noncompact direction and radial direction. -/
def worldJet(dx dr:ℝ):Matrix Ix (Fin 2) ℝ:=
  !![1,0;0,dx;0,0;0,0;0,dr]

def pullbackMetric(L H r dx dr:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  (worldJet dx dr).transpose * Matrix.diagonal (metricDiag L H r) * worldJet dx dr

theorem actual_worldsheet_metric(L H r dx dr:ℝ):
    pullbackMetric L H r dx dr=
      !![-r^2/L^2,0;0,r^2/L^2*dx^2+dr^2/F L H r]:=by
  ext i j
  simp only [pullbackMetric,Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [worldJet,metricDiag,
      AdS5CFT4.SUSY.SpatialSoliton.gDiag,Fin.sum_univ_succ] <;> ring

theorem actual_NG_pullback {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(dx dr:ℝ):
    sqrt (-(pullbackMetric L H r dx dr).det)=optical L H r dx dr:=by
  rw [actual_worldsheet_metric,Matrix.det_fin_two_of]
  unfold optical horizontal vertical
  simp only [zero_mul,sub_zero]
  congr 1
  let w:=Black.wcut H r
  have wp:0<w:=Black.wcut_pos hp hr
  have h:F L H r=(r/L*w)^2:=(Black.black_cutoff_jet lp hp hr).2.1
  rw [h,show Black.wcut H r=w by rfl]
  field_simp [lp.ne',(hp.trans hr).ne',wp.ne']
  <;>ring

theorem wcut_le_one {H r:ℝ}(hp:0<H)(hr:H<r):Black.wcut H r≤1:=by
  unfold Black.wcut
  calc
    _≤sqrt (1:ℝ):=sqrt_le_sqrt (sub_le_self _ (pow_nonneg (div_nonneg hp.le (hp.trans hr).le) _))
    _=_:=sqrt_one

theorem wcut_mono {H m r:ℝ}(hp:0<H)(hm:H<m)(hr:m≤r):
    Black.wcut H m≤Black.wcut H r:=by
  have mp:=hp.trans hm
  have rp:=mp.trans_le hr
  have h:H/r≤H/m:=(div_le_div_iff₀ rp mp).mpr (mul_le_mul_of_nonneg_left hr hp.le)
  unfold Black.wcut
  apply sqrt_le_sqrt
  exact sub_le_sub_left (pow_le_pow_left₀ (by positivity : 0≤H/r) h 4) _

theorem vertical_ge_one {H r:ℝ}(hp:0<H)(hr:H<r):1≤vertical H r:=by
  unfold vertical
  exact (le_div_iff₀ (Black.wcut_pos hp hr)).mpr (by simpa using wcut_le_one hp hr)

theorem horizontal_mono {L m r:ℝ}(lp:0<L)(mp:0<m)(hr:m≤r):horizontal L m≤horizontal L r:=by
  unfold horizontal
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ mp.le hr 2) (sq_nonneg _)

/-- Exact pointwise optical bound for a monotonic radial graph.
This is stronger than the minimum-radius horizontal string tension:
the vertical term controls the UV mass subtraction uniformly. -/
theorem calibrated_speed {L H m r v:ℝ}(lp:0<L)(hp:0<H)(hm:H<m)(hr:m≤r)(vp:0≤v):
    horizontal L m*v+1-(m/r)^4 ≤ optical L H r v 1:=by
  let a:=horizontal L r
  let s:=horizontal L m
  let b:=vertical H r
  have mp:=hp.trans hm
  have rp:=mp.trans_le hr
  have ap:0<a:=by unfold a horizontal;positivity
  have sp:0<s:=by unfold s horizontal;positivity
  have b1:1≤b:=vertical_ge_one hp (hm.trans_le hr)
  let c:=s/a
  let d:=sqrt (1-c^2)
  have cp:0<c:=div_pos sp ap
  have cl:c≤1:=(div_le_one ap).mpr (horizontal_mono lp mp hr)
  have c2:c^2=(m/r)^4:=by
    unfold c s a horizontal
    field_simp [lp.ne',rp.ne']
    <;>ring
  have dnon:0≤d:=sqrt_nonneg _
  have hd:d^2=1-c^2:=sq_sqrt (sub_nonneg.mpr (pow_le_one₀ cp.le cl))
  have sumsq:c^2+d^2=1:=by linarith
  have d1:d≤1:=by
    change sqrt (1-c^2)≤1
    calc
      _≤sqrt (1:ℝ):=sqrt_le_sqrt (sub_le_self _ (sq_nonneg c))
      _=_:=sqrt_one
  have dd:1-(m/r)^4≤d:=by
    rw [←c2,←hd]
    nlinarith only [mul_nonneg dnon (sub_nonneg.mpr d1)]
  have bd:1-(m/r)^4≤b*d:=dd.trans (by simpa using mul_le_mul_of_nonneg_right b1 dnon)
  have srel:s=a*c:=by unfold c;field_simp [ap.ne']
  have identity:(s*v+b*d)^2+(d*(a*v)-c*b)^2=(a*v)^2+b^2:=by
    rw [srel]
    calc
      _=(c^2+d^2)*((a*v)^2+b^2):=by ring
      _=_:=by rw [sumsq,one_mul]
  have leftnon:0≤s*v+b*d:=by positivity [show 0≤b by linarith]
  have cmp:s*v+b*d≤sqrt ((a*v)^2+b^2):=by
    apply (sq_le_sq₀ leftnon (sqrt_nonneg _)).mp
    rw [sq_sqrt (by positivity)]
    nlinarith only [identity,sq_nonneg (d*(a*v)-c*b)]
  unfold optical
  change s*v+1-(m/r)^4≤sqrt ((a*v)^2+(b*1)^2)
  rw [mul_one]
  exact (show s*v+1-(m/r)^4≤s*v+b*d by linarith).trans cmp

/-- The true vertical speed's mass-subtracted tail is integrably small,
uniformly for every r≥m>H. -/
theorem vertical_tail {H m r:ℝ}(hp:0<H)(hm:H<m)(hr:m≤r):
    vertical H r-1≤H^4/(Black.wcut H m*r^4):=by
  let w:=Black.wcut H r
  let v:=Black.wcut H m
  have mp:=hp.trans hm
  have rp:=mp.trans_le hr
  have wp:0<w:=Black.wcut_pos hp (hm.trans_le hr)
  have vp:0<v:=Black.wcut_pos hp hm
  have wv:v≤w:=wcut_mono hp hm hr
  have h4:H^4=r^4*(1-w^2):=(Black.black_cutoff_jet (show 0<(1:ℝ) by norm_num) hp (hm.trans_le hr)).1
  have e:vertical H r-1=H^4/(w*(1+w)*r^4):=by
    unfold vertical
    change 1/w-1=_
    rw [h4]
    field_simp [wp.ne',rp.ne',show 1+w≠0 by positivity];ring
  rw [e]
  apply div_le_div_of_nonneg_left (by positivity) (mul_pos vp (pow_pos rp _))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [wv,sq_nonneg w]

#print axioms actual_NG_pullback
#print axioms calibrated_speed
#print axioms vertical_tail
end AdS5CFT4.Moduli.SpatialCircle.String
