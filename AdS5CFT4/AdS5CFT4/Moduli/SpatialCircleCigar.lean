import AdS5CFT4.Moduli.DiagonalCigarRead
import AdS5CFT4.Moduli.D3BlackStress
/-! Horowitz–Myers neutral AdS5 spatial soliton, with a contractible
spatial circle and *no* background Ramond/R gauge connection. The boundary
spin structure around the contractible circle is the antiperiodic one.
This is not the charged supersymmetric r^-6 soliton of the SUSY lane.
We reuse their actual generic diagonal-coordinate Ricci calculation and
the independently derived neutral black D3 lapse/cigar functions, with
a new evaluation of the original five metric jets/Einstein equation.
Pure 5d Einstein equation, not an assumption of whole quantum phase space. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle
open Real Filter Set
open scoped Topology BigOperators
open AdS5CFT4.SUSY.SpatialSoliton (Ix rd δ gDiag dgDiag ddgDiag Γ DΓ Ric baseR flatR g_nonzero)

abbrev F:=Black.lapse
abbrev FD:=Black.lapseD
abbrev FDD:=Black.lapseDD

def metricDiag(L H r:ℝ)(i:Ix):ℝ:=gDiag L r (F L H r) i
def metricD(L H r:ℝ)(i:Ix):ℝ:=dgDiag L r (F L H r) (FD L H r) i
def metricDD(L H r:ℝ)(i:Ix):ℝ:=ddgDiag L r (F L H r) (FD L H r) (FDD L H r) i

theorem lapse_pos {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r):0<F L H r:=by
  obtain ⟨_,e,_,_⟩:=Black.black_cutoff_jet lp hp hr
  change 0<Black.lapse L H r
  rw [e]
  have w:=Black.wcut_pos hp hr
  exact sq_pos_of_pos (mul_pos (div_pos (hp.trans hr) lp) w)

theorem actual_metric_first {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(i:Ix):
    HasDerivAt (fun t:ℝ=>metricDiag L H t i) (metricD L H r i) r:=by
  have rp:=hp.trans hr
  have hF:=Black.lapse_derivative L H rp
  have fp:=lapse_pos lp hp hr
  fin_cases i
  · simpa [metricDiag,metricD,gDiag,dgDiag,neg_div,Pi.neg_apply] using
      (((hasDerivAt_id r).pow 2).div_const (L^2)).fun_neg
  · simpa [metricDiag,metricD,gDiag,dgDiag] using (((hasDerivAt_id r).pow 2).div_const (L^2))
  · simpa [metricDiag,metricD,gDiag,dgDiag] using (((hasDerivAt_id r).pow 2).div_const (L^2))
  · simpa [metricDiag,metricD,gDiag,dgDiag] using hF
  · simpa [metricDiag,metricD,gDiag,dgDiag,one_div,Pi.inv_apply] using hF.fun_inv fp.ne'

theorem actual_metric_second {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(i:Ix):
    HasDerivAt (fun t:ℝ=>metricD L H t i) (metricDD L H r i) r:=by
  have rp:=hp.trans hr
  have d:=Black.lapse_derivative L H rp
  have dd:=Black.lapse_second L H rp
  have fp:=lapse_pos lp hp hr
  fin_cases i
  · simpa [metricD,metricDD,dgDiag,ddgDiag] using (((hasDerivAt_id r).const_mul (-2)).div_const (L^2))
  · simpa [metricD,metricDD,dgDiag,ddgDiag] using (((hasDerivAt_id r).const_mul 2).div_const (L^2))
  · simpa [metricD,metricDD,dgDiag,ddgDiag] using (((hasDerivAt_id r).const_mul 2).div_const (L^2))
  · simpa [metricD,metricDD,dgDiag,ddgDiag] using dd
  · have h:=dd.neg.div (d.pow 2) (pow_ne_zero _ fp.ne')
    convert h using 1
    · rfl
    · change 2*FD L H r^2/F L H r^3-FDD L H r/F L H r^2=_
      simp only [Pi.pow_apply,Pi.neg_apply]
      field_simp [fp.ne']
      <;> ring

theorem actual_connection_jet {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(a b c:Ix):
    HasDerivAt (fun t:ℝ=>Γ (metricDiag L H t) (metricD L H t) a b c)
      (DΓ (metricDiag L H r) (metricD L H r) (metricDD L H r) a b c) r:=by
  have Da:=actual_metric_second lp hp hr a
  have Db:=actual_metric_second lp hp hr b
  have Dg:=actual_metric_first lp hp hr a
  have gn:metricDiag L H r a≠0:=g_nonzero lp (hp.trans hr) (lapse_pos lp hp hr) a
  have h:=(((Da.const_mul (δ a c*δ b rd)).add (Da.const_mul (δ a b*δ c rd))).sub
    (Db.const_mul (δ b c*δ a rd))).div (Dg.const_mul 2)
    (mul_ne_zero (by norm_num) gn)
  convert h using 1
  · funext t;rfl
  · unfold DΓ
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    field_simp [gn]
    <;>ring

def fullRicci (L H r:ℝ)(i j:Ix):ℝ:=
  Ric (metricDiag L H r) (metricD L H r) (metricDD L H r) i j

def metric(L H r:ℝ)(i j:Ix):ℝ:=if i=j then metricDiag L H r i else 0

theorem base_coefficient {L H r:ℝ}(lp:0<L)(rp:0<r):
    baseR r (FD L H r) (FDD L H r)= -4/L^2:=by
  unfold baseR FD FDD Black.lapseD Black.lapseDD
  field_simp [lp.ne',rp.ne'];ring

theorem flat_coefficient {L H r:ℝ}(lp:0<L)(rp:0<r):
    flatR r (F L H r) (FD L H r)= -4/L^2:=by
  unfold flatR F FD Black.lapse Black.lapseD
  field_simp [lp.ne',rp.ne'];ring

/-- Actual Ricci from the genuine coordinate metric and its two checked
jets. All five components and all cross terms included. -/
theorem neutral_soliton_Einstein {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(i j:Ix):
    fullRicci L H r i j=(-4/L^2)*metric L H r i j:=by
  unfold fullRicci metricDiag metricD metricDD
  rw [DiagonalRadial.lorentz_cigar_read lp (hp.trans hr) (lapse_pos lp hp hr)]
  unfold metric metricDiag
  rw [base_coefficient lp (hp.trans hr),flat_coefficient lp (hp.trans hr)]
  by_cases h:i=j <;> simp [h] <;> ring

/-- The actual circle proper-radius regularity condition is exactly the
neutral Euclidean black-cigar computation, with spatial ℓ in place of β. -/
theorem smooth_space_period {L H ℓ:ℝ}(lp:0<L)(hp:0<H):
    Tendsto (fun s=>Black.circumference L H ℓ s/Black.properRadius L H s)
      (𝓝[>] 0) (𝓝 (2*π)) ↔ ℓ=π*L^2/H :=
  Black.no_cone_iff_period lp hp ℓ

#print axioms actual_connection_jet
#print axioms neutral_soliton_Einstein
#print axioms smooth_space_period
end AdS5CFT4.Moduli.SpatialCircle
