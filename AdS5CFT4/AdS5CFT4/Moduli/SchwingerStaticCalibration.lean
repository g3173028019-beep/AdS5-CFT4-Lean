import AdS5CFT4.Moduli.SchwingerStaticBarrier
/-! Connected two-branch variational statement at finite probe mass.
The arbitrary positive turning depth, asymmetric branch slopes and
signed endpoint separation are retained. The actual static family
minimizes area among these regular finite-energy graphical strings;
this does not include strings of different topology. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerStatic
open Real Set MeasureTheory
open AdS5CFT4.Localization.VacuumStripMath
open scoped Interval

def graphWidth(Z q:ℝ)(p r:ℝ→ℝ):ℝ:=Z*((∫t in q..1,p t)+(∫t in q..1,r t))
def graphEnergy(T L Z q:ℝ)(p r:ℝ→ℝ):ℝ:=
  T*L^2/Z*((∫t in q..1,bare t (p t))+(∫t in q..1,bare t (r t)))
def depthLower(T L z0 ell Z:ℝ):ℝ:=
  T*L^2*ell/Z^2+2*T*L^2*(sqrt (1-(z0/Z)^4)/z0-2*tail (z0/Z)/Z)
theorem branch_calibration {q:ℝ}(hq:q∈Ioo (0:ℝ) 1){p:ℝ→ℝ}
    (hp:IntervalIntegrable p volume q 1)(ha:IntervalIntegrable (fun t=>bare t (p t)) volume q 1):
    sqrt (1-q^4)/q-2*tail q+(∫t in q..1,p t)≤∫t in q..1,bare t (p t):=by
  have hc:IntervalIntegrable calibrationDensity volume q 1:=cal_interval.mono_set (by
    rw [uIcc_of_le hq.2.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc hq.1.le le_rfl)
  have e:=intervalIntegral.integral_mono_on hq.2.le ((hc.add hp).add (invSq_interval hq)) ha
    (fun t ht=>by
      by_cases h:t=1
      · subst t
        unfold calibrationDensity bare
        norm_num
        have v:=calibration_point (q:=1) zero_le_one le_rfl (p 1)
        norm_num at v
        linarith
      · have hl:t∈Ioo (0:ℝ) 1:=⟨hq.1.trans_le ht.1,lt_of_le_of_ne ht.2 h⟩
        rw [bare_split hl.1]
        exact add_le_add_left (calibration_renorm hl (p t)) _)
  rw [intervalIntegral.integral_add (hc.add hp) (invSq_interval hq),intervalIntegral.integral_add hc hp,
    cal_tail hq,invSq_actual hq,calPrimitive_eq hq] at e
  rw [sub_div] at e
  linarith
theorem graph_bound {T L z0 Z ell:ℝ}(tp:0<T)(lp:0<L)(zp:0<z0)(zz:z0<Z)
    {p r:ℝ→ℝ}
    (hp:IntervalIntegrable p volume (z0/Z) 1)(hr:IntervalIntegrable r volume (z0/Z) 1)
    (ep:IntervalIntegrable (fun t=>bare t (p t)) volume (z0/Z) 1)
    (er:IntervalIntegrable (fun t=>bare t (r t)) volume (z0/Z) 1)
    (w:graphWidth Z (z0/Z) p r=ell):
    depthLower T L z0 ell Z≤graphEnergy T L Z (z0/Z) p r:=by
  have Zp:=zp.trans zz
  have a:=branch_calibration (probe_ratio zp zz) hp ep
  have b:=branch_calibration (probe_ratio zp zz) hr er
  have c:=mul_le_mul_of_nonneg_left (add_le_add a b) (show 0≤T*L^2/Z by positivity)
  unfold graphWidth at w
  unfold depthLower graphEnergy
  rw [←w]
  convert c using 1 <;>field_simp [zp.ne',Zp.ne'] <;>ring
theorem lower_depth_jet {z0 Z:ℝ}(zp:0<z0)(zz:z0<Z)(T L ell:ℝ):
    HasDerivAt (depthLower T L z0 ell) (2*T*L^2/Z^3*(width z0 Z-ell)) Z:=by
  have Zp:=zp.trans zz
  have q:=probe_ratio zp zz
  have s:=sqrt_pos.mpr (turnPositive q)
  have qd:HasDerivAt (fun r:ℝ=>z0/r) (-z0/Z^2) Z:=by
    apply ((hasDerivAt_const Z z0).div (hasDerivAt_id Z) Zp.ne').congr_deriv
    simp only [id_eq];ring
  have jd:=(tail_jet q).comp Z qd
  have sd:=((qd.pow 4).const_sub 1).sqrt (turnPositive q).ne'
  have a:HasDerivAt (fun r:ℝ=>T*L^2*ell/r^2) (-2*T*L^2*ell/Z^3) Z:=by
    apply ((hasDerivAt_const Z (T*L^2*ell)).div (hasDerivAt_pow 2 Z) (pow_ne_zero _ Zp.ne')).congr_deriv
    field_simp [Zp.ne'];ring
  apply (a.add (((sd.div_const z0).sub ((jd.const_mul 2).div (hasDerivAt_id Z) Zp.ne')).const_mul (2*T*L^2))).congr_deriv
  unfold width turnSlope
  simp [Function.comp_def,id_eq]
  field_simp [Zp.ne',zp.ne',s.ne'];ring
theorem lower_saturated {z0 Z:ℝ}(zp:0<z0)(zz:z0<Z)(T L:ℝ):
    depthLower T L z0 (width z0 Z) Z=staticEnergy T L z0 Z:=by
  unfold depthLower width staticEnergy
  field_simp [zp.ne',(zp.trans zz).ne'];ring
theorem lower_cont {z0:ℝ}(zp:0<z0)(T L ell:ℝ):
    ContinuousOn (depthLower T L z0 ell) (Ioi z0):=by
  intro Z hZ
  exact (lower_depth_jet zp hZ T L ell).continuousAt.continuousWithinAt
theorem genuine_depth_min {T L z0 Zs Z:ℝ}(tp:0<T)(lp:0<L)(zp:0<z0)(zs:z0<Zs)(zz:z0<Z):
    depthLower T L z0 (width z0 Zs) Zs≤depthLower T L z0 (width z0 Zs) Z:=by
  let f:=depthLower T L z0 (width z0 Zs)
  have w:=width_strict zp
  by_cases h:Z≤Zs
  · have ant:StrictAntiOn f (Ioc z0 Zs):=by
      apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      · exact (lower_cont zp T L _).mono Ioc_subset_Ioi_self
      · intro r hr
        rw [interior_Ioc] at hr
        rw [(lower_depth_jet zp hr.1 T L _).deriv]
        exact mul_neg_of_pos_of_neg (by positivity [zp.trans hr.1])
          (sub_neg.mpr (w hr.1.le zs.le hr.2))
    exact ant.antitoneOn ⟨zz,h⟩ ⟨zs,le_rfl⟩ h
  · have Zgt:Zs<Z:=lt_of_not_ge h
    have inc:StrictMonoOn f (Ici Zs):=by
      apply strictMonoOn_of_deriv_pos (convex_Ici _)
      · exact (lower_cont zp T L _).mono (fun r hr=>zs.trans_le hr)
      · intro r hr
        rw [interior_Ici] at hr
        rw [(lower_depth_jet zp (zs.trans hr) T L _).deriv]
        exact mul_pos (by positivity [zp.trans (zs.trans hr)])
          (sub_pos.mpr (w zs.le (zs.trans hr).le hr))
    exact inc.monotoneOn (by simp) Zgt.le Zgt.le

theorem connected_graph_min {T L z0 Zs Z:ℝ}(tp:0<T)(lp:0<L)(zp:0<z0)(zs:z0<Zs)(zz:z0<Z)
    {p r:ℝ→ℝ}
    (hp:IntervalIntegrable p volume (z0/Z) 1)(hr:IntervalIntegrable r volume (z0/Z) 1)
    (ep:IntervalIntegrable (fun t=>bare t (p t)) volume (z0/Z) 1)
    (er:IntervalIntegrable (fun t=>bare t (r t)) volume (z0/Z) 1)
    (w:graphWidth Z (z0/Z) p r=width z0 Zs):
    measuredEnergy T L z0 Zs≤graphEnergy T L Z (z0/Z) p r:=by
  rw [measured_actualEnergy zp zs,←lower_saturated zp zs]
  exact (genuine_depth_min tp lp zp zs zz).trans (graph_bound tp lp zp zz hp hr ep er w)
#print axioms graph_bound
#print axioms lower_depth_jet
#print axioms connected_graph_min
end AdS5CFT4.Moduli.SchwingerStatic
