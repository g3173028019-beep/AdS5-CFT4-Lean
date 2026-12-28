import AdS5CFT4.Moduli.SchwingerStaticGeometry
/-! Genuine derivative of the finite bare string energy with respect
to measured endpoint separation. Its endpoint force E_c and monotone
decrease are independent of the Euclidean circular instanton. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerStatic
open Real Filter Set
open AdS5CFT4.Localization.VacuumStripMath
open AdS5CFT4.Moduli.SchwingerDisk (critical Wmass)
open scoped Topology

def widthSlope(z0 Z:ℝ):ℝ:=2*(tail (z0/Z)+(z0/Z)*turnSlope (z0/Z))
def force(T L Z:ℝ):ℝ:=T*L^2/Z^2
theorem width_jet {z0 Z:ℝ}(zp:0<z0)(zz:z0<Z):
    HasDerivAt (width z0) (widthSlope z0 Z) Z:=by
  have Zp:=zp.trans zz
  have qd:HasDerivAt (fun r:ℝ=>z0/r) (-z0/Z^2) Z:=by
    apply ((hasDerivAt_const Z z0).div (hasDerivAt_id Z) Zp.ne').congr_deriv
    simp only [id_eq];ring
  have d:=(tail_jet (probe_ratio zp zz)).comp Z qd
  apply (((hasDerivAt_id Z).const_mul 2).mul d).congr_deriv
  unfold widthSlope
  simp [Function.comp_def,id_eq]
  field_simp [Zp.ne']
theorem widthSlope_pos {z0 Z:ℝ}(zp:0<z0)(zz:z0<Z):0<widthSlope z0 Z:=by
  have q:=probe_ratio zp zz
  unfold widthSlope
  exact mul_pos two_pos (add_pos_of_pos_of_nonneg (tail_pos q)
    (mul_nonneg q.1.le (turnSlope_nonneg _)))
theorem energy_jet {z0 Z:ℝ}(zp:0<z0)(zz:z0<Z)(T L:ℝ):
    HasDerivAt (staticEnergy T L z0) (force T L Z*widthSlope z0 Z) Z:=by
  have Zp:=zp.trans zz
  have q:=probe_ratio zp zz
  have s:=sqrt_pos.mpr (turnPositive q)
  have qd:HasDerivAt (fun r:ℝ=>z0/r) (-z0/Z^2) Z:=by
    apply ((hasDerivAt_const Z z0).div (hasDerivAt_id Z) Zp.ne').congr_deriv
    simp only [id_eq];ring
  have jd:=(tail_jet q).comp Z qd
  have sd:=((qd.pow 4).const_sub 1).sqrt (turnPositive q).ne'
  apply (( (sd.div_const z0).sub (jd.div (hasDerivAt_id Z) Zp.ne')).const_mul (2*T*L^2)).congr_deriv
  unfold force widthSlope turnSlope
  simp [Function.comp_def,id_eq]
  field_simp [Zp.ne',zp.ne',s.ne'];ring
theorem actual_force {z0 Z:ℝ}(zp:0<z0)(zz:z0<Z)(T L:ℝ):
    deriv (staticEnergy T L z0) Z/deriv (width z0) Z=force T L Z:=by
  rw [(energy_jet zp zz T L).deriv,(width_jet zp zz).deriv]
  field_simp [(widthSlope_pos zp zz).ne']
theorem ratio_cont {z0:ℝ}(zp:0<z0):ContinuousOn (fun Z:ℝ=>z0/Z) (Ici z0):=
  continuousOn_const.div continuousOn_id (fun r hr=>(zp.trans_le hr).ne')
theorem ratio_closed {z0 Z:ℝ}(zp:0<z0)(zz:z0≤Z):z0/Z∈Icc (0:ℝ) 1:=
  ⟨(div_pos zp (zp.trans_le zz)).le,(div_le_one (zp.trans_le zz)).mpr zz⟩
theorem width_cont {z0:ℝ}(zp:0<z0):ContinuousOn (width z0) (Ici z0):=by
  have t:=tail_cont.comp (ratio_cont zp) (fun r hr=>ratio_closed zp hr)
  exact (continuousOn_const.mul continuousOn_id).mul t
theorem energy_cont {z0:ℝ}(zp:0<z0)(T L:ℝ):ContinuousOn (staticEnergy T L z0) (Ici z0):=by
  have t:=tail_cont.comp (ratio_cont zp) (fun r hr=>ratio_closed zp hr)
  have s:ContinuousOn (fun r:ℝ=>sqrt (1-(z0/r)^4)/z0) (Ici z0):=
    ((continuousOn_const.sub ((ratio_cont zp).pow 4)).sqrt).div_const z0
  exact (s.sub (t.div continuousOn_id (fun r hr=>(zp.trans_le hr).ne'))).const_mul _
theorem threshold_zero {z0:ℝ}(zp:0<z0)(T L:ℝ):
    width z0 z0=0∧staticEnergy T L z0 z0=0:=by
  simp [width,staticEnergy,div_self zp.ne',tail_edges.2]
theorem width_strict {z0:ℝ}(zp:0<z0):StrictMonoOn (width z0) (Ici z0):=by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact width_cont zp
  · intro r hr
    rw [interior_Ici] at hr
    rw [(width_jet zp hr).deriv]
    exact widthSlope_pos zp hr
theorem force_at_probe(T L z0:ℝ):force T L z0=critical T L z0:=rfl
theorem force_anti {T L:ℝ}(tp:0<T)(lp:0<L):StrictAntiOn (force T L) (Ioi 0):=by
  intro a ah b bh hab
  unfold force
  exact div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos ah) (pow_lt_pow_left₀ hab ah.le (by decide))
#print axioms actual_force
#print axioms width_strict
#print axioms force_at_probe
#print axioms force_anti
end AdS5CFT4.Moduli.SchwingerStatic
