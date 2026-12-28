import AdS5CFT4.Localization.BPSTFisher
/-! # The information coordinates are true derivatives of the log density
ρ>0, positive BPST law, independent center axes in the flat boundary. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.BPSTScore
open BPSTConnection BPSTDictionary BPSTFisher AdS5CFT4.Protected.Witten
private theorem raw {r:ℝ} (h:0<r) (a x:E4) :
    log (density r a x)=log (6/π^2)+4*log r-4*log (D r (q a x)) := by
  rw [profile h,Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,D,distance]
  ring
private theorem denominator {r:ℝ} (h:0<r) (a x:E4) : 1+‖v r a x‖^2=D r (q a x)/r^2 := by
  unfold v D;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),distance,dist_eq_norm,mul_pow]
  field_simp [h.ne'] <;>ring
theorem height {r:ℝ} (h:0<r) (a x:E4) :
    HasDerivAt (fun s↦ log (density s a x)) (score r a x none) r := by
  have R:=((hasDerivAt_id' r).pow 2).const_add (n2 (q a x))
  have W:=(((Real.hasDerivAt_log h.ne').const_mul 4).const_add (log (6/π^2))).sub ((R.log (dpos h _).ne').const_mul 4)
  have eqn : (fun s ↦log (6/π^2)+4*log s-4*log (n2 (q a x)+s^2))=ᶠ[𝓝 r] (fun s ↦log (density s a x)) := by
    filter_upwards [lt_mem_nhds h] with s h0;exact (raw h0 a x).symm
  apply (W.congr_of_eventuallyEq eqn.symm).congr_deriv
  unfold score U
  have E:=denominator h a x
  rw [show ‖v r a x‖^2-1=D r (q a x)/r^2-2 by linarith only [E],E]
  change _=_
  simp only [Pi.pow_apply,Nat.cast_ofNat,reduceCtorEq,one_mul,pow_one,mul_one]
  change _=_
  unfold D;field_simp [h.ne',show n2 (q a x)+r^2 ≠ 0 from (dpos h _).ne'] <;>ring
private def centerMove (a:E4) (i:Fin 4) (t:ℝ) : E4 := a+t • EuclideanSpace.single i (1:ℝ)
private theorem moved (a x:E4) (i:Fin 4) (t:ℝ) : q (centerMove a i t) x=shift (q a x) i (-t) := by
  ext j;by_cases H:j=i <;>simp [q,centerMove,shift,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,
    PiLp.single_apply,H,eq_comm] <;>ring
theorem center {r:ℝ} (h:0<r) (a x:E4) (i:Fin 4) :
    HasDerivAt (fun t:ℝ ↦log (density r (a+t • EuclideanSpace.single i (1:ℝ)) x)) (score r a x (some i)) 0 := by
  let y:=q a x
  have Eqn (t:ℝ):log (density r (centerMove a i t) x)= log (6/π^2)+4*log r-4*log (D r y-2*y i*t+t^2) := by
    rw [raw h,moved,shift_D];congr 3;ring
  have Df:=((hasDerivAt_const (0:ℝ) (D r y)).sub ((hasDerivAt_id' (0:ℝ)).const_mul (2*y i))).add ((hasDerivAt_id' (0:ℝ)).pow 2)
  have LD:=Df.log (by simpa [Pi.add_apply,Pi.sub_apply,Pi.pow_apply] using (dpos h y).ne')
  have W:=(LD.const_mul 4).const_sub (log (6/π^2)+4*log r)
  change HasDerivAt (fun t ↦log (density r (centerMove a i t) x)) _ 0
  rw [funext Eqn];apply W.congr_deriv
  unfold score U;rw [denominator h a x];dsimp [v,y,q]
  simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,zero_mul,mul_zero,
    add_zero,sub_zero,pow_two,zero_pow (by decide : 2≠0)]
  field_simp [h.ne',(dpos h (q a x)).ne'] <;>ring
#print axioms height
#print axioms center
end AdS5CFT4.Localization.BPSTScore

