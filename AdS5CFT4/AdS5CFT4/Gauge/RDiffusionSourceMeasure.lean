import AdS5CFT4.Gauge.RDiffusionDriven

/-! # Actual full radial electric field and measured renormalized density
At a nonzero boundary source the regular numerator is not enough: prove
the complete original Maxwell system in the open exterior, regular horizon
data, unit boundary electric strength and the finite density after the
four-dimensional logarithmic subtraction. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDiff
open Complex Filter Set MeasureTheory
open BulkSound (S extn ext_val ext_cont primitive primitive_exact)
open ShearVolterra (Seg)
open scoped Topology

def rq (l p:ℂ) (t:ℝ):= -(∫u in t..1,extn (drivenW l p) u)
def fullQ (l p:ℂ) (t:ℝ):=jet l p t+rq l p t+amplitude l p*charge l p t
def fullD (l p:ℂ) (t:ℝ):=jetD l p t+extn (drivenW l p) t+amplitude l p*extn (W l p) t
def fullS (l p:ℂ) (t:ℝ):=je l p t+((t:ℂ)*drivenE l p-momentTo (drivenF l p) t)+
  amplitude l p*((t:ℂ)*ev l p-momentTo (flux l p) t)

theorem rq_d (l p:ℂ) (t:ℝ) : HasDerivAt (rq l p) (extn (drivenW l p) t) t:=by
  have C:=ext_cont (drivenW l p)
  have D:=intervalIntegral.integral_hasDerivAt_left (a:=t) (b:=1) (C.intervalIntegrable _ _) (C.stronglyMeasurableAtFilter ..) C.continuousAt
  apply D.neg.congr_deriv;ring
theorem rq_at (l p:ℂ) (x:Seg):rq l p x=drivenQ l p x:=(primitive_exact _ _).symm

theorem real_source_system {l p:ℂ} (reg:regular l p) (den:ev l p≠0) {t:ℝ} (rt:t∈Ioc (0:ℝ) 1) :
    HasDerivAt (fullQ l p) (fullD l p t) t ∧
    fullS l p t=(t:ℂ)*(l*fullQ l p t-(1-(t:ℂ)^4)*fullD l p t) ∧
    HasDerivAt (fullS l p) (-((t:ℂ)*(l*fullD l p t+p*fullQ l p t))) t := by
  let x:Seg:=⟨t,rt.1.le,rt.2⟩
  have U:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 t:=(hasDerivAt_id' t).ofReal_comp
  have a:drivenE l p+amplitude l p*ev l p=0:=by unfold amplitude;field_simp [den];ring
  refine ⟨(((jet_der rt.1 l p).1.add (rq_d l p t)).add ((qD l p t).const_mul _)),?_,?_⟩
  · unfold fullS;change je l p x+(_-momentTo _ x)+amplitude l p*(_-_)=_
    rw [←reg_source reg x]
    have H:=radial reg x
    change _= _-momentTo (flux l p) x at H
    rw [←H];unfold je fullQ fullD;rw [show t=(x:ℝ) by rfl,rq_at,q_at,ext_val,ext_val];ring
  · have sd:=(je_der rt.1 l p).add ((U.mul_const (drivenE l p)).sub (mD (drivenF l p) t))
    apply (sd.add (((U.mul_const (ev l p)).sub (mD (flux l p) t)).const_mul (amplitude l p))).congr_deriv
    rw [show t=(x:ℝ) by rfl,ext_val,ext_val]
    unfold fullD fullQ;rw [rq_at,q_at,ext_val,ext_val,←rem_value]
    change _=_;simp only [drivenF,flux,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    linear_combination a

theorem measured_source (l p:ℂ) :
    Tendsto (fullS l p) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun x:ℝ=>fullQ l p x+(Real.log x:ℂ)) (𝓝[>] 0) (𝓝 (finite l p)) := by
  have d (X:S) : Tendsto (momentTo X) (𝓝[>] 0) (𝓝 0):=by
    have v:momentTo X 0=0:=by simp [momentTo]
    exact v ▸ (mD X 0).continuousAt.continuousWithinAt.tendsto
  have u:Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [ofReal_zero] using continuous_ofReal.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  have root (a:ℂ) (X:S):Tendsto (fun x:ℝ=>(x:ℂ)*a-momentTo X x) (𝓝[>] 0) (𝓝 0):=by
    simpa only [zero_mul,sub_zero] using (u.mul (tendsto_const_nhds (x:=a))).sub (d X)
  constructor
  · unfold fullS
    simpa only [add_zero,mul_zero] using ((je0 l p).add (root (drivenE l p) (drivenF l p))).add
      ((tendsto_const_nhds (x:=amplitude l p)).mul (root (ev l p) (flux l p)))
  · have L:Tendsto (fun x:ℝ=>((x*Real.log x:ℝ):ℂ)) (𝓝[>] 0) (𝓝 0):=by
      have c:=continuous_ofReal.comp Real.continuous_mul_log
      simpa only [Function.comp_def,zero_mul,ofReal_zero] using c.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
    have sub:=L.mul ((tendsto_const_nhds (x:= -l)).add ((tendsto_const_nhds (x:=bcoef l p)).mul u))
    have d0:rq l p 0=drivenQ l p VectorShear.zero:=rq_at l p VectorShear.zero
    have q0:charge l p 0=Q l p VectorShear.zero:=q_at l p VectorShear.zero
    have r:=(rq_d l p 0).continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto
    have q:=(qD l p 0).continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto
    rw [d0] at r;rw [q0] at q
    have b:=(sub.add r).add ((tendsto_const_nhds (x:=amplitude l p)).mul q)
    simp only [zero_mul,zero_add] at b
    apply b.congr';filter_upwards with x
    unfold fullQ jet rawQ;push_cast;ring
#print axioms real_source_system
#print axioms measured_source
end AdS5CFT4.Gauge.RDiff
