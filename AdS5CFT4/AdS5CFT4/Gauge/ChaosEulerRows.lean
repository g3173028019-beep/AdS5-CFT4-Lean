import AdS5CFT4.Gauge.ChaosEulerFTC
/-! # True interval equations and endpoint coefficients of the Fuchs inverse -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Euler
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.BulkSound
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open AdS5CFT4.Gauge.VectorShear (zero left)
open scoped Topology
theorem mean0 (m:ℕ) (F:S):mean m F zero=F zero/(m+1):=by
  change (∫t in (0:ℝ)..1,((clip t:ℝ):ℂ)^m*F (left zero (clip t)))=_
  have h(t:ℝ)(ht:t∈uIcc (0:ℝ) 1):((clip t:ℝ):ℂ)^m*F (left zero (clip t))=(t:ℂ)^m*F zero:=by
    rw [uIcc_of_le zero_le_one] at ht
    have l:left zero (clip t)=zero:=by ext;simp [left,zero]
    have v:(clip t:ℝ)=t:=congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    rw [l,v]
  rw [intervalIntegral.integral_congr h,intervalIntegral.integral_mul_const]
  have F0:(∫t in (0:ℝ)..1,(t:ℂ)^m)=(1:ℂ)/(m+1):=by
    calc (∫t in (0:ℝ)..1,(t:ℂ)^m)=(∫t in (0:ℝ)..1,((t^m:ℝ):ℂ)):=by simp
         _=_:=by rw [intervalIntegral.integral_ofReal,integral_pow] <;>norm_num <;>push_cast <;>ring
  rw [F0];ring
def drv (c:ℂ) (C D G:S) (p q:S):=G+C*p+D*q
def frc (m:ℕ) (c:ℂ) (H F q:S):=H+c•q+xM*F
theorem integrated {m:ℕ} {c:ℂ} {p0:ℂ} {p q F G H:S}
    (E:p=ContinuousMap.const _ p0+rawPrim 0 F)
    (K:q=mean m (H+c•q)+rawPrim (m+1) G) (x:Seg):
   p x=p0+∫t in (0:ℝ)..(x:ℝ),extn F t ∧
   ((x:ℝ):ℂ)^(m+1)*q x=∫t in (0:ℝ)..(x:ℝ),(t:ℂ)^m*extn (frc m c H G q) t:=by
  constructor
  · have e:=raw_eq 0 F x;simp only [zero_add,pow_one,pow_zero,one_mul] at e
    have a:=congrArg (fun Z:S=>Z x) E
    exact a.trans (congrArg (p0+·) e)
  · have a:=congrArg (fun Z:S=>Z x) K;change q x=mean m (H+c•q) x+((x:ℝ):ℂ)*mean (m+1) G x at a
    rw [a,mul_add,←mul_assoc,←pow_succ,raw_eq,raw_eq]
    have c1:Continuous (fun t:ℝ=>(t:ℂ)^m*extn (H+c•q) t):=(Complex.continuous_ofReal.pow m).mul (ext_cont _)
    have c2:Continuous (fun t:ℝ=>(t:ℂ)^(m+1)*extn G t):=(Complex.continuous_ofReal.pow _).mul (ext_cont _)
    rw [←intervalIntegral.integral_add (c1.intervalIntegrable ..) (c2.intervalIntegrable ..)]
    apply intervalIntegral.integral_congr;intro t ht;rw [uIcc_of_le x.property.1] at ht
    let u:Seg:=⟨t,ht.1,ht.2.trans x.property.2⟩
    have ev (V:S):extn V t=V u:=ext_val _ u
    simp only [ev];change _+_=((t:ℂ)^m)*(_+(t:ℂ)*G u);ring
theorem physical_rows {m:ℕ} {c p0:ℂ} {p q F G H:S}
    (E:p=ContinuousMap.const _ p0+rawPrim 0 F)
    (K:q=mean m (H+c•q)+rawPrim (m+1) G) {u:ℝ} (t:u∈Ioo (0:ℝ) 1):
    HasDerivAt (extn p) (extn F u) u ∧
    HasDerivAt (extn q) ((extn H u+(c-(m+1))*extn q u)/(u:ℂ)+extn G u) u:=by
  have cc (F:S):Continuous (extn F):=ext_cont F
  have d (F:S) (n:ℕ):HasDerivAt (fun v:ℝ=>∫s in (0:ℝ)..v,(s:ℂ)^n*extn F s) ((u:ℂ)^n*extn F u) u:=by
    have h:Continuous (fun s:ℝ=>(s:ℂ)^n*extn F s):=(Complex.continuous_ofReal.pow n).mul (cc _)
    exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..) (h.stronglyMeasurableAtFilter ..) h.continuousAt
  have A:∀ᶠ v:ℝ in 𝓝 u,extn p v=p0+∫s in (0:ℝ)..v,extn F s ∧
    ((v:ℂ)^(m+1))*extn q v=∫s in (0:ℝ)..v,(s:ℂ)^m*extn (frc m c H G q) s:=by
    filter_upwards [Ioo_mem_nhds t.1 t.2] with v hv
    let z:Seg:=⟨v,hv.1.le,hv.2.le⟩
    have ev (X:S):extn X v=X z:=ext_val X z
    rw [ev,ev];exact integrated E K z
  constructor
  · have k:= (d F 0).const_add p0
    simp only [pow_zero,one_mul] at k;exact k.congr_of_eventuallyEq (A.mono fun _ z=>z.1)
  · have U:HasDerivAt (fun v:ℝ=>(v:ℂ)) (1:ℂ) u:=(hasDerivAt_id' u).ofReal_comp
    have N:(u:ℂ)≠0:=ofReal_ne_zero.mpr t.1.ne'
    have eq:extn q=ᶠ[𝓝 u]fun v=>(∫s in (0:ℝ)..v,(s:ℂ)^m*extn (frc m c H G q) s)/(v:ℂ)^(m+1):=by
      filter_upwards [A,Ioo_mem_nhds t.1 t.2] with v k hv;apply (eq_div_iff (pow_ne_zero _ (ofReal_ne_zero.mpr hv.1.ne'))).2;rw [mul_comm];exact k.2
    have R:=((d (frc m c H G q) m).div (U.pow (m+1)) (pow_ne_zero _ N)).congr_of_eventuallyEq eq
    apply R.congr_deriv
    have y:=A.self_of_nhds.2
    let x:Seg:=⟨u,t.1.le,t.2.le⟩
    have f:extn (frc m c H G q) u=extn H u+c*extn q u+(u:ℂ)*extn G u:=by
      rw [show extn (frc m c H G q) u=frc m c H G q x from ext_val _ x,show extn H u=H x from ext_val _ x,
        show extn q u=q x from ext_val _ x,show extn G u=G x from ext_val _ x];rfl
    simp only [Pi.pow_apply,Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one,f,←y,pow_succ];field_simp [N,pow_ne_zero m N];ring
#print axioms physical_rows
end AdS5CFT4.Gauge.Chaos.Euler
