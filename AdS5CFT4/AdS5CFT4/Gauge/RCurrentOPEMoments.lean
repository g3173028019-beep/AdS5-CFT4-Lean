import AdS5CFT4.Gauge.RCurrentOPEBessel
/-! Actual positive Bessel moments for the first metric variation of
the static Maxwell action. Use finite exact antiderivatives (from the
true adjacent-order differential equations), controlled UV/IR limits
and actual Lebesgue power-weighted integrals, not table identities. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentOPE
open Real Filter Set MeasureTheory AdS4CFT3.DistantDiskFLM.DiracBessel
open scoped Topology

def raw0(x:ℝ):ℝ:=
  (3*(x*Q x)^2-8*(Q x)^2)/30
  -2*(3*((x*Q x)*(x*P x))+8*(Q x*P x))/15
  -(3*(x^2*P x)^2+16*(x*P x)^2+32*(P x)^2)/30

def raw1(x:ℝ):ℝ:=
  -(((x*Q x)^2+4*(Q x)^2)/10)
  -(3*((x*Q x)*(x*P x))+8*(Q x*P x))/5
  +((x^2*P x)^2-8*(x*P x)^2-16*(P x)^2)/10

def prim0(x:ℝ):ℝ:=if x≤0 then -16/15 else raw0 x
def prim1(x:ℝ):ℝ:=if x≤0 then -8/5 else raw1 x

theorem all_jets {x:ℝ}(hx:0<x):
    HasDerivAt raw0 (x^5*(bessel 0 x)^2) x ∧
    HasDerivAt raw1 (x^5*(bessel 1 x)^2) x:=by
  obtain ⟨p,q⟩:=pq_jet hx
  have a:HasDerivAt (fun t=>t*Q t) (3*Q x-x^2*P x) x:=by
    apply ((hasDerivAt_id' x).mul q).congr_deriv
    field_simp [hx.ne'] <;>ring
  have b:HasDerivAt (fun t=>t*P t) (P x-Q x) x:=by
    apply ((hasDerivAt_id' x).mul p).congr_deriv
    field_simp [hx.ne'] <;>ring
  have c:HasDerivAt (fun t=>t^2*P t) (2*x*P x-x*Q x) x:=by
    apply ((hasDerivAt_pow 2 x).mul p).congr_deriv
    norm_num;field_simp [hx.ne'] <;>ring
  constructor
  · have D:=((((a.pow 2).const_mul 3).sub ((q.pow 2).const_mul 8)).div_const 30).sub
      (((((a.mul b).const_mul 3).add ((q.mul p).const_mul 8)).const_mul 2).div_const 15)
    have E:=(((c.pow 2).const_mul 3).add ((b.pow 2).const_mul 16)).add ((p.pow 2).const_mul 32)
    apply (D.sub (E.div_const 30)).congr_deriv
    unfold P Q
    change _=x^5*(bessel 0 x)^2
    norm_num
    field_simp [hx.ne'] <;>ring
  · have D:=((((a.pow 2).add ((q.pow 2).const_mul 4)).div_const 10).neg).sub
      ((((a.mul b).const_mul 3).add ((q.mul p).const_mul 8)).div_const 5)
    have E:=((c.pow 2).sub ((b.pow 2).const_mul 8)).sub ((p.pow 2).const_mul 16)
    apply (D.add (E.div_const 10)).congr_deriv
    unfold P Q
    norm_num
    field_simp [hx.ne'] <;>ring

theorem prim_jets {x:ℝ}(hx:0<x):
    HasDerivAt prim0 (x^5*(bessel 0 x)^2) x ∧
    HasDerivAt prim1 (x^5*(bessel 1 x)^2) x:=by
  obtain ⟨A,B⟩:=all_jets hx
  constructor
  · apply A.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hx] with t ht;simp [prim0,not_le.mpr ht]
  · apply B.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hx] with t ht;simp [prim1,not_le.mpr ht]

/-- Both true primitive endpoint limits. x^n weights are controlled by
the already established Schläfli exponential bound at infinity. -/
theorem raw_UV:
    Tendsto raw0 (𝓝[>] 0) (𝓝 (-16/15)) ∧ Tendsto raw1 (𝓝[>] 0) (𝓝 (-8/5)):=by
  have t:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have a:=t.mul UV_Q
  have b:=t.mul UV_P
  have c:=(t.pow 2).mul UV_P
  constructor
  · have D:=((((a.pow 2).const_mul 3).sub ((UV_Q.pow 2).const_mul 8)).div_const 30).sub
      (((((a.mul b).const_mul 3).add ((UV_Q.mul UV_P).const_mul 8)).const_mul 2).div_const 15)
    have E:=(((c.pow 2).const_mul 3).add ((b.pow 2).const_mul 16)).add ((UV_P.pow 2).const_mul 32)
    unfold raw0
    norm_num at D E
    convert D.sub (E.div_const 30) using 1 <;>norm_num
  · have D:=((((a.pow 2).add ((UV_Q.pow 2).const_mul 4)).div_const 10).neg).sub
      ((((a.mul b).const_mul 3).add ((UV_Q.mul UV_P).const_mul 8)).div_const 5)
    have E:=((c.pow 2).sub ((b.pow 2).const_mul 8)).sub ((UV_P.pow 2).const_mul 16)
    unfold raw1
    norm_num at D E
    convert D.add (E.div_const 10) using 1 <;> first | rfl | norm_num | (funext x;ring)

theorem raw_IR:Tendsto raw0 atTop (𝓝 0) ∧ Tendsto raw1 atTop (𝓝 0):=by
  have p:Tendsto P atTop (𝓝 0):=by simpa using IR_P 0
  have q:Tendsto Q atTop (𝓝 0):=by simpa using IR_Q 0
  have a:Tendsto (fun x=>x*Q x) atTop (𝓝 0):=by simpa using IR_Q 1
  have b:Tendsto (fun x=>x*P x) atTop (𝓝 0):=by simpa using IR_P 1
  have c:=IR_P 2
  constructor
  · have D:=((((a.pow 2).const_mul 3).sub ((q.pow 2).const_mul 8)).div_const 30).sub
      (((((a.mul b).const_mul 3).add ((q.mul p).const_mul 8)).const_mul 2).div_const 15)
    have E:=(((c.pow 2).const_mul 3).add ((b.pow 2).const_mul 16)).add ((p.pow 2).const_mul 32)
    unfold raw0
    simpa [mul_assoc] using D.sub (E.div_const 30)
  · have D:=((((a.pow 2).add ((q.pow 2).const_mul 4)).div_const 10).neg).sub
      ((((a.mul b).const_mul 3).add ((q.mul p).const_mul 8)).div_const 5)
    have E:=((c.pow 2).sub ((b.pow 2).const_mul 8)).sub ((p.pow 2).const_mul 16)
    unfold raw1
    simpa [mul_assoc] using D.add (E.div_const 10)

theorem primitive_UV:
    ContinuousWithinAt prim0 (Ici 0) 0 ∧ ContinuousWithinAt prim1 (Ici 0) 0:=by
  have S:Ici (0:ℝ)=insert 0 (Ioi 0):=by
    ext x;simp only [mem_Ici,mem_insert_iff,mem_Ioi];constructor
    · intro h;rcases h.eq_or_lt with h|h;exact Or.inl h.symm;exact Or.inr h
    · rintro (h|h) <;>linarith
  rw [S,continuousWithinAt_insert_self,continuousWithinAt_insert_self]
  constructor
  · change Tendsto prim0 (𝓝[>] 0) (𝓝 (prim0 0))
    rw [show prim0 0=(-16/15:ℝ) by norm_num [prim0]]
    apply raw_UV.1.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht:0<t);simp [prim0,not_le.mpr ht]
  · change Tendsto prim1 (𝓝[>] 0) (𝓝 (prim1 0))
    rw [show prim1 0=(-8/5:ℝ) by norm_num [prim1]]
    apply raw_UV.2.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht:0<t);simp [prim1,not_le.mpr ht]

theorem primitive_IR:Tendsto prim0 atTop (𝓝 0) ∧ Tendsto prim1 atTop (𝓝 0):=by
  constructor
  · apply raw_IR.1.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht;simp [prim0,not_le.mpr ht]
  · apply raw_IR.2.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht;simp [prim1,not_le.mpr ht]

theorem K0_moment:
    IntegrableOn (fun x=>x^5*(bessel 0 x)^2) (Ioi (0:ℝ)) ∧
    (∫x in Ioi (0:ℝ),x^5*(bessel 0 x)^2)=16/15:=by
  have pos:∀x∈Ioi (0:ℝ),0≤x^5*(bessel 0 x)^2:=fun x h=>mul_nonneg (pow_nonneg h.le _) (sq_nonneg _)
  have H:=integrableOn_Ioi_deriv_of_nonneg primitive_UV.1 (fun _ hx=>(prim_jets hx).1) pos primitive_IR.1
  refine ⟨H,?_⟩
  have E:=integral_Ioi_of_hasDerivAt_of_tendsto primitive_UV.1 (fun _ hx=>(prim_jets hx).1) H primitive_IR.1
  norm_num [prim0] at E
  exact E

theorem K1_moment:
    IntegrableOn (fun x=>x^5*(bessel 1 x)^2) (Ioi (0:ℝ)) ∧
    (∫x in Ioi (0:ℝ),x^5*(bessel 1 x)^2)=8/5:=by
  have pos:∀x∈Ioi (0:ℝ),0≤x^5*(bessel 1 x)^2:=fun x h=>mul_nonneg (pow_nonneg h.le _) (sq_nonneg _)
  have H:=integrableOn_Ioi_deriv_of_nonneg primitive_UV.2 (fun _ hx=>(prim_jets hx).2) pos primitive_IR.2
  refine ⟨H,?_⟩
  have E:=integral_Ioi_of_hasDerivAt_of_tendsto primitive_UV.2 (fun _ hx=>(prim_jets hx).2) H primitive_IR.2
  norm_num [prim1] at E
  exact E
#print axioms all_jets
#print axioms K0_moment
#print axioms K1_moment
end AdS5CFT4.Gauge.RCurrentOPE
