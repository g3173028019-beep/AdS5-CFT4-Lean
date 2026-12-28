import AdS5CFT4.Moduli.LLMFluxEdgeData
import AdS5CFT4.Moduli.LLMFermionCell
import AdS5CFT4.Moduli.LLMConnectionBounds

/-! A hollow black LLM annulus with white interior and exterior, in
the original nonrotating plane. The two edge limits of the magnetic
RR gauge term are computed from the actual Cartesian plane integral. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux
open Real Set Metric Filter MeasureTheory
open scoped Topology
def ringZ(a b r y:ℝ):ℝ:=1/2+diskZ b r y-diskZ a r y
def ringV(a b r y:ℝ):ℝ:=diskV b r y-diskV a r y
def ringSlope(a b r y:ℝ):ℝ:=slope b r y-slope a r y
def chargeSource(a b r y:ℝ):ℝ:=ringSlope a b r y-2*(ringZ a b r y-1/2)
def magneticBt(y z:ℝ):ℝ:=-(y^2/4)*((1-2*z)/(1+2*z))
def potentialPhi(a b r y:ℝ):ℝ:=magneticBt y (ringZ a b r y)*ringV a b r y

theorem annulus_difference(a b:ℝ):annulus a b=ball 0 b \ ball 0 a:=by
  ext z;simp only [annulus,mem_setOf_eq,Set.mem_sdiff,mem_ball,dist_zero_right,not_lt];exact and_comm

theorem ring_fields {a b y r:ℝ}(ha:0<a)(ab:a<b)(hy:0<y)(hr:0≤r):
    zfield (annulus a b) (r:ℂ) y=ringZ a b r y ∧
    (∫w in annulus a b,r*VY (r-w.re) (-w.im) y)=ringV a b r y:=by
  have sub:ball (0:ℂ) a⊆ball 0 b:=ball_subset_ball ab.le
  have ki:=((K_int hy).comp_sub_left (r:ℂ)).integrableOn (s:=ball (0:ℂ) b)
  have vi:IntegrableOn (fun w:ℂ↦r*VY (r-w.re) (-w.im) y) (ball 0 b):=by
    simpa using ((((connection_kernels hy).2.comp_sub_left (r:ℂ)).const_mul r).integrableOn (s:=ball (0:ℂ) b))
  obtain ⟨za,va⟩:=disk_convolution ha.le hr hy
  obtain ⟨zb,vb⟩:=disk_convolution (ha.trans ab).le hr hy
  constructor
  · unfold ringZ;rw [←za,←zb,zfield,zfield,zfield,filling_original (annulus_meas a b),
      filling_original measurableSet_ball,filling_original measurableSet_ball,annulus_difference,
      setIntegral_sdiff measurableSet_ball ki sub];ring
  · unfold ringV;rw [←va,←vb,annulus_difference,setIntegral_sdiff measurableSet_ball vi sub];rfl

theorem ring_positive_den {a b y:ℝ}(ha:0<a)(ab:a<b)(hy:0<y)(r:ℝ):0<1+2*ringZ a b r y:=by
  unfold ringZ;linarith [(disk_range (ha.trans ab) hy r).1,(disk_range ha hy r).2]

theorem source_bound {a b y:ℝ}(ha:0<a)(ab:a<b)(hy:0<y)(r:ℝ):|chargeSource a b r y|≤3:=by
  have h1:=abs_le.mp (slope_bound ha hy r)
  have h2:=abs_le.mp (slope_bound (ha.trans ab) hy r)
  have za:=disk_range ha hy r
  have zb:=disk_range (ha.trans ab) hy r
  unfold chargeSource ringSlope ringZ;apply abs_le.mpr;constructor <;>linarith

theorem source_jet {a b y:ℝ}(ha:0<a)(ab:a<b)(hy:0<y)(r:ℝ):
    HasDerivAt (fun s↦(ringZ a b r s-1/2)/s^2) (chargeSource a b r y/y^3) y:=by
  have z:=((height_jet (ha.trans ab) hy r).const_add (1/2:ℝ)).sub (height_jet ha hy r)
  have z':HasDerivAt (ringZ a b r) (dyZ b r y-dyZ a r y) y:=z
  apply ((z'.sub_const (1/2:ℝ)).div ((hasDerivAt_id y).fun_pow 2) (pow_ne_zero _ hy.ne')).congr_deriv
  dsimp;unfold chargeSource ringSlope slope;field_simp <;> ring

theorem interior_source {a b r:ℝ}(ha:0<a)(ar:a<r)(rb:r<b):
    Tendsto (chargeSource a b r) (𝓝[>] 0) (𝓝 2):=by
  have r0:0≤r:=(ha.trans ar).le
  have za:=disk_boundary ha r0 ar.ne'
  have zb:=disk_boundary (ha.trans (ar.trans rb)) r0 rb.ne
  rw [if_neg (not_lt.mpr ar.le)] at za;rw [if_pos rb] at zb
  have sa:=(slope_off ha r0 ar.ne').1
  have sb:=(slope_off (ha.trans (ar.trans rb)) r0 rb.ne).1
  have ans:=(sb.sub sa).sub (((zb.const_add (1/2:ℝ)).sub za|>.sub_const (1/2:ℝ)).const_mul 2)
  unfold chargeSource; simp only [ringSlope,ringZ]; simpa only [show (0:ℝ)-0-2*(1/2+-(1/2)-1/2-1/2)=2 by norm_num] using ans

theorem edges {a b:ℝ}(ha:0<a)(ab:a<b):
    (Tendsto (ringZ a b a) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun y↦y*ringV a b a y) (𝓝[>] 0) (𝓝 (-a/2))) ∧
    (Tendsto (ringZ a b b) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun y↦y*ringV a b b y) (𝓝[>] 0) (𝓝 (b/2))) :=by
  have hb:=ha.trans ab
  have ia:=disk_boundary hb ha.le ab.ne
  have ib:=disk_boundary ha hb.le ab.ne'
  rw [if_pos ab] at ia;rw [if_neg (not_lt.mpr ab.le)] at ib
  have ⟨za,va⟩:=on_edge ha
  have ⟨zb,vb⟩:=on_edge hb
  have oa:=(slope_off hb ha.le ab.ne).2
  have ob:=(slope_off ha hb.le ab.ne').2
  constructor
  · constructor
    · unfold ringZ; simpa only [show (1/2:ℝ)+-(1/2)-0=0 by norm_num] using (ia.const_add (1/2:ℝ)).sub za
    · simpa only [ringV,mul_sub,zero_sub,neg_div] using oa.sub va
  · constructor
    · unfold ringZ; simpa only [show (1/2:ℝ)+0-1/2=0 by norm_num] using (zb.const_add (1/2:ℝ)).sub ib
    · simpa only [ringV,mul_sub,sub_zero] using vb.sub ob

theorem edge_gauge {a b r c:ℝ}
    (hz:Tendsto (ringZ a b r) (𝓝[>] 0) (𝓝 0))
    (hv:Tendsto (fun y↦y*ringV a b r y) (𝓝[>] 0) (𝓝 c)):
    Tendsto (potentialPhi a b r) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y↦sphereMinus y (ringZ a b r y)) (𝓝[>] 0) (𝓝 0):=by
  have hh:Tendsto (fun y:ℝ↦y) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have rat:=((hz.const_mul 2).const_sub (1:ℝ)).div ((hz.const_mul 2).const_add (1:ℝ)) (by norm_num)
  constructor
  · have t:=(((hh.mul hv).mul rat).div_const 4).neg
    convert t using 1 <;> first | (funext y;unfold potentialPhi magneticBt;simp only [Pi.div_apply];ring) | norm_num
  · simpa [sphereMinus] using hh.mul (Real.continuous_sqrt.continuousAt.tendsto.comp rat)

#print axioms ring_fields
#print axioms source_jet
#print axioms interior_source
#print axioms edge_gauge
end AdS5CFT4.Moduli.LLM.Flux
