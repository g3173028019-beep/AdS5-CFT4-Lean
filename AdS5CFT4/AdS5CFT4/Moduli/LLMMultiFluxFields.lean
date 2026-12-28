import AdS5CFT4.Moduli.LLMFluxRingFields
/-! Exact scalar and angular connection of a finite collection of
strictly separated concentric annuli. The zero inner radius (central
disk) is allowed. The total supergravity gauge terms below will be
built from this total z,V, not summed from individual RR potentials. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux.Multi
open Real Set Metric Filter MeasureTheory Finset
open scoped Topology BigOperators
variable {ι:Type*}[DecidableEq ι]

structure Bands (ι:Type*) where
  I:Finset ι
  a:ι→ℝ
  b:ι→ℝ
  positive:∀i∈I,0≤a i ∧ a i<b i
  separate:∀i∈I,∀j∈I,i≠j→b i<a j ∨ b j<a i
  nonempty:I.Nonempty

def Bands.black (B:Bands ι):Set ℂ:=⋃i∈B.I,annulus (B.a i) (B.b i)
def Z(B:Bands ι)(r y:ℝ):ℝ:=1/2+∑i∈B.I,(diskZ (B.b i) r y-diskZ (B.a i) r y)
def V(B:Bands ι)(r y:ℝ):ℝ:=∑i∈B.I,(diskV (B.b i) r y-diskV (B.a i) r y)

theorem black_meas (B:Bands ι):MeasurableSet B.black:=
  B.I.measurableSet_biUnion (fun _ _=>annulus_meas _ _)
theorem black_disjoint (B:Bands ι):
    (B.I:Set ι).PairwiseDisjoint (fun i=>annulus (B.a i) (B.b i)):=by
  intro i hi j hj ne
  apply Set.disjoint_left.mpr
  intro p x y
  rcases B.separate i hi j hj ne with e|e
  · exact (not_lt_of_ge (e.le.trans y.1)) x.2
  · exact (not_lt_of_ge (e.le.trans x.1)) y.2

theorem ring_fields_nonneg {a b r y:ℝ}(ha:0≤a)(ab:a<b)(hr:0≤r)(hy:0<y):
    (∫w in annulus a b,K y ((r:ℂ)-w))=diskZ a r y-diskZ b r y ∧
    (∫w in annulus a b,r*VY (r-w.re) (-w.im) y)=diskV b r y-diskV a r y:=by
  have sub:ball (0:ℂ) a⊆ball 0 b:=ball_subset_ball ab.le
  have ki:=((K_int hy).comp_sub_left (r:ℂ)).integrableOn (s:=ball (0:ℂ) b)
  have vi:IntegrableOn (fun w:ℂ=>r*VY (r-w.re) (-w.im) y) (ball 0 b):=by
    simpa using ((((connection_kernels hy).2.comp_sub_left (r:ℂ)).const_mul r).integrableOn (s:=ball (0:ℂ) b))
  obtain ⟨za,va⟩:=disk_convolution ha hr hy
  obtain ⟨zb,vb⟩:=disk_convolution (ha.trans ab.le) hr hy
  constructor
  · rw [←za,←zb,zfield,zfield,filling_original measurableSet_ball,
      filling_original measurableSet_ball,annulus_difference,setIntegral_sdiff measurableSet_ball ki sub]
    ring
  · rw [←va,←vb,annulus_difference,setIntegral_sdiff measurableSet_ball vi sub]
    rfl

theorem actual_fields (B:Bands ι){r y:ℝ}(hr:0≤r)(hy:0<y):
    zfield B.black (r:ℂ) y=Z B r y ∧
    (∫w in B.black,r*VY (r-w.re) (-w.im) y)=V B r y:=by
  have ki:=((K_int hy).comp_sub_left (r:ℂ))
  have vi:Integrable (fun w:ℂ=>r*VY (r-w.re) (-w.im) y):=by
    simpa using (((connection_kernels hy).2.comp_sub_left (r:ℂ)).const_mul r)
  constructor
  · unfold zfield Z;rw [filling_original (black_meas B),Bands.black,
      integral_biUnion_finset B.I (fun _ _=>annulus_meas _ _) (black_disjoint B) (fun _ _=>ki.integrableOn)]
    have eq:(∑i∈B.I,∫w in annulus (B.a i) (B.b i),K y ((r:ℂ)-w))=
        ∑i∈B.I,(diskZ (B.a i) r y-diskZ (B.b i) r y):=by
      apply sum_congr rfl
      intro i hi
      exact (ring_fields_nonneg (B.positive i hi).1 (B.positive i hi).2 hr hy).1
    rw [eq,sum_sub_distrib,sum_sub_distrib]
    ring
  · unfold V Bands.black
    rw [integral_biUnion_finset B.I (fun _ _=>annulus_meas _ _) (black_disjoint B) (fun _ _=>vi.integrableOn)]
    apply sum_congr rfl
    intro i hi
    exact (ring_fields_nonneg (B.positive i hi).1 (B.positive i hi).2 hr hy).2

theorem black_pos (B:Bands ι):0<volume B.black:=by
  obtain ⟨i,hi⟩:=B.nonempty
  obtain ⟨a0,ab⟩:=B.positive i hi
  let U:Set ℂ:={p|B.a i<‖p‖ ∧ ‖p‖<B.b i}
  have o:IsOpen U:=isOpen_Ioo.preimage continuous_norm
  have p:((B.a i+B.b i)/2:ℝ)≥0:=by linarith
  have ex:U.Nonempty:=⟨(((B.a i+B.b i)/2:ℝ):ℂ),by
    change B.a i<‖(((B.a i+B.b i)/2:ℝ):ℂ)‖ ∧ ‖(((B.a i+B.b i)/2:ℝ):ℂ)‖<B.b i
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p];constructor <;>linarith⟩
  apply (o.measure_pos volume ex).trans_le
  apply measure_mono
  intro w hw
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,⟨hw.1.le,hw.2⟩⟩⟩

theorem white_pos (B:Bands ι):0<volume B.blackᶜ:=by
  let top:=∑i∈B.I,B.b i
  have nonneg:∀i∈B.I,0≤B.b i:=fun i hi=>(B.positive i hi).1.trans (B.positive i hi).2.le
  have t0:0≤top:=sum_nonneg nonneg
  let U:Set ℂ:={p|top+1<‖p‖}
  have o:IsOpen U:=isOpen_Ioi.preimage continuous_norm
  have ex:U.Nonempty:=⟨((top+2:ℝ):ℂ),by
    change top+1<‖((top+2:ℝ):ℂ)‖
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    linarith⟩
  apply (o.measure_pos volume ex).trans_le
  apply measure_mono
  intro w hw h
  obtain ⟨i,h⟩:=Set.mem_iUnion.mp h
  obtain ⟨hi,e⟩:=Set.mem_iUnion.mp h
  have le:B.b i≤top:=single_le_sum nonneg hi
  exact (not_lt_of_ge (le.trans (by change top+1<‖w‖ at hw;linarith))) e.2

theorem fields_range (B:Bands ι){y:ℝ}(hy:0<y)(r:ℝ):
    -(1/2)<Z B r y ∧ Z B r y<1/2:=by
  have even:Z B r y=Z B |r| y:=by
    unfold Z;congr 1;apply sum_congr rfl;intro i _
    simp [diskZ,disc,AdS5CFT4.Moduli.LLM.B,sq_abs]
  rw [even,←(actual_fields B (abs_nonneg r) hy).1]
  have pos(E:Set ℂ)(em:MeasurableSet E)(ep:0<volume E):0<filling E ((|r|:ℝ):ℂ) y:=by
    rw [filling_original em,setIntegral_pos_iff_support_of_nonneg_ae (.of_forall (fun _=>nonneg_K _ _)) ((K_int hy).comp_sub_left ((|r|:ℝ):ℂ)).integrableOn]
    have e:Function.support (fun p:ℂ=>K y (((|r|:ℝ):ℂ)-p))=Set.univ:=by
      ext p
      simpa only [Function.mem_support,Set.mem_univ,iff_true] using (show 0<K y (((|r|:ℝ):ℂ)-p) by unfold K rad;positivity).ne'
    rwa [e,Set.univ_inter]
  have b:=pos B.black (black_meas B) (black_pos B)
  have w:=pos B.blackᶜ (black_meas B).compl (white_pos B)
  rw [complement (black_meas B) _ hy] at w
  unfold zfield
  constructor <;>linarith

#print axioms actual_fields
#print axioms fields_range
end AdS5CFT4.Moduli.LLM.Flux.Multi
