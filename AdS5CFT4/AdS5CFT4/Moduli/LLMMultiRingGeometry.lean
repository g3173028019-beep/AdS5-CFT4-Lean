import AdS5CFT4.Moduli.LLMYoungMultiRing
/-! Metric convergence for arbitrary nonempty disjoint concentric
multi-ring states. Strict inequalities at positive bulk height follow
from actual positive areas of the black set *and its complement*. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux
open Matrix Real Finset Filter MeasureTheory AdS5CFT4.Perturbative.Penrose
open scoped Topology BigOperators
variable {ι:Type*}[DecidableEq ι]
def region(a n:ℕ):Set ℂ:=annulus (sqrt a) (sqrt ((a+n:ℕ):ℝ))
def colored(I:Finset ι)(a n:ι→ℕ):Set ℂ:=⋃i∈I,region (a i) (n i)
theorem region_disjoint {I:Finset ι}{a n:ι→ℕ}(h:apart I a n):
    (I:Set ι).PairwiseDisjoint (fun i↦region (a i) (n i)):=by
  intro i hi j hj ne;apply Set.disjoint_left.mpr;intro p x y
  rcases h i hi j hj ne with e|e
  · exact (not_le_of_gt x.2) ((sqrt_le_sqrt (by exact_mod_cast e)).trans y.1)
  · exact (not_le_of_gt y.2) ((sqrt_le_sqrt (by exact_mod_cast e)).trans x.1)
theorem colored_meas (I:Finset ι)(a n:ι→ℕ):MeasurableSet (colored I a n):=
  I.measurableSet_biUnion (fun _ _↦annulus_meas _ _)
theorem union_probes {I:Finset ι}{a n:ι→ℕ}(h:apart I a n)(hn:∀i∈I,0<n i)(f:ℂ→ℝ)(fi:Integrable f):
    Tendsto (fun m↦∫p:ℂ,f p*symbol I a n m p) atTop (𝓝 (∫p in colored I a n,f p)):=by
  rw [colored,integral_biUnion_finset (s:=fun i↦region (a i) (n i)) I (fun _ _↦annulus_meas _ _) (region_disjoint h) (fun _ _↦fi.integrableOn)]
  exact multiple_probes h hn f fi
theorem ring_area_positive {a b:ℝ}(ha:0≤a)(hb:a<b):0<volume (annulus a b):=by
  let U:Set ℂ:={p|a<‖p‖ ∧ ‖p‖<b}
  have o:IsOpen U:=isOpen_Ioo.preimage continuous_norm
  have p:((a+b)/2:ℝ)≥0:=by linarith
  have ex:U.Nonempty:=⟨(((a+b)/2:ℝ):ℂ),by change a<‖(((a+b)/2:ℝ):ℂ)‖ ∧ ‖(((a+b)/2:ℝ):ℂ)‖<b;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p];constructor <;>linarith⟩
  exact (o.measure_pos volume ex).trans_le (measure_mono (fun _ ht↦⟨ht.1.le,ht.2⟩))
theorem bulk_bounds {D:Set ℂ}(meas:MeasurableSet D)(black:0<volume D)(white:0<volume Dᶜ)(r:ℝ){y:ℝ}(hy:0<y):
    -(1/2)<zfield D (r:ℂ) y ∧ zfield D (r:ℂ) y<1/2:=by
  have pos(E:Set ℂ)(em:MeasurableSet E)(ep:0<volume E):0<filling E (r:ℂ) y:=by
    rw [filling_original em,setIntegral_pos_iff_support_of_nonneg_ae (.of_forall (fun _↦nonneg_K _ _)) ((K_int hy).comp_sub_left (r:ℂ)).integrableOn]
    have e:Function.support (fun p:ℂ↦K y ((r:ℂ)-p))=Set.univ:=by
      ext p; simpa only [Function.mem_support,Set.mem_univ,iff_true] using (show 0<K y ((r:ℂ)-p) by unfold K rad;positivity).ne'
    rwa [e,Set.univ_inter]
  have b:=pos D meas black;have w:=pos Dᶜ meas.compl white;rw [complement meas _ hy] at w
  unfold zfield;constructor <;>linarith
theorem physical_areas {I:Finset ι}{a n:ι→ℕ}(non:I.Nonempty)(hn:∀i∈I,0<n i):
    0<volume (colored I a n) ∧ 0<volume (colored I a n)ᶜ:=by
  obtain ⟨i,hi⟩:=non
  have ab:sqrt (a i:ℝ)<sqrt ((a i+n i:ℕ):ℝ):=by apply sqrt_lt_sqrt (by positivity);exact_mod_cast Nat.lt_add_of_pos_right (hn i hi)
  let top:=I.sup (fun j↦a j+n j)
  let R:=sqrt (top:ℝ)
  constructor
  · apply (ring_area_positive (sqrt_nonneg _) ab).trans_le;apply measure_mono
    intro p hp;exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hp⟩⟩
  · apply (ring_area_positive (a:=R+1) (b:=R+2) (by dsimp [R];positivity) (by linarith)).trans_le;apply measure_mono
    intro p hp e;obtain ⟨j,e⟩:=Set.mem_iUnion.mp e;obtain ⟨hj,e⟩:=Set.mem_iUnion.mp e
    have le:sqrt ((a j+n j:ℕ):ℝ)≤R:=sqrt_le_sqrt (by dsimp only [top];exact_mod_cast (le_sup (f:=fun j↦a j+n j) hj))
    exact (not_le_of_gt e.2) (le.trans ((by linarith:R≤R+1).trans hp.1))
def scalarM(I:Finset ι)(a n:ι→ℕ)(m:ℕ)(r y:ℝ):ℝ:=1/2-∫p:ℂ,K y ((r:ℂ)-p)*symbol I a n m p
def azimuthM(I:Finset ι)(a n:ι→ℕ)(m:ℕ)(r y:ℝ):ℝ:=∫p:ℂ,(r*VY (r-p.re) (-p.im) y)*symbol I a n m p
def azimuthD(D:Set ℂ)(r y:ℝ):ℝ:=∫p in D,r*VY (r-p.re) (-p.im) y
theorem multiple_metric {I:Finset ι}{a n:ι→ℕ}(non:I.Nonempty)(h:apart I a n)(hn:∀i∈I,0<n i)
    (r:ℝ){y:ℝ}(hy:0<y)(v w:GlobalVel)(vr vy wr wy:ℝ):
    let D:=colored I a n
    Tendsto (fun m↦normMetric y r (scalarM I a n m r y) (azimuthM I a n m r y) v w vr vy wr wy) atTop
      (𝓝 (normMetric y r (zfield D (r:ℂ) y) (azimuthD D r y) v w vr vy wr wy)):=by
  let D:=colored I a n
  let z:=zfield D (r:ℂ) y
  have zm:Tendsto (fun m↦scalarM I a n m r y) atTop (𝓝 z):=by
    unfold z zfield;rw [filling_original (colored_meas _ _ _)]
    exact (union_probes h hn _ ((K_int hy).comp_sub_left (r:ℂ))).const_sub _
  have vm:Tendsto (fun m↦azimuthM I a n m r y) atTop (𝓝 (azimuthD D r y)):=by
    apply union_probes h hn;simpa only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub] using (((connection_kernels hy).2.comp_sub_left (r:ℂ)).const_mul r)
  obtain ⟨black,white⟩:=physical_areas non hn
  obtain ⟨x,q⟩:=bulk_bounds (colored_meas _ _ _) black white r hy
  change -(1/2:ℝ)<z at x;change z<1/2 at q
  have lo:0<1-2*z:=by linarith
  have hi:0<1+2*z:=by linarith
  have sq:0<1-4*z^2:=by nlinarith [mul_pos lo hi]
  have hz:hInv y z≠0:=by unfold hInv;positivity
  have hc:ContinuousAt (hInv y) z:=by unfold hInv;fun_prop (disch:=positivity)
  have pc:ContinuousAt (spherePlus y) z:=by unfold spherePlus;fun_prop (disch:=exact lo.ne')
  have mc:ContinuousAt (sphereMinus y) z:=by unfold sphereMinus;fun_prop (disch:=exact hi.ne')
  have t:=hc.tendsto.comp zm
  dsimp only;unfold normMetric
  exact (((t.neg.mul ((vm.mul_const _).const_add _)).mul ((vm.mul_const _).const_add _)).add
    (tendsto_const_nhds.div t hz)).add ((pc.tendsto.comp zm).mul_const _) |>.add ((mc.tendsto.comp zm).mul_const _)
#print axioms multiple_metric
end AdS5CFT4.Moduli.LLM.Flux
