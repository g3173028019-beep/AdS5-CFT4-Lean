import AdS5CFT4.Moduli.LLMRingQuantumSymbol
import AdS5CFT4.Moduli.LLMQuantumMetric

/-! Positive-height nonsimply-connected LLM geometry reconstructed as
the limit of actual finite-occupation Bargmann projectors of rectangular
states. No microscopic pure state is treated as a pointwise binary
boundary condition; taking the large-rank limit precedes the RR periods'
edge-height limit. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux
open Real Filter MeasureTheory Set
open AdS5CFT4.Perturbative.Penrose
open scoped Topology ComplexConjugate
def bandZ (K N m:ℕ)(r y:ℝ):ℝ:=1/2-∫p:ℂ,Kern y ((r:ℂ)-p)*bandProfile K N m p
where Kern:=LLM.K
def bandV(K N m:ℕ)(r y:ℝ):ℝ:=∫p:ℂ,(r*VY (r-p.re) (-p.im) y)*bandProfile K N m p

theorem band_fields {K N:ℕ}(hk:0<K)(hn:0<N){r y:ℝ}(hr:0≤r)(hy:0<y):
    let a:=sqrt (K:ℝ)
    let b:=sqrt ((K+N:ℕ):ℝ)
    Tendsto (fun m↦bandZ K N m r y) atTop (𝓝 (ringZ a b r y)) ∧
    Tendsto (fun m↦bandV K N m r y) atTop (𝓝 (ringV a b r y)) ∧
    ∀m,(∫p:ℂ,VX (r-p.re) (-p.im) y*bandProfile K N m p)=0:=by
  have a0:0<sqrt (K:ℝ):=by positivity
  have ab:sqrt (K:ℝ)<sqrt ((K+N:ℕ):ℝ):=by apply sqrt_lt_sqrt (by positivity);exact_mod_cast (by omega:K<K+N)
  obtain ⟨z,v⟩:=ring_fields a0 ab hy hr
  dsimp only;rw [←z,←v]
  constructor
  · unfold bandZ zfield;rw [filling_original (annulus_meas _ _)]
    exact (band_probes hk hn _ ((K_int hy).comp_sub_left (r:ℂ))).const_sub (1/2:ℝ)
  · constructor
    · apply band_probes hk hn
      simpa only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub] using
        (((connection_kernels hy).2.comp_sub_left (r:ℂ)).const_mul r)
    · intro m;apply radial_reflection;intro p;simp [bandProfile,discProfile]

theorem ring_metric_limit {K N:ℕ}(hk:0<K)(hn:0<N){r y:ℝ}(hr:0≤r)(hy:0<y)
    (v w:GlobalVel)(vr vy wr wy:ℝ):
    let a:=sqrt (K:ℝ)
    let b:=sqrt ((K+N:ℕ):ℝ)
    Tendsto (fun m↦normMetric y r (bandZ K N m r y) (bandV K N m r y) v w vr vy wr wy) atTop
       (𝓝 (normMetric y r (ringZ a b r y) (ringV a b r y) v w vr vy wr wy)):=by
  let a:=sqrt (K:ℝ)
  let b:=sqrt ((K+N:ℕ):ℝ)
  let z:=ringZ a b r y
  have a0:0<a:=by unfold a;positivity
  have ab:a<b:=by unfold a b;apply sqrt_lt_sqrt (by positivity);exact_mod_cast (by omega:K<K+N)
  have lo:0<1-2*z:=other_den a0 ab hy r
  have hi:0<1+2*z:=ring_positive_den a0 ab hy r
  have sq:0<1-4*z^2:=by nlinarith [mul_pos lo hi]
  have hz:hInv y z≠0:=by unfold hInv;positivity
  have hc:ContinuousAt (hInv y) z:=by unfold hInv;fun_prop (disch:=positivity)
  have pc:ContinuousAt (spherePlus y) z:=by unfold spherePlus;fun_prop (disch:=exact lo.ne')
  have mc:ContinuousAt (sphereMinus y) z:=by unfold sphereMinus;fun_prop (disch:=exact hi.ne')
  obtain ⟨x,V,_⟩:=band_fields hk hn hr hy
  have h:=hc.tendsto.comp x
  have p:=pc.tendsto.comp x
  have m:=mc.tendsto.comp x
  unfold normMetric
  exact (((h.neg.mul ((V.mul_const _).const_add _)).mul ((V.mul_const _).const_add _)).add
    (tendsto_const_nhds.div h hz)).add (p.mul_const _) |>.add (m.mul_const _)
#print axioms band_fields
#print axioms ring_metric_limit
end AdS5CFT4.Moduli.LLM.Flux
