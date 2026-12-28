import AdS5CFT4.Protected.VectorScaleDifferential
/-! # Integrated spin-one variation from exact positive real dilations
The dimensionless Mellin convention has k=2−s−t. The infinitesimal
four-distance deformation acts by 2(t−k); the two Maxwell vertices give
twice this derivative. No large-scalar-spin extrapolation is involved. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorScale
open Real MeasureTheory Set Filter Contact Four Mellin BFExchange
open scoped Topology
def index (b:Strip):=2*b.s+4*b.t-4

private lemma scaleQ_law {q:ℝ} (h:0<q) (w:Domain):
    scaledQ q (stretch q w).2.1 (stretch q w).2.2 (stretch q w).1=
    q^2*scaledQ 1 w.2.1 w.2.2 w.1:=by
  unfold stretch scaledQ plus minus fixed;dsimp;field_simp [h.ne'] <;> ring

private lemma newPower {q:ℝ} (h:0<q) (n:ℕ) (u:ℝ):(q^n)^u=q^((n:ℝ)*u):=by rw [←rpow_natCast,←rpow_mul h.le]
private lemma stretch_weight (b:Strip) {q:ℝ} (hq:0<q) {w:Domain} (h:w∈Support):
    q^8*density b q (stretch q w)=q^index b*density b 1 w:=by
  obtain ⟨⟨y,z,x⟩,u,v⟩:=h;simp only [mem_Ioi] at *
  have hd:scaledQ 1 w.2.1 w.2.2 w.1≠0:=by rw [baseQ];unfold Mellin.Q;positivity
  rw [density,scaleQ_law hq];simp only [numer,stretch,Prod.fst,Prod.snd]
  rw [mul_rpow (sq_nonneg _) u.le,mul_rpow (pow_nonneg hq.le _) v.le,newPower hq 2,newPower hq 4]
  have C:q^index b=q^((2:ℝ)*(b.s-1))*q^((4:ℝ)*(b.t-1))*q^2:=by
    rw [←rpow_add hq,←rpow_natCast q 2,←rpow_add hq];congr 1;unfold index;norm_num;ring
  rw [C,density,numer];norm_num;field_simp [hq.ne',u.ne',hd] <;> ring

theorem scaled_transform (b:Strip) {q:ℝ} (hq:0<q):
    (∫ w,density b q w ∂measure)=q^index b*(∫ w,density b 1 w ∂measure):=by
  rw [five_scale hq (density b q),←integral_const_mul];exact integral_congr_ae (supportAE.mono fun _ h=>stretch_weight b hq h)

theorem tangent_transform (b:Strip) (hd:b.d=2) (hs:1<b.s):
    (∫ w,variation b 1 w ∂measure)=index b*(∫ w,density b 1 w ∂measure):=by
  have A:=(true_derivative b hd hs).2
  have H:=((hasDerivAt_id (1:ℝ)).rpow_const (p:=index b) (Or.inl one_ne_zero)).mul_const (∫ w,density b 1 w ∂measure)
  have e:(fun q=>q^index b*(∫ w,density b 1 w ∂measure))=ᶠ[𝓝 (1:ℝ)] (fun q=>∫ w,density b q w ∂measure):=
    (lt_mem_nhds (zero_lt_one:0<(1:ℝ))).mono (fun q h=>(scaled_transform b h).symm)
  have G:=H.congr_of_eventuallyEq e.symm
  simpa only [id_eq,one_rpow,mul_one,one_mul] using A.unique G

def rawShape (U V:ℝ) (a:Shape):=a.2.1/(U*(scaledQ 1 U V a)^3)
def spinShape (U V:ℝ) (a:Shape):= -6*(plus a-minus V a)/scaledQ 1 U V a*rawShape U V a
def spinProfile (U V:ℝ):=π^2/4*∫ a,spinShape U V a ∂triples
def spinPole (b:Strip):=4*(b.t-b.k)*barePole b.s

theorem scalar_read (b:Strip) (hd:b.d=2) (hs:1<b.s):
    (∫ w,density b 1 w ∂measure)=inverseTransform b:=by
  rw [show (∫ w,density b 1 w ∂measure)=∫ uv:Pair,(∫ a:Shape,density b 1 (a,uv) ∂triples) ∂pairs by
    simpa only [measure] using integral_prod_symm (density b 1) (base_L1 b hd hs)]
  unfold inverseTransform;apply integral_congr_ae;filter_upwards [uv_positive] with uv h
  rw [invProfile,←integral_const_mul];apply integral_congr_ae;filter_upwards [cone_ae] with a ha
  rw [base_kernel b hd (show (a,uv)∈Support from ⟨ha,h⟩)];unfold invWeights weights;ring

theorem spin_mellin (b:Strip) (hd:b.d=2) (hs:1<b.s):
    (∫ uv:Pair,uv.1^(b.s-1)*uv.2^(b.t-1)*spinProfile uv.1 uv.2 ∂pairs)=
       spinPole b*(Gamma b.s^2*Gamma b.t^2*Gamma b.k^2):=by
  have H:=(true_derivative b hd hs).1
  have pair (uv:Pair):uv.1^(b.s-1)*uv.2^(b.t-1)*spinProfile uv.1 uv.2=
      (π^2/2)*∫ a:Shape,variation b 1 (a,uv) ∂triples:=by
    rw [spinProfile,←mul_assoc,←integral_const_mul,←integral_const_mul];apply integral_congr_ae
    filter_upwards with a;unfold spinShape rawShape variation numer;dsimp only;ring
  simp_rw [pair];rw [integral_const_mul,←integral_prod_symm _ H,tangent_transform b hd hs,scalar_read b hd hs]
  have S:=exchange_pole b hd hs
  have e (uv:Pair):uv.1^(b.s-1)*uv.2^(b.t-1)*(π^2/4*invProfile 2 uv.1 uv.2)=
      π^2/4*(uv.1^(b.s-1)*uv.2^(b.t-1)*invProfile b.d uv.1 uv.2):=by rw [hd];ring
  simp_rw [e] at S;rw [integral_const_mul] at S
  change π^2/4*inverseTransform b=_ at S
  unfold spinPole;rw [mul_assoc,←S];unfold index Strip.k;rw [hd];ring
end AdS5CFT4.Protected.Witten.VectorScale
#print axioms AdS5CFT4.Protected.Witten.VectorScale.spin_mellin
