import AdS5CFT4.Protected.TauDiskCoordinates

/-! The first nonlinear vertex of the actual IIB scalar sigma model
after the exact disk-coordinate transformation. The original cubic
term in upper-half-plane coordinates is a coordinate artifact: along
all canonical field and derivative jets the transformed local
density is an even function of the field count. The genuine quartic
term is fixed, with an exact sixth-order remainder. These statements
do not include gravitational exchange or other IIB fields. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau.Disk
open Filter Real Complex Finset
open scoped Topology BigOperators
def kinetic{n:ℕ}(g:Metric n)(p q:Jet n):ℝ:=contract g p p+contract g q q
def quadratic{n:ℕ}(g:Metric n)(p q:Jet n):ℝ:=-kinetic g p q/2
def quartic{n:ℕ}(g:Metric n)(x y:ℝ)(p q:Jet n):ℝ:=-(x^2+y^2)*kinetic g p q/4
def radialA(x y:ℝ):ℝ:=(x^2+y^2)/4
def remainder{n:ℕ}(g:Metric n)(x y:ℝ)(p q:Jet n)(ε:ℝ):ℝ:=
  -(kinetic g p q)/2*(radialA x y)^2*(3-2*ε^2*radialA x y)/(1-ε^2*radialA x y)^2
lemma homogeneous_kinetic{n:ℕ}(g:Metric n)(p q:Jet n)(ε:ℝ):
 kinetic g (ε • p) (ε • q)=ε^2*kinetic g p q:=by unfold kinetic;rw [contract_scale,contract_scale];ring
theorem exact_even{n:ℕ}(g:Metric n)(x y:ℝ)(p q:Jet n)(ε:ℝ):
  canonicalLag g ((-ε)*x) ((-ε)*y) ((-ε) • p) ((-ε) • q)=
  canonicalLag g (ε*x) (ε*y) (ε • p) (ε • q):=by
  unfold canonicalLag
  simp only [contract_scale]
  ring
/-- Exact local action to order four, with a smooth sixth-order
coefficient throughout a neighbourhood of the background. -/
theorem exact_fourth{n:ℕ}(g:Metric n)(x y:ℝ)(p q:Jet n)(ε:ℝ)
   (h:1-ε^2*radialA x y≠0):
  canonicalLag g (ε*x) (ε*y) (ε • p) (ε • q)=
   ε^2*quadratic g p q+ε^4*quartic g x y p q+ε^6*remainder g x y p q ε:=by
  unfold canonicalLag quadratic quartic remainder kinetic
  rw [contract_scale,contract_scale,show 1-((ε*x)^2+(ε*y)^2)/4=
      1-ε^2*radialA x y by unfold radialA;ring]
  rw [show x^2+y^2=4*radialA x y by unfold radialA;ring]
  generalize ha:radialA x y=A at *
  field_simp [h]
  ring
lemma continuous_remainder{n:ℕ}(g:Metric n)(x y:ℝ)(p q:Jet n):
    ContinuousAt (remainder g x y p q) 0:=by
  unfold remainder;fun_prop (disch:=norm_num)
theorem actual_quartic_limit{n:ℕ}(g:Metric n)(x y:ℝ)(p q:Jet n):
    Tendsto (fun ε:ℝ=>(canonicalLag g (ε*x) (ε*y) (ε • p) (ε • q)-ε^2*quadratic g p q)/ε^4)
      (𝓝[≠] 0) (𝓝 (quartic g x y p q)):=by
  let f:=fun ε:ℝ=>quartic g x y p q+ε^2*remainder g x y p q ε
  have A:ContinuousAt f 0:=continuousAt_const.add ((continuousAt_id.pow 2).mul
      (continuous_remainder g x y p q))
  have V:f 0=quartic g x y p q:=by simp [f]
  have E:Tendsto f (𝓝[≠] 0) (𝓝 (f 0)):=A.tendsto.mono_left nhdsWithin_le_nhds
  rw [V] at E
  apply E.congr'
  have H:ContinuousAt (fun ε:ℝ=>1-ε^2*radialA x y) 0:=by fun_prop
  have J:∀ᶠ ε in 𝓝 (0:ℝ),1-ε^2*radialA x y≠0:=H.eventually_ne (by simp)
  filter_upwards [J.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε h h0
  have Q:ε≠0:=h0
  rw [exact_fourth g x y p q ε h]
  unfold f
  field_simp [Q]
  ring
/-- Complexified quartic coefficient, before identifying the two
complex field variables as conjugates. A real physical field is
the conjugate slice; the independent variables allow actual
charged-polarization contact extraction. -/
def kineticC{n:ℕ}(g:Metric n)(v w:Fin n→ℂ):ℂ:=
  ∑i:Fin n,∑j:Fin n,(g i j:ℂ)*v i*w j
def quarticC{n:ℕ}(g:Metric n)(a b:ℂ)(v w:Fin n→ℂ):ℂ:=-4*a*b*kineticC g v w
lemma kineticC_symmetric{n:ℕ}(g:Metric n)(h:∀i j,g i j=g j i)(v w:Fin n→ℂ):
    kineticC g v w=kineticC g w v:=by
  unfold kineticC;rw [sum_comm]
  apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj;rw [h j i];ring
lemma real_slice{n:ℕ}(g:Metric n)(h:∀i j,g i j=g j i)(v:Fin n→ℂ):
    kineticC g v (fun i=>star (v i))=(jetPair g v:ℂ):=by
  have L:Complex.re (kineticC g v (fun i=>star (v i)))=jetPair g v:=by
    unfold kineticC jetPair contract reJet imJet
    simp only [Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.star_def,Complex.conj_re,Complex.conj_im,zero_mul,mul_zero,add_zero,zero_add,sub_zero,←sum_add_distrib]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  have M:star (kineticC g v (fun i=>star (v i)))=kineticC g v (fun i=>star (v i)):=by
    calc
      star (kineticC g v (fun i=>star (v i)))=kineticC g (fun i=>star (v i)) v:=by
        unfold kineticC
        simp
      _=_:=kineticC_symmetric g h _ _
  apply Complex.ext
  · simpa using L
  · have E:=congrArg Complex.im M
    simp only [Complex.star_def,Complex.conj_im,Complex.ofReal_im] at E ⊢
    linarith
lemma physical_complex_vertex{n:ℕ}(g:Metric n)(h:∀i j,g i j=g j i)(w:ℂ)(v:Fin n→ℂ):
  quarticC g w (star w) v (fun i=>star (v i))=(-4*normSq w*jetPair g v:ℝ):=by
  unfold quarticC
  rw [real_slice g h,mul_assoc (-4:ℂ) w (star w),show w*star w=(normSq w:ℂ) by exact Complex.mul_conj _]
  push_cast
  ring
theorem canonical_quartic_slice{n:ℕ}(g:Metric n)(h:∀i j,g i j=g j i)(x y:ℝ)(p q:Jet n):
    quarticC g (canonicalW x y) (star (canonicalW x y)) (canonicalJet p q)
      (fun i=>star (canonicalJet p q i))=(quartic g x y p q:ℂ):=by
  rw [physical_complex_vertex g h,canonical_norm,canonical_pair]
  unfold quartic kinetic
  push_cast
  ring
#print axioms exact_fourth
#print axioms actual_quartic_limit
#print axioms canonical_quartic_slice
end AdS5CFT4.Protected.Tau.Disk
