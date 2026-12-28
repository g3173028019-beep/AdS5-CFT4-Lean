import AdS5CFT4.Protected.VectorScaleCoordinates
/-! # Justified variation of an absolutely convergent exchange Mellin integral
On the strip 1<s,0<t,s+t<2 the undeformed weight is absolutely integrable.
For 1/2<q<2 every differentiated density is bounded by 192 times this
undeformed positive density. This is the local domination needed to take
the derivative under all five integrals, including the unbounded rays. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorScale
open Real MeasureTheory Set Filter Contact Four Mellin BFExchange
open scoped Topology

def plus (a:Shape):=a.1+a.2.2*a.2.1
def minus (V:ℝ) (a:Shape):=V*a.2.2+a.1*a.2.1
def fixed (U:ℝ) (a:Shape):=a.2.1+U*a.1*a.2.2
def scaledQ (q U V:ℝ) (a:Shape):=q*plus a+minus V a/q+fixed U a
def numer (b:Strip) (w:Domain):=w.2.1^(b.s-1)*w.2.2^(b.t-1)*w.1.2.1/w.2.1
def density (b:Strip) (q:ℝ) (w:Domain):=numer b w/(scaledQ q w.2.1 w.2.2 w.1)^3
def variation (b:Strip) (q:ℝ) (w:Domain):= -3*numer b w*(plus w.1-minus w.2.2 w.1/q^2)/(scaledQ q w.2.1 w.2.2 w.1)^4
lemma baseQ (U V:ℝ) (a:Shape):scaledQ 1 U V a=Mellin.Q U V a.2.2 a.1 a.2.1:=by unfold scaledQ plus minus fixed Mellin.Q;ring
lemma pieces {w:Domain} (h:w∈Support):0<plus w.1∧0<minus w.2.2 w.1∧0<fixed w.2.1 w.1:=by
  obtain ⟨⟨y,z,x⟩,u,v⟩:=h;simp only [mem_Ioi] at *;unfold plus minus fixed;exact ⟨by positivity,by positivity,by positivity⟩

private lemma oldL1 (b:Strip) (hs:1<b.s):Integrable (Function.uncurry (invWeights b)) measure:=by
  let k:=(2*b.d-1)/(b.s-1)
  have hk:0<k:=div_pos (by linarith [b.sum_lt,b.ht]) (by linarith)
  have H:=rectangular_weights b
  have ee:(fun a=>∫ uv,invWeights b a uv ∂pairs) =ᵐ[triples] fun a=>k*(∫ uv,weights b a uv ∂pairs):=
    (cone_ae.and H.prod_right_ae).mono fun _ h=>(inv_pair b hs h.1 h.2).2
  apply (integrable_prod_iff (by unfold Function.uncurry invWeights weights fraction shape Mellin.Q;fun_prop)).mpr
  constructor
  · exact (cone_ae.and H.prod_right_ae).mono fun _ h=>(inv_pair b hs h.1 h.2).1
  · apply (H.integral_prod_left.const_mul k).congr
    filter_upwards [cone_ae,ee] with a ha e
    change k*(∫ uv,weights b a uv ∂pairs)=∫ uv,‖invWeights b a uv‖ ∂pairs
    rw [←e];apply integral_congr_ae
    filter_upwards [uv_positive] with uv h
    rw [Real.norm_of_nonneg];unfold invWeights;apply mul_nonneg (inv_pos.mpr (ratios_bound h.1 h.2 ha).1).le
    obtain ⟨y,z,x⟩:=ha;obtain ⟨u,v⟩:=h;simp only [mem_Ioi] at *;unfold weights shape Mellin.Q;positivity

lemma base_kernel (b:Strip) (hd:b.d=2) {w:Domain} (h:w∈Support):
    density b 1 w=invWeights b w.1 w.2:=by
  obtain ⟨⟨y,z,x⟩,u,v⟩:=h
  simp only [mem_Ioi] at *
  have H:0<Mellin.Q w.2.1 w.2.2 w.1.2.2 w.1.1 w.1.2.1:=by unfold Mellin.Q;positivity
  unfold density numer invWeights fraction weights shape;rw [baseQ,hd]
  norm_num [Real.rpow_neg_eq_inv_rpow];field_simp [x.ne',y.ne',u.ne',H.ne'] <;> ring

lemma base_L1 (b:Strip) (hd:b.d=2) (hs:1<b.s):Integrable (density b 1) measure:=
  (oldL1 b hs).congr (supportAE.mono fun _ h=>(base_kernel b hd h).symm)

private lemma scalar_prime {A B C W q:ℝ} (hA:0<A) (hB:0<B) (hC:0<C) (hq:0<q):
    HasDerivAt (fun t=>W/(t*A+B/t+C)^3) (-3*W*(A-B/q^2)/(q*A+B/q+C)^4) q:=by
  have D:0<q*A+B/q+C:=by positivity
  have H:=(((hasDerivAt_id q).mul_const A).add ((hasDerivAt_const q B).div (hasDerivAt_id q) hq.ne')).add_const C
  have hd:HasDerivAt (fun t=>t*A+B/t+C) (A-B/q^2) q:=by
    convert H using 1 <;> first | rfl | (simp;ring)
  have Z:=(hd.rpow_const (p:=(-3:ℝ)) (Or.inl D.ne')).const_mul W
  convert Z using 1
  · funext t;norm_num [rpow_neg_eq_inv_rpow,div_eq_mul_inv,inv_pow]
  · norm_num [rpow_neg_eq_inv_rpow,div_eq_mul_inv,inv_pow];ring

private lemma domination {A B C W q:ℝ} (hA:0<A) (hB:0<B) (hC:0<C) (hW:0≤W) (lo:1/2<q) (hi:q<2):
    ‖-3*W*(A-B/q^2)/(q*A+B/q+C)^4‖≤192*(W/(A+B+C)^3):=by
  have q0:0<q:=by linarith
  have Q:0<A+B+C:=by positivity
  have Q1:0<q*A+B/q+C:=by positivity
  have LB:(A+B+C)/2≤q*A+B/q+C:=by
    have e:B/2≤B/q:=(le_div_iff₀ q0).mpr (by nlinarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr lo.le) hA.le]
  have hiq:B/q^2≤4*B:=(div_le_iff₀ (sq_pos_of_pos q0)).mpr (by nlinarith [mul_nonneg (by nlinarith [sq_nonneg (q-1/2)] : 0≤4*q^2-1) hB.le])
  have AM:|A-B/q^2|≤4*(A+B+C):=by apply abs_le.mpr;constructor <;> linarith [div_pos hB (sq_pos_of_pos q0)]
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_mul,abs_of_nonneg hW,abs_of_pos (pow_pos Q1 4)];norm_num
  calc _ ≤ (3*W*(4*(A+B+C)))/((A+B+C)/2)^4 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left AM (by positivity))
          (pow_pos (half_pos Q) 4) (pow_le_pow_left₀ (half_pos Q).le LB _)
       _ = _ := by field_simp [Q.ne'] <;> ring

theorem true_derivative (b:Strip) (hd:b.d=2) (hs:1<b.s):
    Integrable (variation b 1) measure ∧
    HasDerivAt (fun q=>∫ w,density b q w ∂measure) (∫ w,variation b 1 w ∂measure) 1:=by
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:=Ioo (1/2:ℝ) 2) (bound:=fun w=>192*density b 1 w) (Ioo_mem_nhds (by norm_num) (by norm_num))
  · exact Eventually.of_forall fun q=>by apply Measurable.aestronglyMeasurable;unfold density numer scaledQ plus minus fixed;fun_prop
  · exact base_L1 b hd hs
  · apply Measurable.aestronglyMeasurable;unfold variation numer scaledQ plus minus fixed;fun_prop
  · filter_upwards [supportAE] with w h
    obtain ⟨A,B,C⟩:=pieces h;obtain ⟨⟨y,z,x⟩,u,v⟩:=h
    simp only [mem_Ioi] at *
    intro q hq;have W:0≤numer b w:=by unfold numer;positivity
    simpa only [variation,density,scaledQ,one_mul,div_one] using domination A B C W hq.1 hq.2
  · exact (base_L1 b hd hs).const_mul _
  · filter_upwards [supportAE] with w h
    obtain ⟨A,B,C⟩:=pieces h
    intro q hq;exact scalar_prime A B C (by linarith [hq.1])
end AdS5CFT4.Protected.Witten.VectorScale
#print axioms AdS5CFT4.Protected.Witten.VectorScale.true_derivative
