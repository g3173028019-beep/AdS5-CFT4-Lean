import AdS5CFT4.Gauge.KIScalarAllPotential
import Mathlib.Analysis.Complex.Basic
/-! Historical generic positive weighted complex work mathematics,
isolated from MaxwellCanonicalWork (cold graph otherwise includes
many unrelated dynamics). No new physical claim in this helper.
The actual improved KI gravitational coefficients instantiate it. -/
noncomputable section
namespace AdS5CFT4.Gauge.KIAll
open Real Complex Filter Set
open scoped Topology ComplexConjugate
def workC(W:UP):ℂ:=conj W.1*W.2
def absSq(z:ℂ):ℝ:=z.re^2+z.im^2
theorem absSq_nonneg(z:ℂ):0≤absSq z:=by unfold absSq;positivity
theorem absSq_eq_zero {z:ℂ}(h:absSq z=0):z=0:=by
  unfold absSq at h
  apply Complex.ext <;>simp
  · nlinarith [sq_nonneg z.im]
  · nlinarith [sq_nonneg z.re]
namespace General
def row(a b c:ℝ→ℝ)(q:ℂ)(s:ℝ)(W:UP):UP:=((a s:ℂ)*W.2,((b s:ℂ)*q^2+(c s:ℂ))*W.1)
def Solves(a b c:ℝ→ℝ)(q:ℂ)(W:ℝ→UP):Prop:=
  ∀s∈exterior,HasDerivAt W (row a b c q s (W s)) s
def weighted(q:ℂ)(W:UP):ℝ:=(conj q*workC W).re
def density(a b c:ℝ→ℝ)(q:ℂ)(s:ℝ)(W:UP):ℝ:=
  q.re*(a s*absSq W.2+(b s*absSq q+c s)*absSq W.1)
theorem conj_sq(z:ℂ):conj z*z=(absSq z:ℂ):=by
  apply Complex.ext
  · change (conj z*z).re=absSq z
    simp [Complex.mul_re,Complex.conj_re,Complex.conj_im,absSq] <;>ring
  · simp [Complex.mul_im,Complex.conj_re,Complex.conj_im];ring
theorem actual_work {a b c:ℝ→ℝ}{q:ℂ}{W:ℝ→UP}(D:Solves a b c q W){s:ℝ}(hs:s∈exterior):
    HasDerivAt (fun t=>workC (W t))
      ((a s:ℂ)*(absSq (W s).2:ℂ)+((b s:ℂ)*q^2+(c s:ℂ))*(absSq (W s).1:ℂ)) s:=by
  have V:=D s hs
  have F:HasDerivAt (fun t=>(W t).1) (row a b c q s (W s)).1 s:=by simpa using V.hasFDerivAt.fst.hasDerivAt
  have J:HasDerivAt (fun t=>(W t).2) (row a b c q s (W s)).2 s:=by simpa using V.hasFDerivAt.snd.hasDerivAt
  have C:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s F
  apply (C.mul J).congr_deriv
  unfold row
  change conj ((a s:ℂ)*(W s).2)*(W s).2+conj (W s).1*(((b s:ℂ)*q^2+(c s:ℂ))*(W s).1)=_
  rw [map_mul,Complex.conj_ofReal]
  calc _=(a s:ℂ)*(conj (W s).2*(W s).2)+((b s:ℂ)*q^2+(c s:ℂ))*(conj (W s).1*(W s).1):=by ring
    _=_:=by rw [conj_sq,conj_sq]
theorem actual_weighted_deriv {a b c:ℝ→ℝ}{q:ℂ}{W:ℝ→UP}(D:Solves a b c q W){s:ℝ}(hs:s∈exterior):
    HasDerivAt (fun t=>weighted q (W t)) (density a b c q s (W s)) s:=by
  apply (reCLM.hasFDerivAt.comp_hasDerivAt s ((actual_work D hs).const_mul (conj q))).congr_deriv
  unfold density absSq
  simp only [reCLM_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,pow_two,zero_mul,mul_zero,zero_add,add_zero]
  ring
theorem density_positive {a b c:ℝ→ℝ}{q:ℂ}(hq:0<q.re){s:ℝ}
    (ha:0<a s)(hb:0<b s)(hc:0≤c s)(W:UP):
    0≤density a b c q s W∧(density a b c q s W=0→W=0):=by
  have Q:0<absSq q:=by
    unfold absSq
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hq) (sq_nonneg _)
  have B:0<b s*absSq q+c s:=add_pos_of_pos_of_nonneg (mul_pos hb Q) hc
  have F:=absSq_nonneg W.1
  have J:=absSq_nonneg W.2
  constructor
  · exact mul_nonneg hq.le (add_nonneg (mul_nonneg ha.le J) (mul_nonneg B.le F))
  · intro e
    unfold density at e
    have Z:a s*absSq W.2+(b s*absSq q+c s)*absSq W.1=0:=
      (mul_eq_zero.mp e).resolve_left hq.ne'
    have F0:(b s*absSq q+c s)*absSq W.1=0:=by
      linarith [mul_nonneg ha.le J,mul_nonneg B.le F]
    have J0:a s*absSq W.2=0:=by linarith
    exact Prod.ext (absSq_eq_zero ((mul_eq_zero.mp F0).resolve_left B.ne'))
        (absSq_eq_zero ((mul_eq_zero.mp J0).resolve_left ha.ne'))
theorem no_growth {a b c:ℝ→ℝ}{q:ℂ}(hq:0<q.re){W:ℝ→UP}(D:Solves a b c q W)
    (ha:∀s∈exterior,0<a s)(hb:∀s∈exterior,0<b s)(hc:∀s∈exterior,0≤c s)
    (UV:Tendsto (fun s=>workC (W s)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (IR:Tendsto (fun s=>workC (W s)) (𝓝[<] (1:ℝ)) (𝓝 0)):
    ∀s∈exterior,W s=0:=by
  have R:Tendsto (fun z:ℂ=>(conj q*z).re) (𝓝 0) (𝓝 0):=by
    have C:Continuous (fun z:ℂ=>(conj q*z).re):=Complex.continuous_re.comp (continuous_const.mul continuous_id)
    simpa only [mul_zero,Complex.zero_re] using (C.continuousAt (x:=(0:ℂ))).tendsto
  have u:Tendsto (fun s=>weighted q (W s)) (𝓝[>] (0:ℝ)) (𝓝 0):=R.comp UV
  have i:Tendsto (fun s=>weighted q (W s)) (𝓝[<] (1:ℝ)) (𝓝 0):=R.comp IR
  have mono:MonotoneOn (fun s=>weighted q (W s)) exterior:=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun s h=>(actual_weighted_deriv D h).continuousAt.continuousWithinAt)
    · intro s h;rw [isOpen_Ioo.interior_eq] at h;exact (actual_weighted_deriv D h).differentiableAt.differentiableWithinAt
    · intro s h;rw [isOpen_Ioo.interior_eq] at h;rw [(actual_weighted_deriv D h).deriv]
      exact (density_positive hq (ha s h) (hb s h) (hc s h) _).1
  have Z(s:ℝ)(p:s∈exterior):weighted q (W s)=0:=by
    apply le_antisymm
    · apply ge_of_tendsto i
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds p.2)] with t ht a1
      exact mono p ⟨p.1.trans a1,ht⟩ a1.le
    · apply le_of_tendsto u
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds p.1)] with t ht a1
      exact mono ⟨ht,a1.trans p.2⟩ p a1.le
  intro s p
  have E:HasDerivAt (fun t=>weighted q (W t)) 0 s:=by
    apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds p.1 p.2] with t ht
    exact Z t ht
  exact (density_positive hq (ha s p) (hb s p) (hc s p) _).2 ((actual_weighted_deriv D p).unique E)
#print axioms no_growth
end General
end AdS5CFT4.Gauge.KIAll
