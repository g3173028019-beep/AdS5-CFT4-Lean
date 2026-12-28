import AdS5CFT4.Gauge.RenyiDisplacementSecond
import Mathlib.Analysis.Calculus.MeanValue
/-! Uniqueness of each selected regular perturbative coefficient.
At δ=0 the reduced operator is A₀ W″+B₀ W′. The same homogeneous
operator controls the differences of order-1 and order-2
solutions with the preceding coefficients fixed. The actual
integrating factor is (1−t)²/t. A finite derivative at the bolt
and zero UV source rule out both homogeneous modes. -/
noncomputable section
namespace AdS5CFT4.Gauge.RenyiDisplacement
open Real Filter Set
open scoped Topology
def hom(t v dd:ℝ):ℝ:=4*t*(1-t)^2*dd+4*(t-1)*(t+1)*v
def work(t v:ℝ):ℝ:=(1-t)^2/t*v
lemma work_jet {t:ℝ}(ht:0<t)(h1:t<1){v:ℝ→ℝ}{dd:ℝ}
    (D:HasDerivAt v dd t)(R:hom t (v t) dd=0):
    HasDerivAt (fun t=>work t (v t)) 0 t:=by
  have H:=((((hasDerivAt_id t).const_sub 1).pow 2).div (hasDerivAt_id t) ht.ne').mul D
  apply H.congr_deriv
  simp only [id_eq,Pi.pow_apply,Pi.div_apply]
  unfold hom at R
  field_simp [ht.ne']
  linear_combination R/4

theorem homogeneous_unique {w v dd:ℝ→ℝ}
    (D:∀t∈Ioo (0:ℝ) 1,HasDerivAt w (v t) t)
    (DD:∀t∈Ioo (0:ℝ) 1,HasDerivAt v (dd t) t)
    (R:∀t∈Ioo (0:ℝ) 1,hom t (v t) (dd t)=0)
    (V:ℝ)(regular:Tendsto v (𝓝[<] (1:ℝ)) (𝓝 V))
    (source:Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0)):
    ∀t∈Ioo (0:ℝ) 1,w t=0:=by
  have J(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):HasDerivAt (fun t=>work t (v t)) 0 t:=
    work_jet ht.1 ht.2 (DD t ht) (R t ht)
  have E:Tendsto (fun t=>work t (v t)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have T:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
    have H:=(((T.const_sub 1).pow 2).div T one_ne_zero).mul regular
    simpa [work] using H
  have zeroV(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):v t=0:=by
    have C:EqOn (fun t=>work t (v t)) (fun _=>work t (v t)) (Ioo (0:ℝ) 1):=
      isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
        (fun t ht=>(J t ht).differentiableAt.differentiableWithinAt) (differentiableOn_const (c:=work t (v t)))
        (fun t ht=>by rw [(J t ht).deriv,deriv_const]) ht rfl
    have L:Tendsto (fun _ :ℝ=>work t (v t)) (𝓝[<] (1:ℝ)) (𝓝 0):=
      E.congr' (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu;exact C hu)
    have Eq:work t (v t)=0:=tendsto_nhds_unique tendsto_const_nhds L
    unfold work at Eq
    exact (mul_eq_zero.mp Eq).resolve_left (div_ne_zero (pow_ne_zero _ (sub_pos.mpr ht.2).ne') ht.1.ne')
  intro t ht
  have C:EqOn w (fun _=>w t) (Ioo (0:ℝ) 1):=
    isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      (fun t ht=>(D t ht).differentiableAt.differentiableWithinAt) (differentiableOn_const (c:=w t))
      (fun t ht=>by rw [(D t ht).deriv,zeroV t ht,deriv_const]) ht rfl
  have L:Tendsto (fun _:ℝ=>w t) (𝓝[>] (0:ℝ)) (𝓝 0):=
    source.congr' (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu;exact C hu)
  exact tendsto_nhds_unique tendsto_const_nhds L
#print axioms homogeneous_unique
end AdS5CFT4.Gauge.RenyiDisplacement
