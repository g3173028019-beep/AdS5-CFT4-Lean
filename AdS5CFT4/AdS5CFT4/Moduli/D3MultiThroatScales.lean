import AdS5CFT4.Moduli.D3Throat
import AdS5CFT4.Moduli.D3MulticenterHarmonic
/-! Finite nonperiodic multi-centre D3 geometry. At each separated
stack the honest normal blowup of the complete warp isolates its
charge; in the decoupled h∞=0 far region, inverse blowup sees the
sum of all charges. Both four brane and six transverse metric
scales are pulled back, not just a formal H term deletion. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Filter Set Finset
open scoped Topology BigOperators

private theorem finite_continuous {α:Type*}(S:Finset α)(f:α→ℝ→ℝ)(x:ℝ)
    (h:∀a∈S,ContinuousAt (f a) x):ContinuousAt (fun t=>∑a∈S,f a t) x:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp only [sum_empty];exact continuousAt_const
  | @insert a s hs ih=>
    simp only [sum_insert hs]
    exact (h a (mem_insert_self _ _)).add (ih (fun b hb=>h b (mem_insert_of_mem hb)))

def localWarp {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)(e:ℝ)(y:D3Transverse):ℝ:=
    e^4*multiWarp h P Q (P j+e • y)
def farWarp {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(e:ℝ)(y:D3Transverse):ℝ:=
    multiWarp 0 P Q (e⁻¹ • y)/e^4

theorem localWarp_expansion {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)
    {e:ℝ}(ep:0<e)(y:D3Transverse)(yn:y≠0):
    localWarp h P Q j e y=e^4*h+∑a:Fin K,if a=j then Q j/‖y‖^4 else
      e^4*Q a/‖P j-P a+e • y‖^4:=by
  unfold localWarp multiWarp
  rw [mul_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  by_cases eq:a=j
  · subst a
    rw [if_pos rfl,show P j+e • y-P j=e • y by abel,norm_smul,Real.norm_eq_abs,abs_of_pos ep,mul_pow]
    field_simp [ep.ne',(norm_pos_iff.mpr yn).ne']
  · rw [if_neg eq,show P j+e • y-P a=P j-P a+e • y by abel]
    ring

theorem localWarp_limit {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)
    (sep:Function.Injective P)(y:D3Transverse)(yn:y≠0):
    Tendsto (fun e:ℝ=>localWarp h P Q j e y) (𝓝[>]0) (𝓝 (Q j/‖y‖^4)):=by
  let g(e:ℝ):ℝ:=e^4*h+∑a:Fin K,if a=j then Q j/‖y‖^4 else e^4*Q a/‖P j-P a+e • y‖^4
  have hC(a:Fin K):ContinuousAt (fun e:ℝ=>if a=j then Q j/‖y‖^4 else
        e^4*Q a/‖P j-P a+e • y‖^4) 0:=by
    by_cases eq:a=j
    · simp [eq];fun_prop
    · have nz:P j-P a≠0:=sub_ne_zero.mpr (fun v=>eq (sep v).symm)
      simp only [if_neg eq]
      fun_prop (disch:=simp [nz])
  have cg:ContinuousAt g 0:=by
    unfold g
    exact ((continuousAt_id.pow 4).mul continuousAt_const).add (finite_continuous univ _ 0 (fun a _=>hC a))
  have g0:g 0=Q j/‖y‖^4:=by
    unfold g
    simp
  have hEq:(fun e:ℝ=>localWarp h P Q j e y)=ᶠ[𝓝[>]0] g:=by
    filter_upwards [self_mem_nhdsWithin] with e ep
    exact localWarp_expansion h P Q j ep y yn
  rw [←g0]
  exact (cg.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto.congr' hEq.symm

theorem farWarp_expansion {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)
    {e:ℝ}(ep:0<e)(y:D3Transverse):
    farWarp P Q e y=∑a:Fin K,Q a/‖y-e • P a‖^4:=by
  unfold farWarp multiWarp
  rw [zero_add,sum_div]
  apply sum_congr rfl
  intro a _
  have E:e⁻¹ • y-P a=e⁻¹ • (y-e • P a):=by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ ep.ne',one_smul]
  rw [E,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ep),mul_pow,inv_pow]
  by_cases h:y-e • P a=0
  · simp [h]
  · field_simp [ep.ne',(norm_pos_iff.mpr h).ne']

theorem farWarp_limit {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(y:D3Transverse)(yn:y≠0):
    Tendsto (fun e:ℝ=>farWarp P Q e y) (𝓝[>]0) (𝓝 ((∑a:Fin K,Q a)/‖y‖^4)):=by
  let g(e:ℝ):ℝ:=∑a:Fin K,Q a/‖y-e • P a‖^4
  have cg:ContinuousAt g 0:=by
    apply finite_continuous univ;intro a _
    fun_prop (disch:=simp [yn])
  have g0:g 0=(∑a:Fin K,Q a)/‖y‖^4:=by unfold g;simp [sum_div]
  have hEq:(fun e:ℝ=>farWarp P Q e y)=ᶠ[𝓝[>]0] g:=by
    filter_upwards [self_mem_nhdsWithin] with e ep
    exact farWarp_expansion P Q ep y
  rw [←g0]
  exact (cg.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto.congr' hEq.symm

theorem general_metric_blowup {e:ℝ}(ep:0<e)(H:ℝ)(v w:FourTangent)(u V:D3Transverse):
    d3MetricPair H (e⁻¹ • v) (e⁻¹ • w) (e • u) (e • V)=d3MetricPair (e^4*H) v w u V:=by
  have eS:Real.sqrt (e^4*H)=e^2*Real.sqrt H:=by
    rw [Real.sqrt_mul (by positivity),show e^4=(e^2)^2 by ring,Real.sqrt_sq (by positivity)]
  simp only [d3MetricPair,eS,minkowski4_scale,real_inner_smul_left,real_inner_smul_right,inv_pow]
  by_cases hs:Real.sqrt H=0
  · simp [hs]
  · field_simp [ep.ne',hs] <;>ring

theorem metric_continuous {H:ℝ}(Hp:0<H)(v w:FourTangent)(u V:D3Transverse):
    ContinuousAt (fun a:ℝ=>d3MetricPair a v w u V) H:=by
  unfold d3MetricPair
  fun_prop (disch:=positivity)

theorem actual_local_stack_throat {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)
    (sep:Function.Injective P)(Qp:0<Q j)(y:D3Transverse)(yn:y≠0)
    (v w:FourTangent)(u V:D3Transverse):
    Tendsto (fun e:ℝ=>d3MetricPair (multiWarp h P Q (P j+e • y))
      (e⁻¹ • v) (e⁻¹ • w) (e • u) (e • V)) (𝓝[>]0)
      (𝓝 (d3MetricPair (Q j/‖y‖^4) v w u V)):=by
  have q:0<Q j/‖y‖^4:=div_pos Qp (pow_pos (norm_pos_iff.mpr yn) 4)
  have hlim:=(metric_continuous q v w u V).tendsto.comp (localWarp_limit h P Q j sep y yn)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with e ep
  exact (general_metric_blowup ep (multiWarp h P Q (P j+e • y)) v w u V).symm

theorem actual_far_total_throat {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)
    (Qp:0<∑a:Fin K,Q a)(y:D3Transverse)(yn:y≠0)(v w:FourTangent)(u V:D3Transverse):
    Tendsto (fun e:ℝ=>d3MetricPair (multiWarp 0 P Q (e⁻¹ • y))
      (e • v) (e • w) (e⁻¹ • u) (e⁻¹ • V)) (𝓝[>]0)
      (𝓝 (d3MetricPair ((∑a:Fin K,Q a)/‖y‖^4) v w u V)):=by
  have q:0<(∑a:Fin K,Q a)/‖y‖^4:=div_pos Qp (pow_pos (norm_pos_iff.mpr yn) 4)
  have hlim:=(metric_continuous q v w u V).tendsto.comp (farWarp_limit P Q y yn)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with e ep
  have h:=general_metric_blowup (inv_pos.mpr ep) (multiWarp 0 P Q (e⁻¹ • y)) v w u V
  simpa [farWarp,inv_inv,inv_pow,div_eq_mul_inv,mul_comm] using h.symm

#print axioms localWarp_limit
#print axioms farWarp_limit
#print axioms actual_local_stack_throat
#print axioms actual_far_total_throat
end AdS5CFT4.Moduli.Multi
