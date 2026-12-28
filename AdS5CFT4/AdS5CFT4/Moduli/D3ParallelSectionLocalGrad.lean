import AdS5CFT4.Moduli.D3ParallelSection
import AdS5CFT4.Moduli.D3MultiThroatScales
/-! True gradient blow-up alongside the already checked metric
blow-up. A separated center contributes its literal differentiated
Green term, while all other differentiated terms vanish after scaling.
This is not a derivative of a limiting metric with unproved C¹ control. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Real Filter Set Finset
open scoped Topology

def localGradient {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)(e:ℝ)
    (y:D3Transverse)(i:Fin 6):ℝ:=e^5*grad P Q (P j+e • y) i

theorem localGradient_expand {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)
    {e:ℝ}(ep:0<e)(y:D3Transverse)(yn:y≠0)(i:Fin 6):
    localGradient P Q j e y i=
      ∑a:Fin K,if a=j then gd (Q j) y i else e^5*gd (Q a) (P j-P a+e • y) i:=by
  unfold localGradient grad
  rw [mul_sum]
  apply sum_congr rfl;intro a _
  by_cases h:a=j
  · subst a
    rw [if_pos rfl]
    have E:dr P (P j+e • y) j=e • y:=by unfold dr;abel
    rw [E]
    unfold gd
    rw [transverseSq_norm,transverseSq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos ep,mul_pow]
    change e^5*(-4*Q j*(e*y i)/(e^2*‖y‖^2)^3)=-4*Q j*y i/(‖y‖^2)^3
    field_simp [ep.ne',(norm_pos_iff.mpr yn).ne'] <;>ring
  · rw [if_neg h,show dr P (P j+e • y) a=P j-P a+e • y by unfold dr;abel]

theorem localGradient_limit {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)
    (sep:Function.Injective P)(y:D3Transverse)(yn:y≠0)(i:Fin 6):
    Tendsto (fun e:ℝ=>localGradient P Q j e y i) (𝓝[>]0) (𝓝 (gd (Q j) y i)):=by
  let f(e:ℝ)(a:Fin K):ℝ:=if a=j then gd (Q j) y i else e^5*gd (Q a) (P j-P a+e • y) i
  have H(a:Fin K):ContinuousAt (fun e:ℝ=>f e a) 0:=by
    by_cases h:a=j
    · simp [f,h];exact continuousAt_const
    · have nz:P j-P a≠0:=sub_ne_zero.mpr (fun v=>h (sep v).symm)
      have q:transverseSq (P j-P a)≠0:=(transverseSq_pos nz).ne'
      simp only [f,if_neg h,gd,transverseSq_norm]
      fun_prop (disch:=simp [(norm_pos_iff.mpr nz).ne'])
  have L:ContinuousAt (fun e:ℝ=>∑a:Fin K,f e a) 0:=tendsto_finsetSum _ fun a _=>H a
  have E:(∑a:Fin K,f 0 a)=gd (Q j) y i:=by
    simp [f,zero_pow (by decide:5≠0)]
  rw [←E]
  apply (L.continuousWithinAt (s:=Ioi 0)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e ep
  exact (localGradient_expand P Q j (show 0<e from ep) y yn i).symm

theorem regular_ray_eventually {K:ℕ}(P:Fin K→D3Transverse)(j:Fin K)
    (sep:Function.Injective P)(y:D3Transverse)(yn:y≠0):
    ∀ᶠ e in 𝓝[>](0:ℝ),P j+e • y∉range P:=by
  have H:∀ᶠ e in 𝓝[>](0:ℝ),∀a:Fin K,P j+e • y≠P a:=by
    apply Filter.eventually_all.mpr
    intro a
    by_cases h:a=j
    · subst a
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e ep
      intro eq
      have E:e • y=0:=by
        have C:=congrArg (fun x:D3Transverse=>x-P j) eq
        simpa [add_comm (P j),add_sub_cancel_right] using C
      exact (smul_ne_zero (show 0<e from ep).ne' yn) E
    · have C:ContinuousAt (fun e:ℝ=>P j+e • y) 0:=by fun_prop
      have H:P j∈({P a}ᶜ:Set D3Transverse):=by
        simpa using (fun eq:P j=P a=>h (sep eq).symm)
      have J:({P a}ᶜ:Set D3Transverse)∈𝓝 (P j):=isClosed_singleton.isOpen_compl.mem_nhds H
      have T:Tendsto (fun e:ℝ=>P j+e • y) (𝓝[>]0) (𝓝 (P j)):=by
        simpa using C.tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [T.eventually J] with e he
      simpa only [mem_compl_iff,mem_singleton_iff] using he
  filter_upwards [H] with e he
  rintro ⟨a,eq⟩
  exact he a eq.symm

#print axioms localGradient_limit
#print axioms regular_ray_eventually
end AdS5CFT4.Moduli.Multi
