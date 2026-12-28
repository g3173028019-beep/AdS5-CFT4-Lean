import AdS5CFT4.Moduli.D3MultiScalarTimeWave
import AdS5CFT4.Moduli.D3MultiThroatScales
/-! Actual wave-operator blowup around any one finite separated stack,
including the first and second coordinate jets. No claim of convergence
of a full exterior scattering solution follows from coefficient
convergence alone. -/
noncomputable section
open Complex Real Filter Set Finset AdS5CFT4.Moduli
open scoped Topology BigOperators
namespace AdS5CFT4.Moduli.Multi.TimeWave
def throatChart{K:ℕ}(P:Fin K→D3Transverse)(j:Fin K)(e:ℝ)(y:D3Transverse):D3Transverse:=P j+e•y
def pullField{K:ℕ}(P:Fin K→D3Transverse)(j:Fin K)(e:ℝ)(ψ:D3Transverse→ℂ)(y:D3Transverse):ℂ:=
 ψ (throatChart P j e y)
def pullGrad{K:ℕ}(P:Fin K→D3Transverse)(j:Fin K)(e:ℝ)(d:D3Transverse→Fin 6→ℂ)
 (y:D3Transverse)(i:Fin 6):ℂ:=(e:ℂ)*d (throatChart P j e y) i
def pullHess{K:ℕ}(P:Fin K→D3Transverse)(j:Fin K)(e:ℝ)(dd:D3Transverse→Fin 6→Fin 6→ℂ)
 (y:D3Transverse)(i k:Fin 6):ℂ:=(e:ℂ)^2*dd (throatChart P j e y) i k
lemma chart_line{K:ℕ}(P:Fin K→D3Transverse)(j:Fin K)(e t:ℝ)
 (y:D3Transverse)(i:Fin 6):
 throatChart P j e (y+t•transverseAxis i)=throatChart P j e y+(e*t)•transverseAxis i:=by
 unfold throatChart
 rw [smul_add,smul_smul];abel
lemma actual_pull_gradient{K:ℕ}(P:Fin K→D3Transverse)(j:Fin K)(e:ℝ)
 (ψ:D3Transverse→ℂ)(d:D3Transverse→Fin 6→ℂ)(y:D3Transverse)(i:Fin 6)
 (H:HasDerivAt (fun t:ℝ=>ψ (throatChart P j e y+t•transverseAxis i))
    (d (throatChart P j e y) i) 0):
 HasDerivAt (fun t:ℝ=>pullField P j e ψ (y+t•transverseAxis i)) (pullGrad P j e d y i) 0:=by
 have A:HasDerivAt (fun s:ℝ=>e*s) e 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_mul e
 have B:HasDerivAt (fun t:ℝ=>ψ (throatChart P j e y+t•transverseAxis i))
    (d (throatChart P j e y) i) (e*0):=by simpa using H
 simpa [pullField,pullGrad,Function.comp_def,chart_line,Complex.real_smul] using B.scomp 0 A
lemma actual_pull_second{K:ℕ}(P:Fin K→D3Transverse)(j:Fin K)(e:ℝ)
 (d:D3Transverse→Fin 6→ℂ)(dd:D3Transverse→Fin 6→Fin 6→ℂ)
 (y:D3Transverse)(i k:Fin 6)
 (H:HasDerivAt (fun t:ℝ=>d (throatChart P j e y+t•transverseAxis k) i)
    (dd (throatChart P j e y) i k) 0):
 HasDerivAt (fun t:ℝ=>pullGrad P j e d (y+t•transverseAxis k) i) (pullHess P j e dd y i k) 0:=by
 have A:HasDerivAt (fun s:ℝ=>e*s) e 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_mul e
 have B:HasDerivAt (fun t:ℝ=>d (throatChart P j e y+t•transverseAxis k) i)
    (dd (throatChart P j e y) i k) (e*0):=by simpa using H
 simpa [pullGrad,pullHess,Function.comp_def,chart_line,Complex.real_smul,pow_two,mul_assoc] using
  (B.scomp 0 A).const_mul (e:ℂ)
def localResidual{K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)(e ω:ℝ)
 (ψ:D3Transverse→ℂ)(dd:D3Transverse→Fin 6→Fin 6→ℂ)(y:D3Transverse):ℂ:=
 (∑i:Fin 6,pullHess P j e dd y i i)+(ω:ℂ)^2*(localWarp h P Q j e y:ℂ)*pullField P j e ψ y
theorem actual_local_KG_scaling{K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)
 (j:Fin K)(e ω:ℝ)(ψ:D3Transverse→ℂ)(dd:D3Transverse→Fin 6→Fin 6→ℂ)(y:D3Transverse):
 localResidual h P Q j e ω ψ dd y=(e:ℂ)^2*residual h P Q (e*ω) ψ dd (throatChart P j e y):=by
 unfold localResidual residual pullField pullHess localWarp throatChart
 simp only [←Finset.mul_sum,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
 ring
theorem conditional_local_KG_limit{K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)
 (j:Fin K)(sep:Function.Injective P)(ω:ℝ)(y:D3Transverse)(yn:y≠0)
 (ψ:ℝ→D3Transverse→ℂ)(dd:ℝ→D3Transverse→Fin 6→Fin 6→ℂ)(f0 lap0:ℂ)
 (Hf:Tendsto (fun e:ℝ=>pullField P j e (ψ e) y) (𝓝[>] 0) (𝓝 f0))
 (Hl:Tendsto (fun e:ℝ=>∑i:Fin 6,pullHess P j e (dd e) y i i) (𝓝[>] 0) (𝓝 lap0))
 (eq:∀ᶠ e in 𝓝[>] (0:ℝ),
    residual h P Q (e*ω) (ψ e) (dd e) (throatChart P j e y)=0):
 lap0+(ω:ℂ)^2*(Q j/‖y‖^4:ℝ)*f0=0:=by
 have W:=Complex.continuous_ofReal.continuousAt.tendsto.comp (localWarp_limit h P Q j sep y yn)
 have H:=Hl.add ((W.const_mul ((ω:ℂ)^2)).mul Hf)
 have Z:Tendsto (fun e:ℝ=>localResidual h P Q j e ω (ψ e) (dd e) y) (𝓝[>] 0) (𝓝 0):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eq] with e he
  rw [actual_local_KG_scaling,he,mul_zero]
 exact tendsto_nhds_unique (by simpa [localResidual] using H) Z
#print axioms actual_pull_gradient
#print axioms actual_pull_second
#print axioms actual_local_KG_scaling
#print axioms conditional_local_KG_limit
end AdS5CFT4.Moduli.Multi.TimeWave
