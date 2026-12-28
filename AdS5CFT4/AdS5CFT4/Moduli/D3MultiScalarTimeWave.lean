import AdS5CFT4.Moduli.D3MultiScalarGeometry
import AdS5CFT4.Moduli.D3FreeJostWave
/-! The actual minimally coupled Fourier scalar on the non-spherical
finite multi-centre geometry. The original densitized time kinetic
operator retains H, while the six transverse kinetic factors cancel
exactly. No spherical symmetry is assumed in the full exterior PDE. -/
noncomputable section
open Complex Real Matrix Filter Set Finset
open scoped Topology BigOperators
namespace AdS5CFT4.Moduli.Multi.TimeWave
open StaticScalar
def timeWeight(h:ℝ):ℝ:=vol h*(g h)⁻¹ (.inl 0) (.inl 0)
theorem true_time_weight{h:ℝ}(hp:0<h):timeWeight h= -h:=by
 unfold timeWeight
 rw [true_density hp,true_inverse hp]
 simp [gInv,sign,←pow_two,Real.sq_sqrt hp.le]
def complexFlux(h:ℝ)(d:Fin 6→ℂ)(i:Fin 6):ℂ:=
  (vol h:ℂ)*(∑j:Fin 6,((g h)⁻¹ (.inr i) (.inr j):ℂ)*d j)
theorem true_complex_flux{h:ℝ}(hp:0<h)(d:Fin 6→ℂ)(i:Fin 6):
 complexFlux h d i=d i:=by
 unfold complexFlux
 rw [true_density hp,true_inverse hp]
 unfold gInv
 simp only [diagonal_apply,Sum.inr.injEq,Sum.elim_inr]
 have E(j:Fin 6):((if i=j then (sqrt h)⁻¹ else 0:ℝ):ℂ)*d j=
   if i=j then ((sqrt h:ℝ):ℂ)⁻¹*d j else 0:=by
  by_cases H:i=j <;>simp [H,Complex.ofReal_inv]
 simp only [E,Finset.sum_ite_eq,Finset.mem_univ,if_true]
 rw [←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (sqrt_pos.mpr hp).ne'),one_mul]
def timeMode(ω t:ℝ):ℂ:=Complex.exp (-I*(ω:ℂ)*(t:ℂ))
lemma time_mode_deriv(ω t:ℝ):HasDerivAt (timeMode ω) (-I*(ω:ℂ)*timeMode ω t) t:=by
 have h:HasDerivAt (fun t:ℝ=> -I*(ω:ℂ)*(t:ℂ)) (-I*(ω:ℂ)) t:=by
  simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (-I*(ω:ℂ))
 unfold timeMode
 simpa [mul_comm] using h.cexp
def timeFlux {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(ω:ℝ)
 (ψ:D3Transverse→ℂ)(t:ℝ)(y:D3Transverse):ℂ:=
 (timeWeight (multiWarp h P Q y):ℂ)*(-I*(ω:ℂ)*timeMode ω t*ψ y)
def transverseFlux {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(ω t:ℝ)
 (d:D3Transverse→Fin 6→ℂ)(y:D3Transverse)(i:Fin 6):ℂ:=
 complexFlux (multiWarp h P Q y) (fun j=>timeMode ω t*d y j) i
def densityKG {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(ω t:ℝ)
 (ψ:D3Transverse→ℂ)(d:D3Transverse→Fin 6→ℂ)(y:D3Transverse):ℂ:=
 deriv (fun s=>timeFlux h P Q ω ψ s y) t+
   ∑i:Fin 6,deriv (fun s:ℝ=>transverseFlux h P Q ω t d (y+s•transverseAxis i) i) 0
def residual {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(ω:ℝ)
 (ψ:D3Transverse→ℂ)(dd:D3Transverse→Fin 6→Fin 6→ℂ)(y:D3Transverse):ℂ:=
 (∑i:Fin 6,dd y i i)+(ω:ℂ)^2*(multiWarp h P Q y:ℂ)*ψ y
theorem actual_multicentre_time_wave {K:ℕ}(kp:0<K)(h:ℝ)(hp:0≤h)(P:Fin K→D3Transverse)
 (Q:Fin K→ℝ)(qp:∀i,0<Q i)(ω t:ℝ)
 (ψ:D3Transverse→ℂ)(d:D3Transverse→Fin 6→ℂ)(dd:D3Transverse→Fin 6→Fin 6→ℂ)
 {y:D3Transverse}(hy:y∈regular P)
 (jet:∀i j,HasDerivAt (fun s:ℝ=>d (y+s•transverseAxis j) i) (dd y i j) 0):
 densityKG h P Q ω t ψ d y=timeMode ω t*residual h P Q ω ψ dd y:=by
 have pos:0<multiWarp h P Q y:=multiWarp_positive kp hp P Q qp y hy
 have D:HasDerivAt (fun s=>timeFlux h P Q ω ψ s y)
     ((ω:ℂ)^2*(multiWarp h P Q y:ℂ)*timeMode ω t*ψ y) t:=by
  have E:(fun s=>timeFlux h P Q ω ψ s y)=
    (fun s=> (-(multiWarp h P Q y:ℂ)*(-I*(ω:ℂ)))*timeMode ω s*ψ y):=by
   funext s;rw [timeFlux,true_time_weight pos,Complex.ofReal_neg];ring
  rw [E]
  apply (((time_mode_deriv ω t).const_mul (-(multiWarp h P Q y:ℂ)*(-I*(ω:ℂ)))).mul_const (ψ y)).congr_deriv
  linear_combination (-((multiWarp h P Q y:ℝ):ℂ)*(ω:ℂ)^2*timeMode ω t*ψ y)*Complex.I_sq
 have J(i:Fin 6):HasDerivAt (fun s:ℝ=>transverseFlux h P Q ω t d (y+s•transverseAxis i) i)
      (timeMode ω t*dd y i i) 0:=by
  have C:Continuous (fun s:ℝ=>y+s•transverseAxis i):=by fun_prop
  have N:∀ᶠ s in 𝓝 (0:ℝ),y+s•transverseAxis i∈regular P:=
   C.continuousAt.preimage_mem_nhds ((regular_open P).mem_nhds (by simpa using hy))
  have E:∀ᶠ s in 𝓝 (0:ℝ),
     transverseFlux h P Q ω t d (y+s•transverseAxis i) i=timeMode ω t*d (y+s•transverseAxis i) i:=by
   filter_upwards [N] with s hs
   exact true_complex_flux (multiWarp_positive kp hp P Q qp _ hs) _ _
  exact ((jet i i).const_mul (timeMode ω t)).congr_of_eventuallyEq E
 rw [densityKG,D.deriv,residual]
 simp only [fun i=>(J i).deriv,←Finset.mul_sum,mul_add]
 ring
#print axioms true_time_weight
#print axioms actual_multicentre_time_wave
end AdS5CFT4.Moduli.Multi.TimeWave
